#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "../include/sdr_conc.h"
#include "../include/gc.h"
#include "../include/sdr_os_thread.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(_WIN32)
#include <time.h>
#include <unistd.h>
#endif

extern int64_t sdr_sys_time_mono_ns(void);

/* ============================================================================
 * GC-Tracked Concurrent Object Registry
 * ============================================================================ */

typedef enum {
    CONC_KIND_MVAR = 1,
    CONC_KIND_CHAN = 2,
    CONC_KIND_TASK = 3,
    CONC_KIND_ACTOR = 4,
} sdr_conc_kind_t;

typedef struct sdr_conc_hdr_t {
    sdr_conc_kind_t kind;
    void *gc_handle;         /* Payload pointer on GC heap holding `sdr_conc_hdr_t *` */
    bool pinned_active;      /* True while a Task/Actor is actively executing */
    struct sdr_conc_hdr_t *next;
    struct sdr_conc_hdr_t *prev;
} sdr_conc_hdr_t;

static sdr_mutex_t _reg_mu = SDR_MUTEX_INIT;
static sdr_conc_hdr_t *_reg_head = NULL;

static void reg_insert(sdr_conc_hdr_t *node)
{
    sdr_mutex_lock(&_reg_mu);
    node->prev = NULL;
    node->next = _reg_head;
    if (_reg_head != NULL) {
        _reg_head->prev = node;
    }
    _reg_head = node;
    sdr_mutex_unlock(&_reg_mu);
}

static void *conc_obj_alloc(sdr_conc_kind_t kind, size_t obj_size, bool pinned_active, void **out_handle)
{
    void **handle = (void **)gc_alloc_atomic(sizeof(void *));
    sdr_conc_hdr_t *hdr = (sdr_conc_hdr_t *)calloc(1, obj_size);
    if (hdr == NULL) abort();
    hdr->kind = kind;
    hdr->gc_handle = (void *)handle;
    hdr->pinned_active = pinned_active;
    *handle = hdr;
    *out_handle = (void *)handle;
    return (void *)hdr;
}

/* Lock-order-safe condition wait:
 * Releases `mu` BEFORE `gc_leave_blocking()` so a waking thread NEVER holds an object mutex while waiting for STW!
 */
static void cond_wait_gc_safe(sdr_cond_t *cv, sdr_mutex_t *mu)
{
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    sdr_cond_wait(cv, mu);
    sdr_mutex_unlock(mu);
    gc_leave_blocking();
    sdr_mutex_lock(mu);
}

/* Idle pool worker wait: caller guarantees ZERO live GC roots on its stack/registers.
 * Marks the thread THR_IDLE so STW skips scanning idle worker stacks and counts only active mutators. */
static void cond_wait_idle_gc_safe(sdr_cond_t *cv, sdr_mutex_t *mu)
{
    gc_enter_idle();
    sdr_cond_wait(cv, mu);
    sdr_mutex_unlock(mu);
    gc_leave_idle();
    sdr_mutex_lock(mu);
}

static bool cond_timedwait_ms_gc_safe(sdr_cond_t *cv, sdr_mutex_t *mu, uint32_t timeout_ms)
{
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    bool timed_out = sdr_cond_timedwait_ms(cv, mu, timeout_ms);
    sdr_mutex_unlock(mu);
    gc_leave_blocking();
    sdr_mutex_lock(mu);
    return timed_out;
}

/* ============================================================================
 * AtomicInt (`std.sync`)
 * ============================================================================ */

void *sdr_atomic64_new(int64_t init)
{
    int64_t *slot = (int64_t *)gc_alloc_atomic(sizeof(int64_t));
    __atomic_store_n(slot, init, __ATOMIC_SEQ_CST);
    return (void *)slot;
}

int64_t sdr_atomic64_load(void *a)
{
    return __atomic_load_n((int64_t *)a, __ATOMIC_SEQ_CST);
}

void sdr_atomic64_store(void *a, int64_t val)
{
    __atomic_store_n((int64_t *)a, val, __ATOMIC_SEQ_CST);
}

int64_t sdr_atomic64_add(void *a, int64_t delta)
{
    return __atomic_fetch_add((int64_t *)a, delta, __ATOMIC_SEQ_CST);
}

int32_t sdr_atomic64_cas(void *a, int64_t expected, int64_t desired)
{
    int64_t exp = expected;
    bool ok = __atomic_compare_exchange_n(
        (int64_t *)a, &exp, desired, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    return ok ? 1 : 0;
}

/* ============================================================================
 * MVar (`std.sync`)
 * ============================================================================ */

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_mutex_t mu;
    sdr_cond_t full_cv;
    sdr_cond_t empty_cv;
    bool is_full;
    void *val_box;
} sdr_mvar_t;

void *sdr_mvar_new(void *init_box, int32_t is_full)
{
    volatile void *keep_box = init_box;
    void *handle = NULL;
    sdr_mvar_t *m = (sdr_mvar_t *)conc_obj_alloc(CONC_KIND_MVAR, sizeof(sdr_mvar_t), false, &handle);

    sdr_mutex_init(&m->mu);
    sdr_cond_init(&m->full_cv);
    sdr_cond_init(&m->empty_cv);
    m->is_full = (is_full != 0);
    m->val_box = (is_full != 0) ? (void *)keep_box : NULL;

    reg_insert(&m->hdr);
    return handle;
}

void *sdr_mvar_take(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (!m->is_full) {
        cond_wait_gc_safe(&m->full_cv, &m->mu);
    }
    void *out = m->val_box;
    m->val_box = NULL;
    m->is_full = false;
    sdr_cond_signal(&m->empty_cv);
    sdr_mutex_unlock(&m->mu);
    return out;
}

void sdr_mvar_put(void *mvar_handle, void *val_box)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (m->is_full) {
        cond_wait_gc_safe(&m->empty_cv, &m->mu);
    }
    m->val_box = val_box;
    m->is_full = true;
    sdr_cond_broadcast(&m->full_cv);
    sdr_mutex_unlock(&m->mu);
}

void *sdr_mvar_read(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    while (!m->is_full) {
        cond_wait_gc_safe(&m->full_cv, &m->mu);
    }
    void *out = m->val_box;
    sdr_mutex_unlock(&m->mu);
    return out;
}

void *sdr_mvar_try_take(void *mvar_handle)
{
    sdr_mvar_t *m = *(sdr_mvar_t **)mvar_handle;
    sdr_mutex_lock(&m->mu);
    void *out = NULL;
    if (m->is_full) {
        out = m->val_box;
        m->val_box = NULL;
        m->is_full = false;
        sdr_cond_signal(&m->empty_cv);
    }
    sdr_mutex_unlock(&m->mu);
    return out;
}

/* ============================================================================
 * Chan (`std.sync`) — Bounded & Unbounded MPMC Ring Queue
 * ============================================================================ */

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_mutex_t mu;
    sdr_cond_t not_empty_cv;
    sdr_cond_t not_full_cv;
    bool bounded;
    bool closed;
    size_t max_cap;
    size_t buf_cap;
    size_t head;
    size_t len;
    void **buf;
} sdr_chan_t;

void *sdr_chan_new64(int64_t capacity)
{
    int32_t cap32 = capacity > INT32_MAX ? INT32_MAX : (capacity < 0 ? 0 : (int32_t)capacity);
    void *handle = NULL;
    sdr_chan_t *ch = (sdr_chan_t *)conc_obj_alloc(CONC_KIND_CHAN, sizeof(sdr_chan_t), false, &handle);

    sdr_mutex_init(&ch->mu);
    sdr_cond_init(&ch->not_empty_cv);
    sdr_cond_init(&ch->not_full_cv);

    if (cap32 > 0) {
        ch->bounded = true;
        ch->max_cap = (size_t)cap32;
        ch->buf_cap = (size_t)cap32;
    } else {
        ch->bounded = false;
        ch->max_cap = 0;
        ch->buf_cap = 16;
    }
    ch->buf = (void **)calloc(ch->buf_cap, sizeof(void *));
    if (ch->buf == NULL) abort();

    reg_insert(&ch->hdr);
    return handle;
}

static void chan_grow_locked(sdr_chan_t *ch)
{
    size_t new_cap = ch->buf_cap * 2;
    void **nb = (void **)calloc(new_cap, sizeof(void *));
    if (nb == NULL) abort();
    for (size_t i = 0; i < ch->len; i++) {
        nb[i] = ch->buf[(ch->head + i) % ch->buf_cap];
    }
    free(ch->buf);
    ch->buf = nb;
    ch->buf_cap = new_cap;
    ch->head = 0;
}

int32_t sdr_chan_send(void *chan_handle, void *val_box)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    while (!ch->closed && ch->bounded && ch->len >= ch->max_cap) {
        cond_wait_gc_safe(&ch->not_full_cv, &ch->mu);
    }
    if (ch->closed) {
        sdr_mutex_unlock(&ch->mu);
        return 0;
    }
    if (!ch->bounded && ch->len >= ch->buf_cap) {
        chan_grow_locked(ch);
    }
    size_t tail = (ch->head + ch->len) % ch->buf_cap;
    ch->buf[tail] = val_box;
    ch->len++;
    sdr_cond_signal(&ch->not_empty_cv);
    sdr_mutex_unlock(&ch->mu);
    return 1;
}

static void *chan_recv_impl(void *chan_handle, bool blocking)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    if (blocking) {
        while (ch->len == 0 && !ch->closed) {
            cond_wait_gc_safe(&ch->not_empty_cv, &ch->mu);
        }
    }
    if (ch->len == 0) {
        sdr_mutex_unlock(&ch->mu);
        return NULL;
    }
    void *item = ch->buf[ch->head];
    ch->buf[ch->head] = NULL;
    ch->head = (ch->head + 1) % ch->buf_cap;
    ch->len--;
    if (ch->bounded) {
        sdr_cond_signal(&ch->not_full_cv);
    }
    sdr_mutex_unlock(&ch->mu);
    return item;
}

void *sdr_chan_recv(void *chan_handle)
{
    return chan_recv_impl(chan_handle, true);
}

void *sdr_chan_try_recv(void *chan_handle)
{
    return chan_recv_impl(chan_handle, false);
}

void sdr_chan_close(void *chan_handle)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    ch->closed = true;
    sdr_cond_broadcast(&ch->not_empty_cv);
    sdr_cond_broadcast(&ch->not_full_cv);
    sdr_mutex_unlock(&ch->mu);
}

int32_t sdr_chan_is_closed(void *chan_handle)
{
    sdr_chan_t *ch = *(sdr_chan_t **)chan_handle;
    sdr_mutex_lock(&ch->mu);
    bool c = ch->closed;
    sdr_mutex_unlock(&ch->mu);
    return c ? 1 : 0;
}

/* ============================================================================
 * Work-Helping Native Thread Pool & `Task a` (`std.task`)
 * ============================================================================ */

typedef struct sdr_task_t {
    sdr_conc_hdr_t hdr;
    sdr_thunk_runner_fn runner;
    void *cls_ptr;
    void *res_box;
    int32_t done; /* atomic: 0 = pending, 1 = completed */
    struct sdr_task_t *q_next;
} sdr_task_t;

static sdr_once_t _pool_once = SDR_ONCE_INIT;
static sdr_mutex_t _pool_mu = SDR_MUTEX_INIT;
static sdr_cond_t _pool_work_cv = SDR_COND_INIT;
static sdr_cond_t _task_event_cv = SDR_COND_INIT;

static sdr_task_t *_pool_q_head = NULL;
static sdr_task_t *_pool_q_tail = NULL;

static int32_t _cached_hw_cpus = 0;

int32_t sdr_conc_num_cpu(void)
{
    const char *env_t = getenv("SIDRA_THREADS");
    if (env_t != NULL) {
        int n = atoi(env_t);
        if (n >= 1 && n <= 256) return n;
    }
    int32_t cached = __atomic_load_n(&_cached_hw_cpus, __ATOMIC_RELAXED);
    if (cached > 0) return cached;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    long n = (long)si.dwNumberOfProcessors;
#else
    long n = sysconf(_SC_NPROCESSORS_ONLN);
#endif
    int32_t clamped = (n < 2) ? 2 : ((n > 64) ? 64 : (int32_t)n);
    __atomic_store_n(&_cached_hw_cpus, clamped, __ATOMIC_RELAXED);
    return clamped;
}

static sdr_task_t *pool_pop_locked(void)
{
    sdr_task_t *t = _pool_q_head;
    if (t != NULL) {
        _pool_q_head = t->q_next;
        if (_pool_q_head == NULL) {
            _pool_q_tail = NULL;
        }
        t->q_next = NULL;
    }
    return t;
}

static void task_complete(sdr_task_t *t, void *res_box)
{
    sdr_mutex_lock(&_pool_mu);
    t->res_box = res_box;
    t->cls_ptr = NULL;
    __atomic_store_n(&t->done, 1, __ATOMIC_RELEASE);
    t->hdr.pinned_active = false;
    sdr_cond_broadcast(&_task_event_cv);
    sdr_mutex_unlock(&_pool_mu);
}

static void execute_task(sdr_task_t *t)
{
    void *res_box = t->runner(t->cls_ptr);
    task_complete(t, res_box);
}

static void *pool_worker_main(void *arg)
{
    (void)arg;
    gc_thread_attach(__builtin_frame_address(0));

    sdr_mutex_lock(&_pool_mu);
    for (;;) {
        sdr_task_t *t = pool_pop_locked();
        if (t != NULL) {
            sdr_mutex_unlock(&_pool_mu);
            execute_task(t);
            sdr_mutex_lock(&_pool_mu);
        } else {
            cond_wait_idle_gc_safe(&_pool_work_cv, &_pool_mu);
        }
    }
    sdr_mutex_unlock(&_pool_mu);
    gc_thread_detach();
    return NULL;
}

static void pool_init_once(void)
{
    int32_t n = sdr_conc_num_cpu();
    for (int32_t i = 0; i < n; i++) {
        if (sdr_thread_create(NULL, pool_worker_main, NULL, true) != 0) {
            fprintf(stderr, "Failed to spawn Sidra worker thread\n");
            abort();
        }
    }
}

static sdr_task_t *alloc_empty_task_with_handle(void **out_handle)
{
    sdr_task_t *t = (sdr_task_t *)conc_obj_alloc(CONC_KIND_TASK, sizeof(sdr_task_t), true, out_handle);
    t->done = 0;
    reg_insert(&t->hdr);
    return t;
}

void *sdr_task_spawn(sdr_thunk_runner_fn runner, void *cls_ptr)
{
    sdr_once_run(&_pool_once, pool_init_once);

    volatile void *keep_cls = cls_ptr;
    void *handle = NULL;
    sdr_task_t *t = alloc_empty_task_with_handle(&handle);
    t->runner = runner;
    t->cls_ptr = (void *)keep_cls;

    sdr_mutex_lock(&_pool_mu);
    if (_pool_q_tail == NULL) {
        _pool_q_head = t;
        _pool_q_tail = t;
    } else {
        _pool_q_tail->q_next = t;
        _pool_q_tail = t;
    }
    sdr_cond_signal(&_pool_work_cv);
    /* Also wake any `await` callers so they can work-help if all pool threads are busy in nested awaits! */
    sdr_cond_broadcast(&_task_event_cv);
    sdr_mutex_unlock(&_pool_mu);

    return handle;
}

void *sdr_task_await(void *task_handle)
{
    sdr_task_t *t = *(sdr_task_t **)task_handle;
    if (__atomic_load_n(&t->done, __ATOMIC_ACQUIRE) != 0) {
        return t->res_box;
    }

    sdr_mutex_lock(&_pool_mu);
    while (__atomic_load_n(&t->done, __ATOMIC_ACQUIRE) == 0) {
        /* Inline work-helping: dequeue and run pending pool tasks while waiting! */
        sdr_task_t *other = pool_pop_locked();
        if (other != NULL) {
            sdr_mutex_unlock(&_pool_mu);
            execute_task(other);
            sdr_mutex_lock(&_pool_mu);
        } else {
            cond_wait_gc_safe(&_task_event_cv, &_pool_mu);
        }
    }
    void *res = t->res_box;
    sdr_mutex_unlock(&_pool_mu);
    return res;
}

int32_t sdr_task_is_ready(void *task_handle)
{
    sdr_task_t *t = *(sdr_task_t **)task_handle;
    return __atomic_load_n(&t->done, __ATOMIC_ACQUIRE) != 0 ? 1 : 0;
}

void sdr_task_wait_any64(void *mut_arr_ptr, int64_t count, int64_t timeout_ms)
{
    int32_t c32 = count > INT32_MAX ? INT32_MAX : (count < 0 ? 0 : (int32_t)count);
    int32_t t32 = timeout_ms > INT32_MAX ? INT32_MAX : (timeout_ms < -1 ? -1 : (int32_t)timeout_ms);
    int64_t len64 = *(int64_t *)mut_arr_ptr;
    void **handles = (void **)((uintptr_t)mut_arr_ptr + 8);
    int32_t n = (int32_t)len64;
    if (n <= 0 || c32 <= 0) {
        return;
    }
    int32_t target = (c32 < n) ? c32 : n;

    bool has_deadline = (t32 >= 0);
    int64_t deadline_ns = has_deadline
        ? (sdr_sys_time_mono_ns() + (int64_t)t32 * 1000000LL)
        : 0;

    sdr_mutex_lock(&_pool_mu);
    for (;;) {
        int32_t ready_cnt = 0;
        for (int32_t i = 0; i < n; i++) {
            sdr_task_t *ti = *(sdr_task_t **)(handles[i]);
            if (__atomic_load_n(&ti->done, __ATOMIC_ACQUIRE) != 0) {
                ready_cnt++;
            }
        }
        if (ready_cnt >= target || (has_deadline && t32 == 0)) {
            break;
        }
        if (!has_deadline) {
            sdr_task_t *other = pool_pop_locked();
            if (other != NULL) {
                sdr_mutex_unlock(&_pool_mu);
                execute_task(other);
                sdr_mutex_lock(&_pool_mu);
                continue;
            }
            cond_wait_gc_safe(&_task_event_cv, &_pool_mu);
        } else {
            int64_t rem_ns = deadline_ns - sdr_sys_time_mono_ns();
            if (rem_ns <= 0) {
                break;
            }
            uint32_t wait_ms = (uint32_t)((rem_ns + 999999LL) / 1000000LL);
            if (cond_timedwait_ms_gc_safe(&_task_event_cv, &_pool_mu, wait_ms)) {
                break;
            }
        }
    }
    sdr_mutex_unlock(&_pool_mu);
}

void sdr_conc_sleep_ms(int32_t ms)
{
    if (ms <= 0) return;
    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
#if defined(_WIN32)
    Sleep((DWORD)ms);
#else
    struct timespec req;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (long)(ms % 1000) * 1000000L;
    nanosleep(&req, NULL);
#endif
    gc_leave_blocking();
}

/* ============================================================================
 * Stateful Thread-Pinned Actors (`std.actor`)
 * ============================================================================ */

typedef struct sdr_actor_msg_t {
    sdr_actor_runner_fn runner;
    void *handler_cls;
    sdr_task_t *reply_task; /* NULL for `actorSend` fire-and-forget */
    struct sdr_actor_msg_t *next;
} sdr_actor_msg_t;

typedef struct {
    sdr_conc_hdr_t hdr;
    sdr_thread_t tid;
    sdr_mutex_t mu;
    sdr_cond_t cv;
    sdr_thunk_runner_fn init_runner;
    void *init_cls;
    void *state_box;
    sdr_actor_msg_t *q_head;
    sdr_actor_msg_t *q_tail;
    bool stop_requested;
    bool joined;
} sdr_actor_t;

static void *actor_thread_main(void *arg)
{
    sdr_actor_t *a = (sdr_actor_t *)arg;
    gc_thread_attach(__builtin_frame_address(0));

    /* Initialize state `s` IN-PLACE on the actor's dedicated OS thread! */
    void *st_box = a->init_runner(a->init_cls);
    sdr_mutex_lock(&a->mu);
    a->state_box = st_box;
    a->init_cls = NULL;

    for (;;) {
        sdr_actor_msg_t *msg = a->q_head;
        if (msg != NULL) {
            a->q_head = msg->next;
            if (a->q_head == NULL) {
                a->q_tail = NULL;
            }
            sdr_mutex_unlock(&a->mu);

            void *res_box = msg->runner(a->state_box, msg->handler_cls);
            if (msg->reply_task != NULL) {
                task_complete(msg->reply_task, res_box);
            }
            free(msg);

            sdr_mutex_lock(&a->mu);
        } else if (a->stop_requested) {
            break;
        } else {
            cond_wait_gc_safe(&a->cv, &a->mu);
        }
    }

    a->hdr.pinned_active = false;
    sdr_mutex_unlock(&a->mu);
    gc_thread_detach();
    return NULL;
}

void *sdr_actor_spawn(sdr_thunk_runner_fn init_runner, void *init_cls)
{
    volatile void *keep_cls = init_cls;
    void *handle = NULL;
    sdr_actor_t *a = (sdr_actor_t *)conc_obj_alloc(CONC_KIND_ACTOR, sizeof(sdr_actor_t), true, &handle);

    sdr_mutex_init(&a->mu);
    sdr_cond_init(&a->cv);
    a->init_runner = init_runner;
    a->init_cls = (void *)keep_cls;

    reg_insert(&a->hdr);

    if (sdr_thread_create(&a->tid, actor_thread_main, a, false) != 0) {
        fprintf(stderr, "Failed to spawn Sidra actor thread\n");
        abort();
    }
    return handle;
}

static void actor_enqueue_msg(
    sdr_actor_t *a, sdr_actor_runner_fn runner, void *handler_cls, sdr_task_t *reply_task)
{
    sdr_actor_msg_t *msg = (sdr_actor_msg_t *)calloc(1, sizeof(sdr_actor_msg_t));
    if (msg == NULL) abort();
    msg->runner = runner;
    msg->handler_cls = handler_cls;
    msg->reply_task = reply_task;

    sdr_mutex_lock(&a->mu);
    if (a->q_tail == NULL) {
        a->q_head = msg;
        a->q_tail = msg;
    } else {
        a->q_tail->next = msg;
        a->q_tail = msg;
    }
    sdr_cond_signal(&a->cv);
    sdr_mutex_unlock(&a->mu);
}

void *sdr_actor_call(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls)
{
    volatile void *keep_actor = actor_handle;
    volatile void *keep_cls = handler_cls;

    void *task_handle = NULL;
    sdr_task_t *reply = alloc_empty_task_with_handle(&task_handle);
    actor_enqueue_msg(*(sdr_actor_t **)keep_actor, runner, (void *)keep_cls, reply);
    return task_handle;
}

void sdr_actor_send(void *actor_handle, sdr_actor_runner_fn runner, void *handler_cls)
{
    actor_enqueue_msg(*(sdr_actor_t **)actor_handle, runner, handler_cls, NULL);
}

void sdr_actor_stop(void *actor_handle)
{
    sdr_actor_t *a = *(sdr_actor_t **)actor_handle;
    sdr_mutex_lock(&a->mu);
    if (a->joined) {
        sdr_mutex_unlock(&a->mu);
        return;
    }
    a->stop_requested = true;
    a->joined = true;
    sdr_cond_broadcast(&a->cv);
    sdr_thread_t tid = a->tid;
    sdr_mutex_unlock(&a->mu);

    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    sdr_thread_join(tid);
    gc_leave_blocking();
}

/* ============================================================================
 * Stop-The-World GC Root Tracing & Unreachable Handle Cleanup
 * (Called exclusively during STW when all mutator threads are parked!)
 * ============================================================================ */

void sdr_conc_mark_roots(void)
{
    bool progress = true;
    while (progress) {
        progress = false;
        for (sdr_conc_hdr_t *cur = _reg_head; cur != NULL; cur = cur->next) {
            if (cur->pinned_active) {
                if (gc_mark_ptr(cur->gc_handle)) {
                    progress = true;
                }
            }
            if (!cur->pinned_active && !gc_is_obj_marked(cur->gc_handle)) {
                continue;
            }

            switch (cur->kind) {
            case CONC_KIND_MVAR: {
                sdr_mvar_t *m = (sdr_mvar_t *)cur;
                if (m->is_full && m->val_box != NULL) {
                    if (gc_mark_ptr(m->val_box)) progress = true;
                }
                break;
            }
            case CONC_KIND_CHAN: {
                sdr_chan_t *ch = (sdr_chan_t *)cur;
                for (size_t i = 0; i < ch->len; i++) {
                    void *item = ch->buf[(ch->head + i) % ch->buf_cap];
                    if (item != NULL && gc_mark_ptr(item)) {
                        progress = true;
                    }
                }
                break;
            }
            case CONC_KIND_TASK: {
                sdr_task_t *t = (sdr_task_t *)cur;
                if (t->cls_ptr != NULL && gc_mark_ptr(t->cls_ptr)) progress = true;
                if (t->res_box != NULL && gc_mark_ptr(t->res_box)) progress = true;
                break;
            }
            case CONC_KIND_ACTOR: {
                sdr_actor_t *a = (sdr_actor_t *)cur;
                if (a->init_cls != NULL && gc_mark_ptr(a->init_cls)) progress = true;
                if (a->state_box != NULL && gc_mark_ptr(a->state_box)) progress = true;
                for (sdr_actor_msg_t *msg = a->q_head; msg != NULL; msg = msg->next) {
                    if (msg->handler_cls != NULL && gc_mark_ptr(msg->handler_cls)) {
                        progress = true;
                    }
                    if (msg->reply_task != NULL && gc_mark_ptr(msg->reply_task->hdr.gc_handle)) {
                        progress = true;
                    }
                }
                break;
            }
            }
        }
    }
}

void sdr_conc_sweep_unreachable(void)
{
    sdr_conc_hdr_t *cur = _reg_head;
    while (cur != NULL) {
        sdr_conc_hdr_t *next = cur->next;
        if (!cur->pinned_active && !gc_is_obj_marked(cur->gc_handle)) {
            if (cur->prev != NULL) {
                cur->prev->next = cur->next;
            } else {
                _reg_head = cur->next;
            }
            if (cur->next != NULL) {
                cur->next->prev = cur->prev;
            }

            switch (cur->kind) {
            case CONC_KIND_MVAR: {
                sdr_mvar_t *m = (sdr_mvar_t *)cur;
                sdr_mutex_destroy(&m->mu);
                sdr_cond_destroy(&m->full_cv);
                sdr_cond_destroy(&m->empty_cv);
                free(m);
                break;
            }
            case CONC_KIND_CHAN: {
                sdr_chan_t *ch = (sdr_chan_t *)cur;
                sdr_mutex_destroy(&ch->mu);
                sdr_cond_destroy(&ch->not_empty_cv);
                sdr_cond_destroy(&ch->not_full_cv);
                free(ch->buf);
                free(ch);
                break;
            }
            case CONC_KIND_TASK: {
                sdr_task_t *t = (sdr_task_t *)cur;
                free(t);
                break;
            }
            case CONC_KIND_ACTOR: {
                sdr_actor_t *a = (sdr_actor_t *)cur;
                if (!a->joined) {
                    sdr_thread_detach(a->tid);
                }
                sdr_mutex_destroy(&a->mu);
                sdr_cond_destroy(&a->cv);
                free(a);
                break;
            }
            }
        }
        cur = next;
    }
}

void sdr_conc_sleep_ms64(int64_t ms)
{
    if (ms <= 0) return;
    while (ms > INT32_MAX) {
        sdr_conc_sleep_ms(INT32_MAX);
        ms -= INT32_MAX;
    }
    sdr_conc_sleep_ms((int32_t)ms);
}

typedef struct {
    void *arr_ptr;
    int64_t lo;
    int64_t hi;
    sdr_tabulate_chunk_fn64 chunk_fn;
    void *cls_ptr;
} sdr_tabulate_arg64_t;

static void *tabulate_worker_entry64(void *arg_void)
{
    sdr_tabulate_arg64_t *arg = (sdr_tabulate_arg64_t *)arg_void;
    gc_thread_attach(__builtin_frame_address(0));
    arg->chunk_fn(arg->arr_ptr, arg->lo, arg->hi, arg->cls_ptr);
    gc_thread_detach();
    return NULL;
}

void sdr_conc_par_tabulate64(void *arr_ptr, int64_t n, sdr_tabulate_chunk_fn64 chunk_fn, void *cls_ptr)
{
    if (n <= 0 || chunk_fn == NULL) return;
    if (n < 64) {
        chunk_fn(arr_ptr, 0, n, cls_ptr);
        return;
    }
    int32_t workers = sdr_conc_num_cpu();
    if (workers <= 1) {
        chunk_fn(arr_ptr, 0, n, cls_ptr);
        return;
    }
    if (workers > 32) workers = 32;
    if ((int64_t)workers > n) workers = (int32_t)n;

    volatile void *keep_arr = arr_ptr;
    volatile void *keep_cls = cls_ptr;

    int32_t spawned = workers - 1;
    sdr_thread_t tids[32];
    sdr_tabulate_arg64_t args[32];
    int64_t chunk = (n + workers - 1) / workers;
    int32_t launched = 0;

    for (int32_t w = 0; w < spawned; w++) {
        int64_t lo = (int64_t)w * chunk;
        int64_t hi = lo + chunk;
        if (lo >= n) break;
        if (hi > n) hi = n;
        args[launched].arr_ptr = arr_ptr;
        args[launched].lo = lo;
        args[launched].hi = hi;
        args[launched].chunk_fn = chunk_fn;
        args[launched].cls_ptr = cls_ptr;
        if (sdr_thread_create(&tids[launched], tabulate_worker_entry64, &args[launched], false) == 0) {
            launched++;
        } else {
            chunk_fn(arr_ptr, lo, hi, cls_ptr);
        }
    }

    int64_t tail_lo = (int64_t)spawned * chunk;
    if (tail_lo < n) {
        chunk_fn(arr_ptr, tail_lo, n, cls_ptr);
    }

    jmp_buf jb;
    SDR_SAVE_REGS(jb);
    gc_enter_blocking(&jb);
    for (int32_t i = 0; i < launched; i++) {
        sdr_thread_join(tids[i]);
    }
    gc_leave_blocking();

    (void)keep_arr;
    (void)keep_cls;
}
