#include "gc.h"

#include <assert.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static void *collect_minor_worker(void *arg)
{
    (void)arg;
    gc_thread_attach(&arg);
    size_t before = gc_minor_collection_count();
    for (size_t i = 0; i < 1000000 && gc_minor_collection_count() == before; ++i) {
        (void)gc_alloc_atomic(200);
    }
    assert(gc_minor_collection_count() > before);
    gc_thread_detach();
    return NULL;
}

static void trigger_minor_with_owner_idle(void *stack)
{
    pthread_t worker;
    gc_host_leave(3);
    assert(pthread_create(&worker, NULL, collect_minor_worker, NULL) == 0);
    assert(pthread_join(worker, NULL) == 0);
    assert(gc_host_enter(stack) == 3);
}

static void *collect_major_worker(void *arg)
{
    (void)arg;
    gc_thread_attach(&arg);
    gc_collect_major();
    gc_thread_detach();
    return NULL;
}

static void trigger_major_with_owner_idle(void *stack)
{
    pthread_t worker;
    gc_host_leave(3);
    assert(pthread_create(&worker, NULL, collect_major_worker, NULL) == 0);
    assert(pthread_join(worker, NULL) == 0);
    assert(gc_host_enter(stack) == 3);
}

typedef void (*violation_fn)(void *stack);

static void run_expect_wb_violation(const char *label, const char *expected_substr, violation_fn fn)
{
    int pipefd[2];
    assert(pipe(pipefd) == 0);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1], STDERR_FILENO);
        close(pipefd[1]);
        volatile int stack_anchor = 0;
        setenv("GEISHA_GC_VERIFY_WB", "1", 1);
        setenv("GEISHA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();
        fn((void *)&stack_anchor);
        _exit(0);
    }
    close(pipefd[1]);
    char buf[4096];
    size_t total = 0;
    ssize_t n;
    while (total + 1 < sizeof(buf) && (n = read(pipefd[0], buf + total, sizeof(buf) - 1 - total)) > 0) {
        total += (size_t)n;
    }
    buf[total] = '\0';
    close(pipefd[0]);

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGABRT) {
        fprintf(stderr, "FAIL [%s]: expected SIGABRT, got status=0x%x, stderr:\n%s\n", label, status, buf);
        exit(1);
    }
    if (strstr(buf, expected_substr) == NULL) {
        fprintf(stderr, "FAIL [%s]: missing expected diagnostic '%s' in stderr:\n%s\n", label, expected_substr, buf);
        exit(1);
    }
}

static void violate_masked_old_nursery(void *stack)
{
    /* Word 0 = scalar tag, Word 1 = pointer (mask = 0x2) */
    uintptr_t *old_obj = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
    old_obj[0] = 42;
    old_obj[1] = 0;
    gc_collect_major(); /* Promote old_obj to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_obj)! */
    old_obj[1] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_slab_old_object(void *stack)
{
    uintptr_t *old_slab = (uintptr_t *)gc_alloc(1024);
    gc_collect_major(); /* Promote 1024-byte slab object to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_slab)! */
    old_slab[5] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_large_old_object(void *stack)
{
    uintptr_t *old_large = (uintptr_t *)gc_alloc(8192);
    gc_collect_major(); /* Promote to Old */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(old_large)! */
    old_large[3] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_scoped_ptr_array(void *stack)
{
    uint64_t *arr = (uint64_t *)gs_scoped_ptr_alloc(4, sizeof(void *), NULL, 1);
    gc_collect_major(); /* Mark scoped_ptr_array Old & clean */

    void *young = gc_alloc_atomic(32);
    /* Deliberately OMIT gc_write_barrier(arr)! */
    ((void **)(arr + 1))[2] = young;
    trigger_minor_with_owner_idle(stack);
}

static void violate_scanned_region_prefix(void *stack)
{
    gs_scanned_region_t reg;
    gs_region_scanned_enter(&reg);
    /* 2 words, mask = bit 1 (word 1 is a GC pointer) */
    uint64_t *node = (uint64_t *)gs_region_scanned_alloc(&reg, (UINT64_C(2) << 8) | 2u);
    node[0] = 1;
    node[1] = 0;
    gc_collect_major(); /* Advances scanned_used past node */

    void *young = gc_alloc_atomic(32);
    /* Mutating an already-scanned region node violates scanned-region immutability */
    node[1] = (uintptr_t)young;
    trigger_minor_with_owner_idle(stack);
    gs_region_scanned_release(&reg);
}

static void violate_stale_remembered_bit(void *stack)
{
    void *old_noscan = gc_alloc_atomic(32);
    gc_collect_major(); /* Promote to Old */

    /* Corrupt header: set HEADER_REMEMBERED_BIT without inserting into any remset */
    header_t *hp = (header_t *)old_noscan - 1;
    __atomic_fetch_or(hp, HEADER_REMEMBERED_BIT, __ATOMIC_RELAXED);
    trigger_minor_with_owner_idle(stack);
}

static void *orphan_remset_worker(void *arg)
{
    uintptr_t *old_box = (uintptr_t *)arg;
    gc_thread_attach(&arg);
    void *young = gc_alloc_atomic(32);
    memset(young, 0x77, 32);
    old_box[1] = (uintptr_t)young;
    gc_write_barrier(old_box);
    /* Detach transfers old_box from worker remset to _orphan_remset */
    gc_thread_detach();
    return NULL;
}

static uintptr_t alloc_and_hide_nursery_obj(void);

static void test_orphan_remset_and_live_nursery_poison(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("GEISHA_GC_VERIFY_WB", "1", 1);
        setenv("GEISHA_GC_POISON", "1", 1);
        setenv("GEISHA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Explicitly root anchor & old_box so they stay live across owner-idle GCs */
        static void *g_anchor = NULL;
        static void *g_old_box = NULL;
        gc_register_root(&g_anchor);
        gc_register_root(&g_old_box);

        g_anchor = gc_alloc_atomic(32);
        memset(g_anchor, 0x55, 32);
        uintptr_t hidden_victim = alloc_and_hide_nursery_obj();
        uintptr_t *old_box = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
        old_box[0] = 9;
        old_box[1] = 0;
        g_old_box = old_box;

        /* Major GC with g_anchor live in the SAME nursery as hidden_victim exercises
         * the live_count > 0 per-object nursery poisoning path! */
        trigger_major_with_owner_idle((void *)&stack_anchor);

        const unsigned char *live_bytes = (const unsigned char *)g_anchor;
        for (size_t i = 0; i < 32; ++i) {
            if (live_bytes[i] != 0x55) {
                fprintf(stderr, "FAIL [live_nursery_poison]: live anchor corrupted at %zu (0x%02x)\n", i, live_bytes[i]);
                _exit(2);
            }
        }
        const volatile unsigned char *dead_bytes =
            (const volatile unsigned char *)(hidden_victim ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (dead_bytes[i] != 0xDE) {
                fprintf(stderr, "FAIL [live_nursery_poison]: dead victim not poisoned at %zu (0x%02x)\n", i, dead_bytes[i]);
                _exit(3);
            }
        }

        /* Orphan remset positive test: detached worker records Old -> Young in _orphan_remset */
        pthread_t worker;
        assert(pthread_create(&worker, NULL, orphan_remset_worker, old_box) == 0);
        assert(pthread_join(worker, NULL) == 0);
        trigger_minor_with_owner_idle((void *)&stack_anchor);
        assert(gc_wb_verify_count() >= 1);
        const unsigned char *child = (const unsigned char *)old_box[1];
        for (size_t i = 0; i < 32; ++i) {
            if (child[i] != 0x77) {
                fprintf(stderr, "FAIL [orphan_remset]: young child corrupted at %zu (0x%02x)\n", i, child[i]);
                _exit(4);
            }
        }
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [orphan_remset_and_live_nursery_poison]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static uintptr_t alloc_and_hide_nursery_obj(void)
{
    void *victim = gc_alloc_masked(32, 0ULL);
    memset(victim, 0xAA, 32);
    return (uintptr_t)victim ^ 0x5A5A5A5A5A5A5A5AULL;
}

static uintptr_t alloc_and_hide_noscan_slab_obj(void)
{
    void *victim = gc_alloc_atomic(32);
    memset(victim, 0xBB, 32);
    return (uintptr_t)victim ^ 0x5A5A5A5A5A5A5A5AULL;
}

__attribute__((noinline)) static unsigned char *alloc_interior_ptr_atomic(size_t size, size_t offset, unsigned char fill)
{
    unsigned char *base = (unsigned char *)gc_alloc_atomic(size);
    memset(base, fill, size);
    return base + offset;
}

__attribute__((noinline)) static unsigned char *alloc_interior_ptr_nursery(size_t size, size_t offset, unsigned char fill)
{
    unsigned char *base = (unsigned char *)gc_alloc_masked(size, 0ULL);
    memset(base, fill, size);
    return base + offset;
}

static void test_interior_pointer_stack_roots(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("GEISHA_GC_POISON", "1", 1);
        setenv("GEISHA_GC_VERIFY_WB", "1", 1);
        setenv("GEISHA_GC_STRESS", "0", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Only interior pointers remain live across Major GC (models LLVM post-indexed
         * `ldr w1, [x20], #8` and byte-cursor GEPs hoisted across allocation safepoints).
         * Cover pointer nurseries, small noscan slabs, larger slabs, and large objects. */
        volatile unsigned char *nurs_p8 = alloc_interior_ptr_nursery(64, 8, 0x41);
        volatile unsigned char *nurs_p11 = alloc_interior_ptr_nursery(64, 11, 0x42);
        volatile unsigned char *ns_slab_p11 = alloc_interior_ptr_atomic(64, 11, 0x45);
        volatile unsigned char *slab_p27 = alloc_interior_ptr_atomic(1024, 27, 0x43);
        volatile unsigned char *large_p1027 = alloc_interior_ptr_atomic(8192, 1027, 0x44);

        gc_collect_major();

        assert(*nurs_p8 == 0x41);
        assert(*nurs_p11 == 0x42);
        assert(*ns_slab_p11 == 0x45);
        assert(*slab_p27 == 0x43);
        assert(*large_p1027 == 0x44);
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [interior_pointer_stack_roots]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

static void test_positive_stress_and_poison(void)
{
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        volatile int stack_anchor = 0;
        setenv("GEISHA_GC_STRESS", "1", 1);
        setenv("GEISHA_GC_STRESS_MAJOR", "4", 1);
        setenv("GEISHA_GC_VERIFY_WB", "1", 1);
        setenv("GEISHA_GC_POISON", "1", 1);
        gc_init_with_stack(4096, (void *)&stack_anchor);
        gc_enable_generational();

        /* Keep one survivor in the nursery and one in the 32B noscan slab */
        void *anchor = gc_alloc_atomic(32);
        uintptr_t *old_box = (uintptr_t *)gc_alloc_masked(16, 0x2ULL);
        old_box[0] = 7;
        old_box[1] = (uintptr_t)anchor;

        /* Mutate old_box properly WITH write barrier across many stress collections */
        for (int i = 0; i < 40; ++i) {
            void *fresh = gc_alloc_atomic(24);
            memset(fresh, (unsigned char)(i + 1), 24);
            old_box[1] = (uintptr_t)fresh;
            gc_write_barrier(old_box);
        }

        assert(gc_minor_collection_count() >= 10);
        assert(gc_major_collection_count() >= 3);
        assert(gc_wb_verify_count() == gc_minor_collection_count());

        /* Pin same-nursery and same-noscan-slab survivors so both regions stay mapped
         * while verifying dead slots in both regions are poisoned with 0xDE. */
        int64_t nurs_pin = gc_handle_new(gc_alloc_masked(32, 0ULL));
        uintptr_t hidden_nurs = alloc_and_hide_nursery_obj();
        int64_t slab_pin = gc_handle_new(gc_alloc_atomic(32));
        uintptr_t hidden_slab = alloc_and_hide_noscan_slab_obj();
        trigger_major_with_owner_idle((void *)&stack_anchor);
        const volatile unsigned char *poisoned_nurs =
            (const volatile unsigned char *)(hidden_nurs ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (poisoned_nurs[i] != 0xDE) {
                fprintf(stderr, "FAIL [poison_nursery]: expected 0xDE at offset %zu, got 0x%02x\n", i, poisoned_nurs[i]);
                _exit(2);
            }
        }
        const volatile unsigned char *poisoned_slab =
            (const volatile unsigned char *)(hidden_slab ^ 0x5A5A5A5A5A5A5A5AULL);
        for (size_t i = 0; i < 32; ++i) {
            if (poisoned_slab[i] != 0xDE) {
                fprintf(stderr, "FAIL [poison_noscan_slab]: expected 0xDE at offset %zu, got 0x%02x\n", i, poisoned_slab[i]);
                _exit(3);
            }
        }
        gc_handle_free(nurs_pin);
        gc_handle_free(slab_pin);
        (void)anchor;
        (void)old_box;
        _exit(0);
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL [positive_stress_and_poison]: child exited with status=0x%x\n", status);
        exit(1);
    }
}

int main(void)
{
    run_expect_wb_violation("wb_masked_old_nursery", "mask=0x0000000002", violate_masked_old_nursery);
    run_expect_wb_violation("wb_slab_old_object", "region=slab", violate_slab_old_object);
    run_expect_wb_violation("wb_large_old_object", "region=large", violate_large_old_object);
    run_expect_wb_violation("wb_scoped_ptr_array", "scoped_ptr_array", violate_scoped_ptr_array);
    run_expect_wb_violation("wb_scanned_region_prefix", "scanned_region", violate_scanned_region_prefix);
    run_expect_wb_violation("wb_stale_remembered_bit", "missing from remsets", violate_stale_remembered_bit);
    test_positive_stress_and_poison();
    test_orphan_remset_and_live_nursery_poison();
    test_interior_pointer_stack_roots();
    puts("GC_STRESS_VERIFIER_OK");
    return 0;
}
