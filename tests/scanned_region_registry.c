#include "gc.h"

#include <assert.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <time.h>
#include <unistd.h>

#ifndef __has_feature
#define __has_feature(x) 0
#endif
#if __has_feature(address_sanitizer) || defined(__SANITIZE_ADDRESS__)
#include <sanitizer/asan_interface.h>
#else
#define ASAN_POISON_MEMORY_REGION(p, bytes) ((void)(p), (void)(bytes))
#define ASAN_UNPOISON_MEMORY_REGION(p, bytes) ((void)(p), (void)(bytes))
#endif

static unsigned cleaned[4];

static void record_cleanup(void *index)
{
    ++cleaned[(uintptr_t)index];
}

static uintptr_t new_object(unsigned index)
{
    void *object = gc_alloc_atomic(40);
    assert(gc_cleanup_register(object, record_cleanup, (void *)(uintptr_t)index, 0));
    return (uintptr_t)object;
}

static uint64_t *append(sdr_scanned_region_t *frame, uintptr_t ordinary, uintptr_t skipped)
{
    /* Three payload words. Scan word 1 only. */
    uint64_t *node = sdr_region_scanned_alloc(frame, (UINT64_C(2) << 8) | 3);
    node[0] = 1;
    node[1] = ordinary;
    node[2] = skipped;
    return node;
}

static void *collect_on_worker(void *major)
{
    gc_thread_attach(&major);
    if (major != NULL) {
        gc_collect_major();
    } else {
        size_t before = gc_minor_collection_count();
        for (size_t i = 0; i < 1000000 && gc_minor_collection_count() == before; ++i) {
            (void)gc_alloc_atomic(200);
        }
        assert(gc_minor_collection_count() > before);
    }
    gc_thread_detach();
    return NULL;
}

static void collect_with_owner_idle(void *stack, bool major)
{
    pthread_t worker;
    gc_host_leave(3);
    assert(pthread_create(&worker, NULL, collect_on_worker, (void *)(uintptr_t)major) == 0);
    assert(pthread_join(worker, NULL) == 0);
    assert(gc_host_enter(stack) == 3);
}

static atomic_int collectors_ready;
static atomic_int collectors_entered;
static atomic_bool collectors_go;

static void *force_major(void *arg)
{
    gc_thread_attach(&arg);
    atomic_fetch_add(&collectors_ready, 1);
    while (!atomic_load(&collectors_go)) sched_yield();
    atomic_fetch_add(&collectors_entered, 1);
    gc_collect_major();
    gc_thread_detach();
    return NULL;
}

static void collect_concurrently(void)
{
    size_t before = gc_major_collection_count();
    pthread_t first, second;
    alarm(15);
    assert(pthread_create(&first, NULL, force_major, NULL) == 0);
    assert(pthread_create(&second, NULL, force_major, NULL) == 0);
    while (atomic_load(&collectors_ready) != 2) sched_yield();
    atomic_store(&collectors_go, true);
    while (atomic_load(&collectors_entered) != 2) sched_yield();
    /* Both requests can reach the in-progress epoch while this registered
     * thread is still running. Leaving it running keeps the first GC open. */
    nanosleep(&(struct timespec){.tv_nsec = 50000000}, NULL);
    gc_enter_blocking_capture();
    assert(pthread_join(first, NULL) == 0);
    assert(pthread_join(second, NULL) == 0);
    gc_leave_blocking();
    alarm(0);
    assert(gc_major_collection_count() == before + 2);
}

int main(int argc, char **argv)
{
    (void)argc;
    gc_init_with_stack(4096, &argv);
    gc_enable_generational();

    sdr_scanned_region_t outer;
    sdr_region_scanned_enter(&outer);
    uint64_t *first = append(&outer, new_object(0), new_object(1));
    for (size_t i = 0; i < 700; ++i) append(&outer, 0, (uintptr_t)first);
    collect_with_owner_idle(&argv, true);
    assert(cleaned[0] == 0 && cleaned[1] == 1);

    /* Fill the old head, then add a new slab while a second frame is live. */
    for (size_t i = 0; i < 600; ++i) append(&outer, 0, (uintptr_t)first);
    append(&outer, new_object(2), (uintptr_t)first);
    sdr_scanned_region_t inner;
    sdr_region_scanned_enter(&inner);
    append(&inner, new_object(3), 0);

    /* The already scanned prefix must not be read in either minor. */
    ASAN_POISON_MEMORY_REGION(first - 1, 4 * sizeof(uint64_t));
    collect_with_owner_idle(&argv, false);
    sdr_region_scanned_release(&inner);
    collect_with_owner_idle(&argv, false);
    ASAN_UNPOISON_MEMORY_REGION(first - 1, 4 * sizeof(uint64_t));
    assert(cleaned[0] == 0 && cleaned[2] == 0 && cleaned[3] == 0);

    collect_with_owner_idle(&argv, true);
    assert(cleaned[0] == 0 && cleaned[2] == 0 && cleaned[3] == 1);
    sdr_region_scanned_release(&outer);

    /* Reused slabs must start at a fresh scan cursor. */
    sdr_region_scanned_enter(&outer);
    append(&outer, 0, 0);
    collect_with_owner_idle(&argv, true);
    sdr_region_scanned_release(&outer);
    for (unsigned i = 0; i < 4; ++i) assert(cleaned[i] == 1);
    gc_trim();
    collect_concurrently();
    puts("SCANNED_REGION_REGISTRY_OK");
}
