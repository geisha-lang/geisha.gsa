#include "gc.h"

#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct {
    uintptr_t scalar;
    void *first;
    void *second;
} element;

static const uint32_t offsets[] = {offsetof(element, first), offsetof(element, second)};
static unsigned cleaned[5];

static void record_cleanup(void *index)
{
    ++cleaned[(uintptr_t)index];
}

static void *new_object(unsigned index)
{
    void *object = gc_alloc_atomic(40);
    assert(gc_cleanup_register(object, record_cleanup, (void *)(uintptr_t)index, 0));
    return object;
}

static void *collect_on_worker(void *reason)
{
    gc_thread_attach(&reason);
    if (reason != NULL) {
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

static void *detach_with_live_array(void *arg)
{
    gc_thread_attach(&arg);
    uint64_t *array = sdr_scoped_ptr_alloc(1, sizeof(void *), NULL, 1);
    ((void **)(array + 1))[0] = new_object(4);
    gc_thread_detach();
    return NULL;
}

int main(int argc, char **argv)
{
    (void)argc;
    gc_init_with_stack(4096, &argv);

    long page_size = sysconf(_SC_PAGESIZE);
    assert(page_size > 0);
    uint64_t *tail = sdr_scoped_ptr_alloc(3 * page_size / (int64_t)sizeof(void *), sizeof(void *), NULL, 1);
    uintptr_t data = (uintptr_t)(tail + 1);
    void *guard_page = (void *)((data + (uintptr_t)page_size - 1) / (uintptr_t)page_size * (uintptr_t)page_size);
    uint64_t *middle = sdr_scoped_ptr_alloc(3, sizeof(element), offsets, 2);
    uint64_t *head = sdr_scoped_ptr_alloc(0, sizeof(void *), NULL, 1);
    assert(head[0] == 0 && !(middle[-1] & HEADER_OLD_BIT));
    assert(Get_payload_words_hdr(middle[-1]) == 0 && !Has_ptr_mask_hdr(middle[-1]));
    assert(middle[-1] != make_gc_header(HEADER_WORDS_MASK + 1u, false, false, 0));
    element *slots = (element *)(middle + 1);
    assert(slots[2].second == NULL);
    slots[2].scalar = (uintptr_t)new_object(0);
    slots[2].first = new_object(1);
    ((void **)guard_page)[0] = new_object(2);

    collect_with_owner_idle(&argv, true);
    assert(cleaned[0] == 1 && cleaned[1] == 0 && cleaned[2] == 0);
    assert((middle[-1] & (HEADER_OLD_BIT | HEADER_REMEMBERED_BIT)) == HEADER_OLD_BIT);

    /* A write before enabling generational GC also invalidates a clean array. */
    slots[0].first = NULL;
    gc_write_barrier(middle);
    assert(middle[-1] & HEADER_REMEMBERED_BIT);
    gc_enable_generational();

    /* A clean Minor collection cannot read even one slot on this page. */
    assert(mprotect(guard_page, (size_t)page_size, PROT_NONE) == 0);
    collect_with_owner_idle(&argv, false);
    assert(mprotect(guard_page, (size_t)page_size, PROT_READ | PROT_WRITE) == 0);
    assert(cleaned[2] == 0);

    slots[1].second = new_object(3);
    gc_write_barrier(middle);
    assert(middle[-1] & HEADER_REMEMBERED_BIT);
    collect_with_owner_idle(&argv, false);
    assert(cleaned[1] == 0 && cleaned[2] == 0 && cleaned[3] == 0);
    assert((middle[-1] & (HEADER_OLD_BIT | HEADER_REMEMBERED_BIT)) == HEADER_OLD_BIT);

    sdr_scoped_ptr_free(middle);
    collect_with_owner_idle(&argv, true);
    assert(cleaned[1] == 1 && cleaned[3] == 1 && cleaned[2] == 0);

    sdr_scoped_ptr_free(tail);
    sdr_scoped_ptr_free(head);
    pthread_t worker;
    assert(pthread_create(&worker, NULL, detach_with_live_array, NULL) == 0);
    assert(pthread_join(worker, NULL) == 0);
    collect_with_owner_idle(&argv, true);
    for (unsigned i = 0; i < 5; ++i) assert(cleaned[i] == 1);
    puts("SCOPED_POINTER_REGISTRY_OK");
}
