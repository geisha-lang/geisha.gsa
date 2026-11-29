#ifndef GEISHA_WASM_ALLOC_SIZE_H
#define GEISHA_WASM_ALLOC_SIZE_H

#include <stdbool.h>
#include <stdint.h>

#define WASM_PAGE_BYTES   65536u
#define SEG_DEFAULT_BYTES (4u * WASM_PAGE_BYTES)

typedef struct wasm_segment_size_t {
    uint32_t payload_bytes;
    uint32_t bitmap_words;
    uint32_t meta_bytes;
    uint32_t total_bytes;
} wasm_segment_size_t;

/* Zero denotes an unrepresentable object size, including the aligned header. */
static inline uint32_t wasm_object_size(int64_t bytes)
{
    uint64_t payload = bytes > 0 ? (uint64_t)bytes : 8u;
    uint64_t total = ((payload + 7u) & ~(uint64_t)7u) + 8u;
    return total <= UINT32_MAX ? (uint32_t)total : 0u;
}

static inline bool wasm_segment_size(uint32_t minimum, uint32_t header_bytes,
                                     wasm_segment_size_t *out)
{
    uint64_t payload = minimum > SEG_DEFAULT_BYTES
        ? ((uint64_t)minimum + WASM_PAGE_BYTES - 1u) & ~(uint64_t)(WASM_PAGE_BYTES - 1u)
        : SEG_DEFAULT_BYTES;
    uint64_t bitmap_words = ((payload >> 3) + 31u) >> 5;
    uint64_t meta = ((uint64_t)header_bytes + bitmap_words * 4u + 7u) & ~(uint64_t)7u;
    uint64_t total = meta + payload;
    if (total > UINT32_MAX) return false;

    *out = (wasm_segment_size_t) {
        .payload_bytes = (uint32_t)payload,
        .bitmap_words = (uint32_t)bitmap_words,
        .meta_bytes = (uint32_t)meta,
        .total_bytes = (uint32_t)total,
    };
    return true;
}

static inline bool wasm_pointer_array_bytes(int64_t length, int64_t stride, uint64_t *bytes)
{
    if (length < 0 || stride <= 0 ||
        (uint64_t)length > (UINT32_MAX - 8u) / (uint64_t)stride) {
        return false;
    }
    *bytes = 8u + (uint64_t)length * (uint64_t)stride;
    return true;
}

static inline bool wasm_bump_fits(uint32_t cursor, uint32_t end, uint32_t bytes)
{
    return (uint64_t)cursor + bytes <= end;
}

#endif
