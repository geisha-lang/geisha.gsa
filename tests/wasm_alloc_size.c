#include "wasm_alloc_size.h"

int main(void)
{
    /* All cases exercise arithmetic without allocating or growing memory. */
    if (wasm_object_size(0) != 16u || wasm_object_size(9) != 24u) return 1;
    if (wasm_object_size((int64_t)UINT32_MAX - 15) != UINT32_MAX - 7u) return 2;
    if (wasm_object_size((int64_t)UINT32_MAX - 14) != 0u) return 3;
    if (wasm_object_size((int64_t)UINT32_MAX + 1) != 0u) return 4;
    if (wasm_object_size(INT64_MAX) != 0u) return 5;

    wasm_segment_size_t size;
    if (!wasm_segment_size(16u, 16u, &size)
        || size.payload_bytes != SEG_DEFAULT_BYTES
        || size.bitmap_words != 1024u
        || size.meta_bytes != 4112u
        || size.total_bytes != SEG_DEFAULT_BYTES + 4112u) return 6;
    if (!wasm_segment_size(SEG_DEFAULT_BYTES + 1u, 16u, &size)
        || size.payload_bytes != SEG_DEFAULT_BYTES + WASM_PAGE_BYTES) return 7;
    if (!wasm_segment_size(0xfc0f0000u, 16u, &size)
        || size.total_bytes != 4294917136u) return 8;
    if (wasm_segment_size(0xfc0f0001u, 16u, &size)) return 9;
    if (wasm_segment_size(UINT32_MAX, 16u, &size)) return 10;

    if (!wasm_bump_fits(UINT32_MAX - 31u, UINT32_MAX - 7u, 24u)) return 11;
    if (wasm_bump_fits(UINT32_MAX - 31u, UINT32_MAX - 7u, 32u)) return 12;
    if (wasm_bump_fits(16u, 32u, 24u)) return 13;

    uint64_t bytes = 0;
    if (!wasm_pointer_array_bytes(0, 8, &bytes) || bytes != 8u) return 14;
    if (!wasm_pointer_array_bytes(UINT32_MAX - 8u, 1, &bytes) || bytes != UINT32_MAX) return 15;
    if (wasm_pointer_array_bytes(UINT32_MAX - 7u, 1, &bytes)) return 16;
    if (wasm_pointer_array_bytes(INT64_MAX, INT64_MAX, &bytes)) return 17;
    if (wasm_pointer_array_bytes(-1, 8, &bytes)) return 18;
    if (wasm_pointer_array_bytes(1, 0, &bytes)) return 19;

    /* Full pointer array: length field, object header, bitmap and page rounding. */
    const uint32_t max_payload = UINT32_C(0xfc0f0000);
    int64_t count = (int64_t)((max_payload - 16u) / 8u);
    if (!wasm_pointer_array_bytes(count, 8, &bytes)) return 20;
    uint32_t total = wasm_object_size((int64_t)bytes);
    if (total == 0u || !wasm_segment_size(total, 16u, &size)) return 21;
    if (!wasm_pointer_array_bytes(count + 1, 8, &bytes)) return 22;
    total = wasm_object_size((int64_t)bytes);
    if (total == 0u || wasm_segment_size(total, 16u, &size)) return 23;
    return 0;
}
