#ifndef SDRVALUE_H
#define SDRVALUE_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

typedef uintptr_t header_t;
typedef header_t value_t;

#define WORD_SIZE (sizeof(void *))

/*
 * 64-bit Object Header Layout (stored immediately before every 8-byte-aligned payload):
 *   Bit  0:      HEADER_NOSCAN_BIT      (1 = leaf object containing no GC pointers)
 *   Bit  1:      HEADER_REMEMBERED_BIT  (1 = old-gen object already recorded in thread remset)
 *   Bit  2:      HEADER_HAS_MASK_BIT    (1 = bits [24..63] hold an exact 40-bit word pointer mask)
 *   Bits 3..20:  payload_words          (18 bits, up to 262,143 words; large objs use gc_large_t)
 *   Bit  21:     HEADER_TYPEDESC_BIT    (1 = bits [24..63] hold a 1-based gc_type_desc_t ID for >40w exact scan)
 *   Bit  22:     HEADER_LARGE_CARD_BIT  (1 = large non-noscan object with 512 B card table)
 *   Bit  23:     HEADER_OLD_BIT         (1 = survived >=1 GC; used by inline write-barrier fast path)
 *   Bits 24..63: ptr_mask / desc_id     (40-bit exact pointer bitmask or type_desc ID)
 */
#define HEADER_NOSCAN_BIT      ((header_t)1ULL)
#define HEADER_REMEMBERED_BIT  ((header_t)2ULL)
#define HEADER_HAS_MASK_BIT    ((header_t)4ULL)
#define HEADER_TYPEDESC_BIT    ((header_t)1ULL << 21u)
#define HEADER_LARGE_CARD_BIT  ((header_t)1ULL << 22u)
#define HEADER_OLD_BIT         ((header_t)1ULL << 23u)
#define HEADER_WORDS_SHIFT     3u
#define HEADER_WORDS_MASK      ((header_t)0x3FFFFULL)
#define HEADER_MASK_SHIFT      24u

/* ABI / Layout guards shared with LLVM IR codegen (`src/codegen/ir.sdr` & `src/codegen.sdr`) */
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(void *) == 8u, "LP64 WORD_SIZE must be 8 bytes");
_Static_assert(sizeof(header_t) == 8u, "LP64 object header must be 8 bytes");
_Static_assert(HEADER_NOSCAN_BIT == 1ULL, "emitInlineNurseryAlloc assumes HEADER_NOSCAN_BIT == 1");
_Static_assert(HEADER_REMEMBERED_BIT == 2ULL, "emitInlineWriteBarrier assumes HEADER_REMEMBERED_BIT == 2");
_Static_assert(HEADER_HAS_MASK_BIT == 4ULL, "emitInlineNurseryAlloc assumes HEADER_HAS_MASK_BIT == 4");
_Static_assert(HEADER_WORDS_SHIFT == 3u, "emitInlineNurseryAlloc assumes HEADER_WORDS_SHIFT == 3");
_Static_assert(HEADER_TYPEDESC_BIT == 2097152ULL, "HEADER_TYPEDESC_BIT must be bit 21");
_Static_assert(HEADER_LARGE_CARD_BIT == 4194304ULL, "HEADER_LARGE_CARD_BIT must be bit 22");
_Static_assert(HEADER_OLD_BIT == 8388608ULL, "emitInlineWriteBarrier assumes HEADER_OLD_BIT == 8388608");
_Static_assert((HEADER_OLD_BIT | HEADER_REMEMBERED_BIT) == 8388610ULL,
               "emitInlineWriteBarrier assumes (HEADER_OLD_BIT | HEADER_REMEMBERED_BIT) == 8388610");
_Static_assert(HEADER_MASK_SHIFT == 24u, "emitInlineNurseryAlloc assumes HEADER_MASK_SHIFT == 24");
#endif

/* Pointer `p` points to object payload right after the 1-word header */
#define Get_head(p) (*((header_t *)(p) - 1))
#define Header_size (sizeof(header_t))

#define Is_noscan_hdr(h)     (((h) & HEADER_NOSCAN_BIT) != 0)
#define Is_remembered_hdr(h) (((h) & HEADER_REMEMBERED_BIT) != 0)
#define Has_ptr_mask_hdr(h)  (((h) & HEADER_HAS_MASK_BIT) != 0)
#define Is_typedesc_hdr(h)   (((h) & HEADER_TYPEDESC_BIT) != 0)
#define Is_large_card_hdr(h) (((h) & HEADER_LARGE_CARD_BIT) != 0)
#define Get_payload_words_hdr(h) ((size_t)(((h) >> HEADER_WORDS_SHIFT) & HEADER_WORDS_MASK))
#define Get_ptr_mask_hdr(h)      ((uint64_t)((h) >> HEADER_MASK_SHIFT))
#define Get_typedesc_id_hdr(h)   ((uint32_t)((h) >> HEADER_MASK_SHIFT))

static inline header_t make_gc_header(size_t payload_words, bool noscan, bool has_mask, uint64_t ptr_mask)
{
    header_t w = ((header_t)(payload_words & HEADER_WORDS_MASK)) << HEADER_WORDS_SHIFT;
    header_t flags = (noscan ? HEADER_NOSCAN_BIT : (header_t)0)
                   | (has_mask ? HEADER_HAS_MASK_BIT : (header_t)0);
    header_t m = has_mask ? (((header_t)ptr_mask) << HEADER_MASK_SHIFT) : (header_t)0;
    return w | flags | m;
}

#endif
