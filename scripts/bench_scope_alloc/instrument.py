"""Create a measurement-only copy of the native GC. Usage: instrument.py source output."""
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text()

def insert_before(marker, new_code):
    global source
    assert source.count(marker) == 1, marker
    source = source.replace(marker, new_code + marker)

insert_before("    void *raw_base;\n} gc_nursery_t;", "    uintptr_t measured_cur;\n")
insert_before("    n->cur = aligned;", "    n->measured_cur = aligned;\n")
insert_before("static size_t _minor_collections", """static size_t measured_nursery;
static size_t measured_other;
static size_t measured_peak_live;

static void measure_nurseries(void)
{
    for (gc_nursery_t *n = _nurseries_head; n != NULL; n = n->next) {
        measured_nursery += n->cur - n->measured_cur;
        n->measured_cur = n->cur;
    }
}

""")
insert_before("void gc_init_with_stack(size_t", """// Benchmarks run with no concurrent Geisha workers.
static void print_measurement(void)
{
    measure_nurseries();
    fprintf(stderr, "phase1_gc minor=%zu major=%zu allocated_rounded=%zu"
                    " nursery_rounded=%zu peak_gc_live_estimate=%zu last_gc_live_estimate=%zu\\n",
            _minor_collections, _major_collections, measured_nursery + measured_other,
            measured_nursery, measured_peak_live, _last_live_bytes);
}

""")
insert_before("        _gc_heap_inited = true;\n    } else if", "        if (atexit(print_measurement) != 0) abort();\n")
insert_before("    /* Decide Minor vs Major GC */", "    measure_nurseries();\n")
insert_before("                    n->cur = n->base;", "                    n->measured_cur = n->base;\n")
insert_before("    _last_live_bytes = total_live_bytes;", """    if (total_live_bytes > measured_peak_live) measured_peak_live = total_live_bytes;
""")
header_write = "*hdr = make_gc_header(payload_words, noscan, has_mask, ptr_mask);"
insert_before("    header_t *hdr = (header_t *)slot_raw;\n    " + header_write,
              "    __atomic_fetch_add(&measured_other, (payload_words + 1) * WORD_SIZE, __ATOMIC_RELAXED);\n")
insert_before("            header_t *hdr = (header_t *)slot_raw;\n            " + header_write,
              "            __atomic_fetch_add(&measured_other, total_words * WORD_SIZE, __ATOMIC_RELAXED);\n")
insert_before("    _large_total_bytes += map_size;", """    __atomic_fetch_add(&measured_other, (payload_words + 1) * WORD_SIZE, __ATOMIC_RELAXED);
""")
Path(sys.argv[2]).write_text(source)
