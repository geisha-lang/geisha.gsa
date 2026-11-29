# Scoped allocation benchmarks

Use separate baseline and candidate worktrees on the same macOS arm64 machine. Build each with `make runtime wasm-runtime bootstrap`. Run the scripts from the candidate checkout so both worktrees use the same workload and GC instrumentation.

```sh
bash scripts/bench_scope_alloc/measure.sh /path/to/baseline /path/to/results/baseline
bash scripts/bench_scope_alloc/measure.sh /path/to/candidate /path/to/results/candidate
python3 scripts/bench_scope_alloc/compare.py \
  /path/to/results/baseline/micro-normal /path/to/results/candidate/micro-normal
```

The self-hosting benchmark runs `stage2` on the compiler project and compares its LLVM IR with `stage3.ll`. The five microbenchmarks exercise fixed and dynamic local storage, per-iteration objects, growing Vec/StringBuf/StrMap containers, recursive lists and trees, and a returned array consumed by its caller. The timing script warms both executables, interleaves seven runs of 500,000 iterations per scenario, and checks that output agrees.

Timings use the regular runtime. GC metrics come from a separately linked copy of the same runtime. The measurement counts GC allocation bytes rounded to words, including object headers. Nursery cursor deltas account for LLVM-inlined allocations as well as C allocations. The live-byte figures are the collector's estimates sampled after collections. A zero live estimate can also indicate that no collection ran. The instrumentation adds no code to the production build.
