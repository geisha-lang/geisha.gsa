"""Interleave baseline and candidate at nanosecond clock resolution."""
from pathlib import Path
from statistics import median
from subprocess import run
import sys
from time import perf_counter_ns

if len(sys.argv) != 3:
    sys.exit("usage: compare.py <baseline/micro-normal> <candidate/micro-normal>")

runs = [(label, Path(path).resolve()) for label, path in zip(("baseline", "candidate"), sys.argv[1:])]
repeats = 7
for scenario in range(1, 6):
    output = None
    times = [[] for _ in runs]
    # Warm each executable before measuring.
    for _, path in runs:
        run([path, str(scenario), "100000"], capture_output=True, check=True)
    for _ in range(repeats):
        for i, (_, path) in enumerate(runs):
            start = perf_counter_ns()
            result = run([path, str(scenario), "500000"], capture_output=True, check=True)
            times[i].append((perf_counter_ns() - start) / 1e9)
            if output is None:
                output = result.stdout
            assert output == result.stdout, (scenario, path)
    for (label, _), samples in zip(runs, times):
        print(scenario, label, "median", f"{median(samples):.5f}", "samples", *(f"{s:.5f}" for s in samples), "checksum", output.decode().strip())
