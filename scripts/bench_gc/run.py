#!/usr/bin/env python3
import os
import re
import statistics
import subprocess
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
WORKLOAD = os.path.join(os.path.dirname(__file__), "workload.gsa")
BIN = os.path.join(ROOT, "build", "bench_gc_bin")

SCENARIOS = [
    (1, "short_lived_alloc", 25000),
    (2, "large_graph_traverse", 15000),
    (3, "large_array_wb", 400),
    (4, "streaming_large_rss", 2000),
    (5, "multicore_par", 12000),
]


def build(geisha_bin: str):
    rt_lib = os.path.join(ROOT, "build", "libgeisha_runtime.a")
    cmd = [geisha_bin, "--no-cache", "-O2", "--runtime", rt_lib, "-o", BIN, WORKLOAD]
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if res.returncode != 0:
        print("Build failed:", res.stderr, res.stdout, file=sys.stderr)
        sys.exit(1)


def run_once(scenario_id: int, count: int):
    t0 = time.perf_counter()
    if sys.platform == "darwin":
        proc = subprocess.run(
            ["/usr/bin/time", "-l", BIN, str(scenario_id), str(count)],
            capture_output=True,
            text=True,
        )
    else:
        proc = subprocess.run(
            [BIN, str(scenario_id), str(count)],
            capture_output=True,
            text=True,
        )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if proc.returncode != 0:
        print(f"Scenario {scenario_id} failed: {proc.stderr}", file=sys.stderr)
        sys.exit(1)
    rss_mb = 0.0
    foot_mb = 0.0
    m_rss = re.search(r"(\d+)\s+maximum resident set size", proc.stderr)
    if m_rss:
        rss_mb = int(m_rss.group(1)) / (1024.0 * 1024.0)
    m_foot = re.search(r"(\d+)\s+peak memory footprint", proc.stderr)
    if m_foot:
        foot_mb = int(m_foot.group(1)) / (1024.0 * 1024.0)
    return dt_ms, rss_mb, foot_mb, proc.stdout.strip()


def main():
    geisha_bin = sys.argv[1] if len(sys.argv) > 1 else os.path.expanduser("~/.geisha/bin/geisha")
    repeats = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    build(geisha_bin)
    print(f"{'Scenario':<24} {'Wall(ms)':>10} {'MaxRSS(MB)':>12} {'Footprint(MB)':>14} {'Out':>14}")
    print("-" * 78)
    for sid, name, count in SCENARIOS:
        times, rsss, foots = [], [], []
        out = ""
        for _ in range(repeats):
            dt, rss, foot, out = run_once(sid, count)
            times.append(dt)
            rsss.append(rss)
            foots.append(foot)
        print(
            f"{name:<24} {statistics.median(times):>10.1f} "
            f"{statistics.median(rsss):>12.2f} {statistics.median(foots):>14.2f} {out:>14}"
        )


if __name__ == "__main__":
    main()
