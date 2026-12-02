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
    rss_mb = None
    foot_mb = None
    m_rss = re.search(r"(\d+)\s+maximum resident set size", proc.stderr)
    if m_rss:
        rss_mb = int(m_rss.group(1)) / (1024.0 * 1024.0)
    m_foot = re.search(r"(\d+)\s+peak memory footprint", proc.stderr)
    if m_foot:
        foot_mb = int(m_foot.group(1)) / (1024.0 * 1024.0)
    return dt_ms, rss_mb, foot_mb, proc.stdout.strip()


def main():
    exe = ".exe" if sys.platform == "win32" else ""
    default_bin = os.path.join(ROOT, "build", f"geisha2{exe}")
    if not os.path.exists(default_bin):
        default_bin = os.path.expanduser(f"~/.geisha/bin/geisha{exe}")
    geisha_bin = sys.argv[1] if len(sys.argv) > 1 else default_bin
    repeats = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    print(f"Compiler: {geisha_bin}")
    build(geisha_bin)
    print(f"{'Scenario':<24} {'Wall(ms)':>10} {'MaxRSS(MB)':>12} {'Footprint(MB)':>14} {'Out':>14}")
    print("-" * 78)
    for sid, name, count in SCENARIOS:
        times, rsss, foots = [], [], []
        out = ""
        for _ in range(repeats):
            dt, rss, foot, out = run_once(sid, count)
            times.append(dt)
            if rss is not None:
                rsss.append(rss)
            if foot is not None:
                foots.append(foot)
        rss_s = f"{statistics.median(rsss):>12.2f}" if rsss else f"{'N/A':>12}"
        foot_s = f"{statistics.median(foots):>14.2f}" if foots else f"{'N/A':>14}"
        print(
            f"{name:<24} {statistics.median(times):>10.1f} "
            f"{rss_s} {foot_s} {out:>14}"
        )


if __name__ == "__main__":
    main()
