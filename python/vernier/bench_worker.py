# SPDX-License-Identifier: GPL-3.0-or-later
"""Kernel-probe worker (PANEL): one process = one library build + one thread count.

Protocol: JSON lines on stdin {"cmd": "measure", "key": {...}, "reps": n, "seed": s} | {"cmd": "info"} |
{"cmd": "quit"}; one JSON line per command on stdout. The library is VERNIER_LIB (and its header VERNIER_INCLUDE),
the thread count OMP_NUM_THREADS, both set by the parent (vernier.bench). The probe code is the candidate's (this
file's package); only the library differs between the A and B workers of an A/B comparison.
"""
import json
import os
import sys
import traceback


def _cpu_khz():
    """scaling_cur_freq of the CPU this worker is pinned to (single-CPU affinity), else None."""
    try:
        cpus = os.sched_getaffinity(0)
        if len(cpus) != 1:
            return None
        with open(f"/sys/devices/system/cpu/cpu{next(iter(cpus))}/cpufreq/scaling_cur_freq") as f:
            return float(f.read().strip())
    except (OSError, ValueError):
        return None


def main():
    from . import bench_probes, lowlevel
    ll = lowlevel.load(os.environ.get("VERNIER_LIB"))
    out = sys.stdout
    sys.stdout = sys.stderr  # keep stray prints off the protocol channel
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        msg = json.loads(line)
        cmd = msg.get("cmd")
        if cmd == "quit":
            break
        try:
            if cmd == "info":
                res = {"ok": True, "lib": str(ll.path), "build": ll.build_info(), "mode": ll.mode,
                       "threads": int(os.environ.get("OMP_NUM_THREADS", "0") or 0), "pid": os.getpid()}
            elif cmd == "measure":
                r = bench_probes.measure(ll, msg["key"], reps=int(msg.get("reps", 3)), seed=int(msg.get("seed", 11)))
                extra = {"cpu_khz": _cpu_khz()}   # read while the core is still loaded
                if os.environ.get("VERNIER_DEVICE") == "cuda":
                    from . import bench as _bench
                    gc_clk = _bench.gpu_clocks()
                    if gc_clk:
                        extra["gpu_clocks"] = gc_clk
                    if hasattr(ll.lib, "vn_gpu_tile_end"):
                        ll.lib.vn_gpu_tile_end()
                res = {"ok": True, **r, **extra}
            else:
                res = {"ok": False, "error": f"unknown command {cmd!r}"}
        except Exception as e:  # noqa: BLE001
            res = {"ok": False, "error": f"{type(e).__name__}: {e}", "trace": traceback.format_exc()[-1500:]}
        out.write(json.dumps(res, default=float) + "\n")
        out.flush()


if __name__ == "__main__":
    main()
