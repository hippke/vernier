# SPDX-License-Identifier: GPL-3.0-or-later
"""`vernier bench` (PANEL): frontier panel, kernel prices at the panel's shapes, smoke and merge levels, time shares.

    vernier bench panel                       rebuild bench/panel/frontier.json from the frozen plans + T1 anchors
    vernier bench kernels [--threads 1,8]     fingerprint + reference benchmark, then every (kernel, shape) of the
                                              panel measured by the real library kernels -> prices JSON
    vernier bench timeshare --prices F        predicted time per kernel family per budget -> bench/reports/timeshare.*
    vernier bench smoke --baseline REV        build REV and the working tree, T0 + unit tests on the candidate, kernel
                                              shape set A/B INTERLEAVED on this VM, re-price the panel, verdict
    vernier bench merge [--baseline REV]      smoke + end-to-end anchors measured vs predicted + planner re-run
                                              (frontier score D(budget)) -> bench/baseline/<fingerprint>.json

Model: wall(design) = sum over kernel groups of units x ns_per_unit(kernel, variant, impl, shape) (bench_calls).
A/B comparisons are only made between two workers on the SAME machine in one session, interleaved per shape
(A B B A ...), same thread count.
"""
import argparse
import copy
import datetime
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

from . import bench_calls as _bc
from . import prices as _prices

ROOT = Path(__file__).resolve().parents[2]
PANEL_DIR = ROOT / "bench" / "panel"
BASELINE_DIR = ROOT / "bench" / "baseline"
REPORT_DIR = ROOT / "bench" / "reports"
T1_ANCHORS = {"i10": "tests/t1/i10/lf128.plan.json", "i40k": "tests/t1/i40k/p6.plan.json",
              "i100": "tests/t1/i100/s24a.plan.json"}
SCHEMA_PANEL = "vernier-bench-panel/1"
SCHEMA_PRICES = "vernier-bench-prices/1"
SCHEMA_SMOKE = "vernier-bench-smoke/1"
SCHEMA_BASELINE = "vernier-bench-baseline/1"
NOISE_TOL = 0.05          # slower / faster only if the 95 % interval of B/A excludes 1 -+ 5 %
NOISE_FLOOR = 0.08        # per-shape log(B/A) noise added to every bootstrap draw on a shared host
NOISE_FLOOR_DEVICE = {"cpu:ref": 0.05}   # pinned reference CPU: A/A per-shape B/A 5-95 % = 0.919-1.084


def noise_floor_for(device, rounds=3):
    """Per-shape noise floor of the A/B bootstrap for a timing device, shrinking as 1/sqrt(rounds)."""
    return NOISE_FLOOR_DEVICE.get(device, NOISE_FLOOR) * math.sqrt(3.0 / max(1, int(rounds)))
# WORK MODE (user 2026-12-19, INT-WM-1): loaded machines, fixed cores, interleaved A/B against the anchor build.
WORKMODE_ENV = {"GLIBC_TUNABLES": "glibc.malloc.hugetlb=1", "OPENBLAS_NUM_THREADS": "1"}


# ---- FFTW wisdom (process-wide machine default) -----------------------------------------------------------------------
def _wisdom_fp(s):
    return "-".join(re.findall(r"[A-Za-z0-9.]+", s))


def _cpu_model():
    try:
        for ln in open("/proc/cpuinfo"):
            if ln.startswith("model name"):
                return ln.split(":", 1)[1].strip()
    except OSError:
        pass
    return ""


def fftw_wisdom_file(lib):
    """The FFTW wisdom file a bench worker of `lib` loads: VERNIER_FFTW_WISDOM if set ("none"/"0": None), else the
    per-machine default file of the FFTW that `lib` links (same name as src/core/fftw_wisdom.c resolves:
    ${VERNIER_FFTW_WISDOM_DIR:-${XDG_CACHE_HOME:-~/.cache}/vernier/fftw}/<cpu model>__<fftwf_version>.wisdom) if it
    exists, else None. VERNIER_BENCH_WISDOM=0 turns it off (old tables: MEASURE plans, no wisdom)."""
    if os.environ.get("VERNIER_BENCH_WISDOM", "1") == "0":
        return None
    w = os.environ.get("VERNIER_FFTW_WISDOM")
    if w:
        return None if w in ("none", "0") or not Path(w).is_file() else str(Path(w).resolve())
    try:
        import ctypes
        h = ctypes.CDLL(str(lib))
        ver = ctypes.cast(ctypes.addressof(ctypes.c_char.in_dll(h, "fftwf_version")), ctypes.c_char_p).value.decode()
    except Exception:  # noqa: BLE001  (no FFTW symbol, library missing: no wisdom)
        return None
    d = os.environ.get("VERNIER_FFTW_WISDOM_DIR") or os.path.join(
        os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache"), "vernier", "fftw")
    f = Path(d) / f"{_wisdom_fp(_cpu_model() or 'unknown-cpu')}__{_wisdom_fp(ver)}.wisdom"
    return str(f) if f.is_file() else None


def wisdom_info(path):
    """Table-header record of the wisdom a side ran with: {"path": None} or {"path", "sha256"}."""
    if not path:
        return {"path": None}
    import hashlib
    return {"path": str(path), "sha256": hashlib.sha256(Path(path).read_bytes()).hexdigest()}
WORKMODE_TOL = 0.05       # stop when the 95 % CI of B/A is within +-5 % of its value
WORKMODE_MIN_PAIRS = 4
WORKMODE_MAX_PAIRS = 20
ANCHOR_REV = "96face8"    # frozen absolute scale: reference quiet-machine anchor table
_T975 = {1: 12.706, 2: 4.303, 3: 3.182, 4: 2.776, 5: 2.571, 6: 2.447, 7: 2.365, 8: 2.306, 9: 2.262, 10: 2.228,
         12: 2.179, 15: 2.131, 19: 2.093, 25: 2.064, 30: 2.042}


def _t975(df):
    if df <= 0:
        return float("inf")
    ks = sorted(_T975)
    for k in ks:
        if df <= k:
            return _T975[k]
    return 1.96


def ratio_ci(log_ratios):
    """Geometric mean of B/A and its 95 % t-interval from per-pair log ratios -> (gm, lo, hi)."""
    x = np.asarray(log_ratios, dtype=float)
    n = len(x)
    if n == 0:
        return 1.0, 0.0, float("inf")
    m = float(np.mean(x))
    if n < 2:
        return math.exp(m), 0.0, float("inf")
    h = _t975(n - 1) * float(np.std(x, ddof=1)) / math.sqrt(n)
    return math.exp(m), math.exp(m - h), math.exp(m + h)


def ci_converged(gm, lo, hi, tol=WORKMODE_TOL):
    return lo >= gm * (1.0 - tol) and hi <= gm * (1.0 + tol)


def _median(v):
    v = sorted(v)
    n = len(v)
    return v[n // 2] if n % 2 else 0.5 * (v[n // 2 - 1] + v[n // 2])


def ab_pairs_until_ci(wa, wb, key, reps=2, tol=WORKMODE_TOL, min_pairs=WORKMODE_MIN_PAIRS,
                      max_pairs=WORKMODE_MAX_PAIRS, dsess=None, sid=None, seed=11):
    """Interleaved A/B of one kernel shape on the same core: pairs A B, B A, A B, ... (A B B A ...) until the 95 % CI
    of B/A is within +-tol (at least min_pairs, at most max_pairs). Returns (results_A, results_B, info)."""
    ra, rb, lr = [], [], []
    for i in range(int(max_pairs)):
        order = ((wa, ra), (wb, rb)) if i % 2 == 0 else ((wb, rb), (wa, ra))
        for w, acc in order:
            acc.append(w.measure(key, reps=reps, seed=seed))
            if dsess is not None:
                dsess.worker_reading(sid, acc[-1:])
        a, b = ra[-1], rb[-1]
        if not (a.get("ok") and b.get("ok")):
            break
        na, nb = _median(a["ns_per_unit"]), _median(b["ns_per_unit"])
        if na > 0 and nb > 0:
            lr.append(math.log(nb / na))
        if len(lr) >= min_pairs and ci_converged(*ratio_ci(lr), tol=tol):
            break
    gm, lo, hi = ratio_ci(lr)
    return ra, rb, {"ratio": gm, "ci95": [lo, hi], "pairs": len(lr), "converged": bool(lr) and len(lr) >= min_pairs
                    and ci_converged(gm, lo, hi, tol), "log_ratios": lr}


E2E_TOL = 0.15            # merge level: flag measured vs predicted time more than 15 % apart
PROXY_NS = {"children": 52.36 / 6.0, "COH_DIRECT": 50.0}   # unmeasured groups: paper-M2 b / nominal 6 b/ns


def _now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def _git_rev(path=ROOT):
    try:
        r = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], capture_output=True, text=True, check=True)
        d = subprocess.run(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"],
                           capture_output=True, text=True, check=True)
        return r.stdout.strip() + ("+dirty" if d.stdout.strip() else "")
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


# ---- panel -----------------------------------------------------------------------------------------------------------
def load_panel(path=None):
    with open(path or PANEL_DIR / "frontier.json") as f:
        return json.load(f)


def build_panel(plans_dir=None, out=None, anchors=True):
    """frontier.json: every frozen panel design (plans_dir/<id>.plan.json + report) and the Tier-1 anchors, each with
    its kernel call list; plus the union shape set."""
    plans_dir = Path(plans_dir or PANEL_DIR / "plans")
    points = []
    for pf in sorted(plans_dir.glob("*.plan.json")):
        pid = pf.name[:-len(".plan.json")]
        plan = json.loads(pf.read_text())
        rep_f = plans_dir / f"{pid}.report.json"
        rep = json.loads(rep_f.read_text()) if rep_f.is_file() else {}
        groups, summ = _bc.kernel_calls(plan, ref=str(pf.relative_to(ROOT)), band_hz=_bc.tile_band_hz(plan))
        legacy = _legacy_fa(plan)
        points.append({"id": pid, "kind": "panel", "budget_b": rep.get("budget"), "shape": rep.get("shape"),
                       "b_twin": _twin_b(plan),
                       "D_cert": None if legacy else rep.get("D_cert"), "b_incl": rep.get("cost_incl_b"),
                       "b_excl": rep.get("cost_excl_b"), **(legacy and {"D_legacy": rep.get("D_cert"), "legacy_note": legacy} or {}),
                       "plan": str(pf.relative_to(ROOT)), "plan_sha256": _plan_sha(plan), "tiling": summ,
                       "calls": groups})
    points.sort(key=lambda p: (p["budget_b"] or 0.0, p["id"]))
    if anchors:
        for lead, rel in T1_ANCHORS.items():
            plan = json.loads((ROOT / rel).read_text())
            groups, summ = _bc.kernel_calls(plan, ref=rel, band_hz=_bc.tile_band_hz(plan))
            exp = json.loads((ROOT / rel).parent.joinpath("expected.json").read_text())
            points.append({"id": f"t1_{lead}", "kind": "anchor", "budget_b": None, "shape": plan["meta"].get("name"),
                           "D_cert": None, "expected_cost": exp.get("cost"), "plan": rel,
                           "plan_sha256": _plan_sha(plan), "tiling": summ, "calls": groups})
            if plan["prep"]["resampler"]["kind"] == "sinc_ref":
                # the like-for-like plan uses the fp64 reference resampler; the production pass is wls
                q = copy.deepcopy(plan)
                q["prep"]["resampler"]["kind"] = "wls"
                g2, s2 = _bc.kernel_calls(q, band_hz=_bc.tile_band_hz(q))
                points.append({"id": f"t1_{lead}_wls", "kind": "anchor-variant", "budget_b": None,
                               "shape": plan["meta"].get("name", "") + " [resampler wls]", "D_cert": None,
                               "plan": rel, "override": {"prep.resampler.kind": "wls"}, "plan_sha256": _plan_sha(q),
                               "tiling": s2, "calls": g2})
    shapes = _bc.shape_set([p["calls"] for p in points])
    doc = {"schema": SCHEMA_PANEL, "created": _now(), "git_rev": _git_rev(),
           "note": "panel budgets in b incl (paper-M2, objective b_incl: the certified frontier convention); "
                   "designs frozen by tools/bench/make_panel.py; anchors = Tier-1 like-for-like plans",
           "points": points, "shapes": shapes}
    out = Path(out or PANEL_DIR / "frontier.json")
    out.write_text(json.dumps(doc, indent=1, default=float) + "\n")
    return doc


def _legacy_fa(plan):
    """None if the plan meets the false-alarm target as stored (final_size_bound <= (1 - CAP_SIZE_SHARE) alpha), else a
    note: such panel plans and their certificate files predate the current size rule and are not certified."""
    from . import planner_shapes as _shapes
    alpha = float(plan["stages"][-1]["select"].get("alpha", 0.01))
    fsb = float(_shapes.final_size_bound(plan)[0])
    if fsb <= (1.0 - _shapes.CAP_SIZE_SHARE) * alpha * (1.0 + 1e-9):
        return None
    return (f"legacy, not certified: final_size_bound {fsb:.3g} > {(1.0 - _shapes.CAP_SIZE_SHARE) * alpha:.4g} "
            "(certificate predates the current size rule)")


def _twin_b(plan):
    """b incl of the plan's executable structure: the planner twin's units (estimate_plan_units) at paper-M2. The
    certificate's E0_b_incl comes from the rounds' evaluators and can differ by large factors (STATUS_panel.md)."""
    from . import planner_shapes as _shapes
    est = _shapes.estimate_plan_units(plan)
    return _prices.cost({"units": est["units"], "fft_calls": est["fft_calls"]}, _prices.load_builtin("paper-M2"))["incl"]


def _plan_sha(plan):
    from . import plan as _plan
    return _plan.sha256(plan)


# ---- timing devices ---------------------------------------------------------------------------------------------------
GPU_LOCK = "/tmp/vernier_gpu.lock"   # lock held by GPU timing runs
GPU_CLOCK_DROP = 0.10           # a GPU run is invalid if the SM clock drops > 10 % below the session's first reading
REF_DEVICE = "cpu:ref"
# timing device -> how to run on it. impl: the implementation device of the kernels timed (shape ids: cpu / cuda)
TIMING_DEVICES = {
    REF_DEVICE: {"impl": "cpu", "lock": "/tmp/vernier_cpu_ref.lock", "cpus": "0",
                 "freq_file": "/sys/devices/system/cpu/cpu0/cpufreq/scaling_cur_freq", "min_khz": 3.9e6,
                 "min_ref_score": 2.5,   # host contention check in addition to the clock gate
                 "note": "pinned reference CPU core"},
    "cpu": {"impl": "cpu", "note": "generic host CPU (fingerprinted baseline)"},
    "cuda:gpu": {"impl": "cuda", "lock": GPU_LOCK, "note": "local CUDA GPU"},
}


def default_device():
    """Return the default timing device ('cpu')."""
    return "cpu"


def impl_device(device):
    d = TIMING_DEVICES.get(device)
    return d["impl"] if d else device.split(":")[0]


class DeviceSession:
    """Context for timing on a device: takes the device lock in THIS process (fcntl, blocking; held for the whole
    session, so the two A/B workers never wait on each other), logs CPU frequency (reference CPU) or GPU clocks
    before every key and at the end, and decides validity (reference CPU: every reading >= 3.9 GHz; GPU: SM clock
    drop <= 10 %)."""

    def __init__(self, device, log=print, lock=True):
        self.device, self.spec, self.log = device, TIMING_DEVICES.get(device, {"impl": impl_device(device)}), log
        self.readings, self._fh = [], None
        self.use_lock = bool(lock)   # WORK MODE: cores are assigned, no device lock (lock=False)

    def __enter__(self):
        lock = self.spec.get("lock") if self.use_lock else None
        if lock:
            import fcntl
            self._fh = open(lock, "a+")
            self.log(f"device {self.device}: waiting for {lock}")
            fcntl.flock(self._fh, fcntl.LOCK_EX)
        self.mark("start")
        return self

    def __exit__(self, *exc):
        self.mark("end")
        if self._fh:
            import fcntl
            fcntl.flock(self._fh, fcntl.LOCK_UN)
            self._fh.close()
        return False

    @property
    def cpus(self):
        return self.spec.get("cpus")

    def mark(self, what=""):
        r = {"t": _now(), "at": what}
        if self.spec.get("freq_file"):
            try:
                r["khz"] = float(Path(self.spec["freq_file"]).read_text().strip())
            except (OSError, ValueError):
                r["khz"] = None
        if self.spec.get("impl") == "cuda":
            r.update(gpu_clocks() or {})
        self.readings.append(r)

    def loaded_reading(self, what):
        """A frequency reading taken by this process right after its own timed work (counts like a worker's)."""
        if self.spec.get("freq_file"):
            try:
                khz = float(Path(self.spec["freq_file"]).read_text().strip())
            except (OSError, ValueError):
                return
            self.readings.append({"t": _now(), "at": what, "khz": khz, "src": "worker"})

    def worker_reading(self, sid, results):
        """Frequencies/clocks the workers read right after a measurement, under load."""
        for r in results:
            if r.get("cpu_khz"):
                self.readings.append({"t": _now(), "at": sid, "khz": r["cpu_khz"], "src": "worker"})
            if r.get("gpu_clocks"):
                self.readings.append({"t": _now(), "at": sid, "src": "worker", **r["gpu_clocks"]})

    def validity(self, ref_score=None):
        """ref_score: the reference micro-benchmark score measured ON the device's CPUs (price tables). PANEL-5: on the
        reference CPU a table below min_ref_score was taken under host contention (desktop processes on CPUs 10/11
        pass the clock gate) and is invalid. A/B smoke/merge runs do not pass it: their session benchmark runs in the
        parent off the reference core, and interleaved A/B ratios are robust to contention."""
        if self.spec.get("freq_file"):
            # under-load readings (workers) decide; the parent's readings between keys and at the end see an idle
            # core that the governor clocks down, they are logged only
            khz = [r.get("khz") for r in self.readings if r.get("khz") and r.get("src") == "worker"] or \
                  [r.get("khz") for r in self.readings if r.get("khz")]
            ok = bool(khz) and min(khz) >= self.spec["min_khz"]
            out = {"valid": ok, "min_khz": min(khz) if khz else None, "rule": ">= 3.9 GHz at every reading"}
            mrs = self.spec.get("min_ref_score")
            if mrs is not None and ref_score is not None:
                out["ref_score"] = float(ref_score)
                out["valid"] = ok and float(ref_score) >= mrs
                out["rule"] += f"; reference score >= {mrs} on the device's CPUs"
            return out
        if self.spec.get("impl") == "cuda":
            ok, drop = clock_check(self.readings)
            return {"valid": ok, "clock_drop": drop, "rule": "SM clock drop <= 10 %"}
        return {"valid": True, "rule": "none (no reference device)"}


def _nvidia_smi(fields):
    try:
        r = subprocess.run(["nvidia-smi", f"--query-gpu={fields}", "--format=csv,noheader,nounits"],
                           capture_output=True, text=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if r.returncode != 0 or not r.stdout.strip():
        return None
    return [x.strip() for x in r.stdout.strip().splitlines()[0].split(",")]


def gpu_clocks():
    """SM / memory clock [MHz], temperature [C], power [W] of GPU 0 (nvidia-smi), or None."""
    v = _nvidia_smi("clocks.sm,clocks.mem,temperature.gpu,power.draw")
    if v is None:
        return None
    out = {"t": _now()}
    for k, x in zip(("sm_mhz", "mem_mhz", "temp_c", "power_w"), v):
        try:
            out[k] = float(x)
        except ValueError:
            out[k] = None
    return out


def device_fingerprint(device="cpu"):
    """Machine fingerprint of the device a price table is keyed by: the CPU fingerprint (prices.machine_fingerprint)
    for cpu; for cuda the GPU name, driver, memory, compute capability and max clocks (nvidia-smi) hashed into an id,
    together with the host CPU's id."""
    cpu = _prices.machine_fingerprint()
    if impl_device(device) == "cpu":
        return dict(cpu, device=device)
    v = _nvidia_smi("name,driver_version,memory.total,compute_cap,clocks.max.sm,clocks.max.mem")
    if v is None:
        raise RuntimeError("device cuda: nvidia-smi not available")
    import hashlib
    keys = ("gpu_name", "driver", "memory_mib", "compute_cap", "max_sm_mhz", "max_mem_mhz")
    g = dict(zip(keys, v))
    fid = hashlib.sha256(json.dumps([g[k] for k in keys[:4]] + [cpu["fingerprint_id"]]).encode()).hexdigest()[:12]
    return {**g, "device": "cuda", "fingerprint_id": fid, "cpu_fingerprint_id": cpu["fingerprint_id"],
            "cpu_model": f"{g['gpu_name']} (host {cpu['cpu_model']})", "cores": cpu["cores"],
            "host_key": f"fp={fid} | gpu={g['gpu_name']} | driver={g['driver']} | host={cpu['fingerprint_id']}"}


def clock_check(log_rows):
    """GPU clock log -> (valid, worst drop): invalid if any under-load SM clock drops > GPU_CLOCK_DROP below the
    first under-load reading (falls back to all readings if no worker readings exist)."""
    wk = [r["sm_mhz"] for r in log_rows if r and r.get("sm_mhz") and r.get("src") == "worker"]
    sm = wk if len(wk) >= 2 else [r["sm_mhz"] for r in log_rows if r and r.get("sm_mhz")]
    if len(sm) < 2:
        return True, 0.0
    drop = max(0.0, 1.0 - min(sm) / sm[0])
    return drop <= GPU_CLOCK_DROP, drop


# ---- workers ---------------------------------------------------------------------------------------------------------
class Worker:
    """A persistent probe worker (bench_worker) for one library build at one thread count."""

    def __init__(self, lib, threads=1, include=None, python_dir=None, cpus=None, tag="A", device="cpu",
                 workmode_env=True, wisdom="auto"):
        env = dict(os.environ)
        if workmode_env:   # same environment on both sides of every A/B (WORK MODE: huge pages, 1 BLAS thread)
            env.update(WORKMODE_ENV)
        env["VERNIER_DEVICE"] = impl_device(device)
        env["VERNIER_LIB"] = str(lib)
        if include:
            env["VERNIER_INCLUDE"] = str(include)
        env["OMP_NUM_THREADS"] = str(int(threads))
        env["OMP_PROC_BIND"] = env.get("OMP_PROC_BIND", "false")
        env.setdefault("GLIBC_TUNABLES", "glibc.malloc.hugetlb=1")   # hugepage default (EXACT)
        env.setdefault("OPENBLAS_NUM_THREADS", "1")   # run environment (WORK MODE, user 2026-12-19)
        env["PYTHONPATH"] = str(python_dir or ROOT / "python")
        # kernel prices are the steady state of long runs: FFTW_MEASURE plans from the first call (the adaptive
        # default plans ESTIMATE until a size's break-even count, which a probe's few reps never reach)
        env.setdefault("VERNIER_FFTW_MODE", "eager")
        # Load the machine's FFTW wisdom file explicitly (eager mode then gives covered
        # sizes their PATIENT wisdom plan and uncovered ones MEASURE from the first call = production's steady
        # state); "auto" = fftw_wisdom_file(lib), None / "none" = no wisdom. Always set explicitly (both A/B sides).
        if wisdom == "auto":
            wisdom = fftw_wisdom_file(lib)
        self.wisdom = wisdom if wisdom and wisdom != "none" else None
        env["VERNIER_FFTW_WISDOM"] = self.wisdom or "none"
        cmd = [sys.executable, "-m", "vernier.bench_worker"]
        if cpus:
            cmd = ["taskset", "-c", cpus] + cmd
        self.device = device   # the device lock is held by the parent (DeviceSession), not by the worker
        self.tag, self.threads = tag, int(threads)
        self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  text=True, env=env, bufsize=1)
        self.info = self.call({"cmd": "info"})

    def call(self, msg, timeout=None):
        self.p.stdin.write(json.dumps(msg, default=float) + "\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise RuntimeError(f"bench worker {self.tag} died")
        return json.loads(line)

    def measure(self, key, reps=3, seed=11):
        return self.call({"cmd": "measure", "key": key, "reps": reps, "seed": seed})

    def close(self):
        try:
            self.p.stdin.write(json.dumps({"cmd": "quit"}) + "\n")
            self.p.stdin.flush()
            self.p.wait(timeout=10)
        except Exception:  # noqa: BLE001
            self.p.kill()


def session_record(quick=False, state_path=None):
    """Fingerprint + reference micro-benchmark at the start of a bench session (prices.session_start_check)."""
    return _prices.session_start_check(state_path=state_path, quick=quick)


def _entry(key, results):
    """Merge several measure() results of one key into a price entry (all samples kept)."""
    ok = [r for r in results if r.get("ok")]
    e = {k: key[k] for k in ("kernel", "variant", "impl", "shape")}
    e["device"] = key.get("device", _bc.DEFAULT_DEVICE)
    if not ok:
        e["error"] = results[-1].get("error") if results else "not measured"
        return e
    samples = [x for r in ok for x in r["ns_per_unit"]]
    v = sorted(samples)
    med = v[len(v) // 2] if len(v) % 2 else 0.5 * (v[len(v) // 2 - 1] + v[len(v) // 2])
    e.update({"unit": ok[0]["unit"], "ns": med, "samples": samples,
              "spread": (v[-1] - v[0]) / med if med > 0 else 0.0, "units_probe": ok[-1].get("units"),
              "probe": ok[-1].get("probe"), "probe_s": sum(r.get("probe_s", 0.0) for r in ok)})
    if ok[-1].get("capped"):
        e["capped"] = ok[-1]["capped"]
    return e


def measure_kernels(shapes, lib=None, threads=(1,), reps=5, rounds=1, quick_ref=False, cpus=None, log=print,
                    only=None, session=None, device=None):
    """Measure every shape of the set with one worker per thread count -> vernier-bench-prices/1 (one device)."""
    lib = Path(lib or os.environ.get("VERNIER_LIB") or ROOT / "build" / "libvernier.so")
    device = device or default_device()
    idev = impl_device(device)
    dsess = DeviceSession(device, log=log)
    with dsess:
        return _measure_kernels(shapes, lib, threads, reps, rounds, quick_ref, cpus or dsess.cpus, log, only, session,
                                device, idev, dsess)


def _measure_kernels(shapes, lib, threads, reps, rounds, quick_ref, cpus, log, only, session, device, idev, dsess):
    own_session = session is None   # PANEL-5 gates only a score measured here, pinned to the device's CPUs
    if session is None:   # the reference micro-benchmark on the device's CPUs too
        old_aff = os.sched_getaffinity(0)
        if cpus:
            os.sched_setaffinity(0, {int(c) for c in str(cpus).split(",")})
        try:
            session = session_record(quick=quick_ref)
        finally:
            os.sched_setaffinity(0, old_aff)
    sess = session
    doc = {"schema": SCHEMA_PRICES, "created": _now(), "git_rev": _git_rev(), "lib": str(lib), "device": device,
           "machine": device_fingerprint(device),
           "reference": {"score": sess["reference_score"], "benchmark": sess["benchmark"]},
           "threads": {}}
    if idev != "cpu":
        shapes = {_bc.shape_id(k["kernel"], k["variant"], k["shape"], k.get("impl", _bc.DEFAULT_IMPL), idev):
                  dict(k, device=idev) for k in shapes.values()}
    for thr in threads:
        w = Worker(lib, threads=thr, cpus=cpus, tag=f"t{thr}", device=device)
        doc["build"] = w.info.get("build")
        doc["fftw_wisdom"] = wisdom_info(w.wisdom)
        ent = {}
        try:
            for sid, key in shapes.items():
                if only and key["kernel"] not in only:
                    continue
                if key["kernel"] not in _probeable():
                    continue
                dsess.mark(sid)
                res = [w.measure(key, reps=reps, seed=11 + r) for r in range(rounds)]
                dsess.worker_reading(sid, res)
                ent[sid] = _entry(key, res)
                e = ent[sid]
                log(f"  [{thr}t] {key['kernel']:13s} {key['variant']:11s} "
                    + (f"{e['ns']:12.4g} ns/{e['unit']:12s} spread {e['spread']:.2f}" if "ns" in e
                       else f"ERROR {e['error'][:120]}"))
        finally:
            w.close()
        doc["threads"][str(thr)] = ent
    dsess.mark("end of measurement")
    doc["device_log"] = dsess.readings
    v = dsess.validity(ref_score=sess["reference_score"] if (own_session and cpus) else None)
    doc.update(v)
    if not doc["valid"]:
        log(f"INVALID run on {device}: {v}")
    return doc


def _probeable():
    from .bench_probes import PROBES
    return set(PROBES)


def anchor_entries(anchor_doc, threads=1):
    """{shape id: entry} of the frozen anchor table (vernier-bench-prices/1 or a merge baseline's kernel_prices)."""
    if "threads" in anchor_doc:
        return anchor_doc["threads"].get(str(threads), {})
    if "kernel_prices" in anchor_doc:
        return anchor_doc["kernel_prices"]
    raise ValueError("anchor prices: neither 'threads' nor 'kernel_prices'")


def measure_kernels_anchor(shapes, lib, anchor_lib, anchor_doc, threads=1, reps=2, cpus=None, log=print, only=None,
                           device="cpu", tol=WORKMODE_TOL, min_pairs=WORKMODE_MIN_PAIRS, max_pairs=WORKMODE_MAX_PAIRS,
                           include_a=None, python_a=None, worker_cls=None):
    """WORK MODE price table (INT-WM-1 a/b): every kernel shape measured interleaved on ONE fixed core for the anchor
    build (A) and the candidate (B), A B B A ... until the 95 % CI of B/A is within +-tol; candidate price = anchor
    price (frozen absolute table, quiet machine) x B/A. Validity = every shape's CI within +-tol (flagged per
    shape); the clock readings and the reference score are diagnostics only."""
    W = worker_cls or Worker
    lib = Path(lib or os.environ.get("VERNIER_LIB") or ROOT / "build" / "libvernier.so")
    anc = anchor_entries(anchor_doc, threads)
    dsess = DeviceSession(device, log=log, lock=False)
    doc = {"schema": SCHEMA_PRICES, "created": _now(), "git_rev": _git_rev(), "lib": str(lib), "device": device,
           "mode": "workmode-anchor", "anchor": {"lib": str(anchor_lib), "rev": anchor_doc.get("git_rev"),
                                                "created": anchor_doc.get("created"), "tol": tol,
                                                "min_pairs": min_pairs, "max_pairs": max_pairs},
           "machine": anchor_doc.get("machine"), "measured_on": None, "reference": anchor_doc.get("reference"),
           "threads": {}}
    with dsess:
        try:
            doc["measured_on"] = device_fingerprint(device)
        except Exception:  # noqa: BLE001
            doc["measured_on"] = None
        akw = {} if worker_cls else {"wisdom": None}   # fake test workers (worker_cls) take no wisdom argument
        wa = W(anchor_lib, threads, include=include_a, python_dir=python_a, cpus=cpus or dsess.cpus, tag="A",
               device=device, **akw)
        wb = W(lib, threads, cpus=cpus or dsess.cpus, tag="B", device=device)
        # anchor x ratio: the anchor times were taken without wisdom, so A runs without it and the ratio carries
        # the wisdom gain (as for the hugepage tunable); B loads the machine's file
        doc["fftw_wisdom"] = {"A": wisdom_info(getattr(wa, "wisdom", None)), "B": wisdom_info(getattr(wb, "wisdom", None))}
        ent, flagged = {}, []
        try:
            for sid, key in shapes.items():
                if only and key["kernel"] not in only:
                    continue
                if key["kernel"] not in _probeable():
                    continue
                ra, rb, info = ab_pairs_until_ci(wa, wb, key, reps=reps, tol=tol, min_pairs=min_pairs,
                                                 max_pairs=max_pairs, dsess=dsess, sid=sid)
                eb = _entry(key, rb)
                if "ns" not in eb:
                    ent[sid] = eb
                    flagged.append(sid)
                    continue
                a0 = anc.get(sid)
                e = dict(eb)
                e["ns_b_raw"] = eb["ns"]
                e["ratio"], e["ci95"], e["pairs"], e["converged"] = (info["ratio"], info["ci95"], info["pairs"],
                                                                     info["converged"])
                if a0 and "ns" in a0:
                    e["anchor_ns"] = float(a0["ns"])
                    e["ns"] = float(a0["ns"]) * info["ratio"]
                    e["samples"] = [float(a0["ns"]) * math.exp(x) for x in info["log_ratios"]]
                else:   # shape not in the anchor table: B's own (loaded-machine) price, flagged
                    e["anchor_missing"] = True
                if not info["converged"] or e.get("anchor_missing"):
                    flagged.append(sid)
                ent[sid] = e
                log(f"  {key['kernel']:13s} {key['variant']:11s} B/A {info['ratio']:.3f} "
                    f"[{info['ci95'][0]:.3f}, {info['ci95'][1]:.3f}] n={info['pairs']}"
                    + ("" if info["converged"] else " NOT CONVERGED") + (" no anchor" if e.get("anchor_missing") else ""))
        finally:
            wa.close()
            wb.close()
    doc["threads"][str(threads)] = ent
    doc["device_log"] = dsess.readings
    diag = dsess.validity()
    doc["diagnostics"] = {"clock": diag, "note": "clock / reference score are diagnostics in work mode (INT-WM-1 b)"}
    doc["valid"] = not flagged
    doc["flagged"] = flagged
    doc["rule"] = f"every per-shape B/A 95 % CI within +-{tol:.0%} and an anchor price for the shape (work mode)"
    if flagged:
        log(f"{len(flagged)} shapes flagged (CI not within +-{tol:.0%} after {max_pairs} pairs, or no anchor price)")
    return doc


# ---- pricing ---------------------------------------------------------------------------------------------------------
def _num_fields(shape):
    return {k: float(v) for k, v in shape.items() if isinstance(v, (int, float)) and not isinstance(v, bool) and v > 0}


def lookup(prices_t, group):
    """ns per primary unit of a group from one thread-count block of a prices doc: exact id, else the nearest shape
    of the same (kernel, variant) [log distance over numeric shape fields], else of the same kernel, else a proxy.
    Returns (ns, unit, how)."""
    ns, unit, how, _ = lookup_entry(prices_t, group)
    return ns, unit, how


def lookup_entry(prices_t, group):
    """lookup() plus the id of the entry used (for bootstrap draws of fallback-priced groups)."""
    e = prices_t.get(group["id"])
    if e and "ns" in e:
        return e["ns"], e["unit"], "exact", group["id"]
    best = None
    gs = _num_fields(group["shape"])
    for how, match in (("nearest-shape", lambda x: x["kernel"] == group["kernel"] and x["variant"] == group["variant"]),
                       ("nearest-variant", lambda x: x["kernel"] == group["kernel"])):
        for x in prices_t.values():
            if "ns" not in x or not match(x):
                continue
            xs = _num_fields(x["shape"])
            d = sum(abs(math.log(gs[k] / xs[k])) for k in gs if k in xs) + 3.0 * len(set(gs) ^ set(xs))
            if best is None or d < best[0]:
                best = (d, x)
        if best is not None:
            sid = next((i for i, x in prices_t.items() if x is best[1]), None)
            return best[1]["ns"], best[1]["unit"], how, sid
    if group["kernel"] in PROXY_NS:
        return PROXY_NS[group["kernel"]], _bc.PRIMARY[group["kernel"]], "proxy", None
    return None, None, "missing", None


def price_point(point, prices_t, samples=None):
    """Predicted core-seconds of one panel point and its time per group / family. `samples` optionally replaces
    entry medians ({id: ns}) for bootstrap draws."""
    tot = 0.0
    fam = {f: 0.0 for f in _bc.FAMILIES}
    rows, missing = [], []
    for g in point["calls"]:
        ns, unit, how, sid = lookup_entry(prices_t, g)
        if samples is not None and sid in samples:   # bootstrap draw of the entry actually used (exact or fallback)
            ns = samples[sid]
        if ns is None:
            missing.append(g["id"])
            continue
        n = float(g["units"].get(unit, 0.0))
        s = n * ns * 1e-9
        tot += s
        fam[_bc.family(g["kernel"])] = fam.get(_bc.family(g["kernel"]), 0.0) + s
        rows.append({"id": g["id"], "kernel": g["kernel"], "variant": g["variant"], "stage": g.get("stage"),
                     "units": n, "unit": unit, "ns": ns, "s": s, "how": how})
    return {"core_s": tot, "families": fam, "groups": rows, "missing": missing}


def timeshare(panel, prices, threads="1"):
    pt = prices["threads"][str(threads)]
    out = []
    for p in panel["points"]:
        r = price_point(p, pt)
        tot = r["core_s"] or 1.0
        out.append({"id": p["id"], "kind": p["kind"], "budget_b": p.get("budget_b"), "shape": p.get("shape"),
                    "D_cert": p.get("D_cert"), "core_s": r["core_s"],
                    "share": {f: r["families"].get(f, 0.0) / tot for f in _bc.FAMILIES},
                    "b_time": (_prices.check_b_time_consistency(p["b_incl"], r["core_s"])
                               if p.get("b_incl") and r["core_s"] > 0 else None),
                    "b_twin": p.get("b_twin"),
                    "b_time_twin": (_prices.check_b_time_consistency(p["b_twin"], r["core_s"])
                                    if p.get("b_twin") and r["core_s"] > 0 else None),
                    "approx": sorted({g["how"] for g in r["groups"] if g["how"] != "exact"}),
                    "missing": r["missing"]})
    return out


def timeshare_md(rows, prices, threads="1"):
    fams = [f for f in _bc.FAMILIES if any(r["share"].get(f, 0) > 0.0005 for r in rows)]
    head = ("| point | budget b | design | D | core-s (pred.) | " + " | ".join(fams) + " | flags |\n|---|---:|---|---:|---:|"
            + "---:|" * len(fams) + "---|")
    lines = [head]
    for r in rows:
        b = f"{r['budget_b']:.0e}" if r.get("budget_b") else "anchor"
        fl = []
        if r["b_time"] and r["b_time"]["flagged"]:
            fl.append(f"cert-b/time {r['b_time']['ratio']:.3g}x")
        if r.get("b_time_twin") and r["b_time_twin"]["flagged"]:
            fl.append(f"twin-b/time {r['b_time_twin']['ratio']:.3g}x")
        fl += [x for x in r["approx"]]
        if r["missing"]:
            fl.append(f"{len(r['missing'])} unpriced")
        d = f"{r['D_cert']:.1f}" if r.get("D_cert") else ""
        lines.append(f"| {r['id']} | {b} | {r['shape']} | {d} | {r['core_s']:.3g} | "
                     + " | ".join(f"{100 * r['share'].get(f, 0.0):.0f}%" if r['share'].get(f, 0.0) >= 0.005
                                  else ("<1%" if r['share'].get(f, 0.0) > 0 else "-") for f in fams)
                     + " | " + ", ".join(fl) + " |")
    m = prices["machine"]
    what = "core-seconds" if str(threads) == "1" else f"wall-seconds at {threads} threads"
    hdr = (f"Time-share map ({threads} thread{'s' if str(threads) != '1' else ''}), predicted {what} (column core-s) per "
           f"kernel family = sum of units x measured ns/unit at each panel shape.\nMachine: {m['cpu_model']} "
           f"(fp {m['fingerprint_id']}, {m['cores']} vCPU), reference score {prices['reference']['score']:.3f} vs "
           f"{_prices.REFERENCE_CPU}; library {prices.get('git_rev', '?')}; {prices['created']}.\n")
    return hdr + "\n" + "\n".join(lines) + "\n"


# ---- A/B -------------------------------------------------------------------------------------------------------------
def key_importance(panel, prices_file=None, threads="1"):
    """Largest time share of each kernel key over the panel points (from a committed prices file: any machine is fine
    for ORDERING); {} if no prices file exists."""
    files = [Path(prices_file)] if prices_file else sorted(REPORT_DIR.glob("prices_*.json"))
    if not files or not files[-1].is_file():
        return {}
    pr = json.loads(files[-1].read_text())
    pt = pr["threads"].get(str(threads)) or next(iter(pr["threads"].values()))
    imp = {}
    for p in panel["points"]:
        r = price_point(p, pt)
        tot = r["core_s"] or 1.0
        for g in r["groups"]:
            imp[g["id"]] = max(imp.get(g["id"], 0.0), g["s"] / tot)
    return imp


def ab_measure(shapes, lib_a, lib_b, include_a=None, include_b=None, python_a=None, threads=1, rounds=3, reps=2,
               cpus=None, log=print, device="cpu", budget_s=None, importance=None, dsess=None, ci_tol=None,
               min_pairs=WORKMODE_MIN_PAIRS, max_pairs=WORKMODE_MAX_PAIRS):
    """Interleaved A/B: per shape, rounds x (A then B, or B then A on odd rounds), same machine, device and thread
    count. Call inside a DeviceSession (smoke does): the lock is held by the parent, both workers on the device's
    CPUs, only one of them busy at any time."""
    wfile = fftw_wisdom_file(lib_b)   # build vs build: the SAME wisdom file (or none) on both sides
    wa = Worker(lib_a, threads, include=include_a, python_dir=python_a, cpus=cpus, tag="A", device=device, wisdom=wfile)
    wb = Worker(lib_b, threads, include=include_b, cpus=cpus, tag="B", device=device, wisdom=wfile)
    out = {"A": {}, "B": {}, "skipped": [], "ratio": {}, "fftw_wisdom": wisdom_info(wfile)}
    order = sorted(shapes, key=lambda i: -(importance or {}).get(i, 1.0))
    t_start = time.time()
    try:
        for sid in order:
            key = shapes[sid]
            if key["kernel"] not in _probeable():
                continue
            if budget_s and time.time() - t_start > budget_s:
                out["skipped"].append(sid)
                continue
            ra, rb = [], []
            if ci_tol:   # WORK MODE: sequential stop on the per-shape B/A interval (INT-WM-1 c)
                ra, rb, info = ab_pairs_until_ci(wa, wb, key, reps=reps, tol=ci_tol, min_pairs=min_pairs,
                                                 max_pairs=max_pairs, dsess=dsess, sid=sid)
                out["ratio"][sid] = {k: v for k, v in info.items() if k != "log_ratios"}
            else:
                for r in range(rounds):
                    order = ((wa, ra), (wb, rb)) if r % 2 == 0 else ((wb, rb), (wa, ra))
                    for w, acc in order:   # same inputs every round (cached in the worker); the rounds measure noise
                        acc.append(w.measure(key, reps=reps, seed=11))
                        if dsess is not None:
                            dsess.worker_reading(sid, acc[-1:])
            out["A"][sid], out["B"][sid] = _entry(key, ra), _entry(key, rb)
            ea, eb = out["A"][sid], out["B"][sid]
            if "ns" in ea and "ns" in eb:
                log(f"  {key['kernel']:13s} {key['variant']:11s} A {ea['ns']:11.4g}  B {eb['ns']:11.4g}  "
                    f"B/A {eb['ns'] / ea['ns']:.3f}")
            else:
                log(f"  {key['kernel']:13s} {key['variant']:11s} A {ea.get('error', 'ok')[:60]} | "
                    f"B {eb.get('error', 'ok')[:60]}")
    finally:
        wa.close()
        wb.close()
    return out, {"A": wa.info, "B": wb.info}


def ab_compare(panel, pa, pb, n_boot=300, seed=1, tol=NOISE_TOL, noise_floor=NOISE_FLOOR):
    """Per panel point: predicted core-s A vs B, ratio B/A with a bootstrap 95 % interval over the per-shape samples,
    verdict per point and overall (PASS / NEUTRAL / REGRESSION) with the kernels responsible. Each draw also scales
    every shape's B price by exp(N(0, noise_floor)): a few samples per side underestimate the session's per-shape
    noise (typical shared-host log B/A sd ~ 0.08 per shape)."""
    rng = np.random.default_rng(seed)
    ids = [i for i in pa if "ns" in pa[i] and i in pb and "ns" in pb[i]]
    rows = []
    for p in panel["points"]:
        A, B = price_point(p, pa), price_point(p, pb)
        ratios = []
        for _ in range(n_boot):
            sa, sb = {}, {}
            for i in ids:
                xa, xb = pa[i]["samples"], pb[i]["samples"]
                sa[i] = float(np.median(rng.choice(xa, len(xa))))
                sb[i] = float(np.median(rng.choice(xb, len(xb)))) * math.exp(rng.normal(0.0, noise_floor))
            ta, tb = price_point(p, pa, sa)["core_s"], price_point(p, pb, sb)["core_s"]
            if ta > 0:
                ratios.append(tb / ta)
        lo, hi = (float(np.percentile(ratios, 2.5)), float(np.percentile(ratios, 97.5))) if ratios else (1.0, 1.0)
        ratio = B["core_s"] / A["core_s"] if A["core_s"] > 0 else 1.0
        verdict = "slower" if lo > 1.0 + tol else ("faster" if hi < 1.0 - tol else "same")
        culprits = []
        if verdict == "slower":
            ga = {g["id"]: g for g in A["groups"]}
            deltas = []
            for g in B["groups"]:
                if g["id"] in ga:
                    d = g["s"] - ga[g["id"]]["s"]
                    if d > 0:
                        deltas.append((d, g))
            deltas.sort(key=lambda x: -x[0])
            culprits = [{"kernel": g["kernel"], "variant": g["variant"], "stage": g["stage"], "delta_s": d,
                         "share_of_delta": d / max(1e-300, B["core_s"] - A["core_s"])} for d, g in deltas[:4]]
        rows.append({"id": p["id"], "kind": p["kind"], "budget_b": p.get("budget_b"), "shape": p.get("shape"),
                     "core_s_A": A["core_s"], "core_s_B": B["core_s"], "ratio": ratio, "ci95": [lo, hi],
                     "verdict": verdict, "culprits": culprits,
                     "b_time_B": (_prices.check_b_time_consistency(p["b_incl"], B["core_s"])
                                  if p.get("b_incl") and B["core_s"] > 0 else None)})
    slower = [r for r in rows if r["verdict"] == "slower"]
    faster = [r for r in rows if r["verdict"] == "faster"]
    overall = "REGRESSION" if slower else ("PASS" if faster else "NEUTRAL")
    return {"verdict": overall, "points": rows, "slower": [r["id"] for r in slower],
            "faster": [r["id"] for r in faster], "tol": tol, "n_boot": n_boot, "noise_floor": noise_floor}


def ab_md(cmp):
    lines = ["| point | budget b | design | core-s A | core-s B | B/A | 95 % interval | verdict | b/time (B) |",
             "|---|---:|---|---:|---:|---:|---|---|---|"]
    for r in cmp["points"]:
        b = f"{r['budget_b']:.0e}" if r.get("budget_b") else "anchor"
        bt = r["b_time_B"]
        lines.append(f"| {r['id']} | {b} | {r['shape']} | {r['core_s_A']:.4g} | {r['core_s_B']:.4g} | "
                     f"{r['ratio']:.3f} | [{r['ci95'][0]:.3f}, {r['ci95'][1]:.3f}] | {r['verdict']} | "
                     + (("FLAG " if bt["flagged"] else "ok ") + f"{bt['ratio']:.1f}x" if bt else "") + " |")
        for c in r["culprits"]:
            lines.append(f"|  | | {c['kernel']}/{c['variant']} stage {c['stage']} | | +{c['delta_s']:.3g} s | | "
                         f"{100 * c['share_of_delta']:.0f}% of the slowdown | | |")
    return f"**Verdict: {cmp['verdict']}**" + (f" (slower: {', '.join(cmp['slower'])})" if cmp["slower"] else "") + \
        "\n\n" + "\n".join(lines) + "\n"


# ---- builds ----------------------------------------------------------------------------------------------------------
def build_tree(src, jobs=2, scalar=False, log=print):
    """make the library (and the scalar one if asked) in a source tree; returns the AVX2 library path."""
    tgt = ["build/libvernier.so"] + (["build/libvernier_scalar.so"] if scalar else [])
    r = subprocess.run(["make", f"-j{jobs}", *tgt], cwd=src, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"build failed in {src}:\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    return Path(src) / "build" / "libvernier.so"


def checkout_rev(rev, dest):
    """Export git rev into dest (git archive: no worktree bookkeeping, nothing else touched)."""
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    p1 = subprocess.Popen(["git", "-C", str(ROOT), "archive", rev], stdout=subprocess.PIPE)
    subprocess.run(["tar", "-x", "-C", str(dest)], stdin=p1.stdout, check=True)
    if p1.wait() != 0:
        raise RuntimeError(f"git archive {rev} failed")
    return dest


def run_unit_tests(level="quick", lib=None, log=print):
    """Candidate tests: quick = C unit tests (AVX2) + the kernel-relevant Python tests; full = make test."""
    t0 = time.time()
    env = dict(os.environ, OMP_NUM_THREADS=os.environ.get("OMP_NUM_THREADS", "2"))
    if level == "none":
        return {"level": "none", "ok": None}
    if level == "full":
        r = subprocess.run(["make", "-j2", "test"], cwd=ROOT, capture_output=True, text=True, env=env)
        return {"level": "full", "ok": r.returncode == 0, "s": round(time.time() - t0, 1),
                "tail": (r.stdout + r.stderr)[-1500:]}
    # AVX2 C unit tests only (the scalar build is make test's job; smoke has a 10-minute budget)
    bins = sorted("build/tests/" + p.stem for p in (ROOT / "tests/unit").glob("test_*.c"))
    r1 = subprocess.run(["make", "-j2", *bins], cwd=ROOT, capture_output=True, text=True, env=env)
    if r1.returncode == 0:
        for b in bins:
            r1 = subprocess.run([str(ROOT / b)], cwd=ROOT, capture_output=True, text=True, env=env)
            if r1.returncode != 0:
                break
    env["VERNIER_LIB"] = str(lib or os.environ.get("VERNIER_LIB") or ROOT / "build/libvernier.so")
    tests = ["tests/unit/test_combine.py", "tests/unit/test_exec_run.py"]
    tests = [t for t in tests if (ROOT / t).is_file()]
    r2 = subprocess.run([sys.executable, "-I", "-m", "pytest", "-q", "-x", "-p", "no:cacheprovider", "-k",
                         "not scalar", *tests],
                        cwd=ROOT, capture_output=True, text=True, env=env)
    return {"level": "quick", "ok": r1.returncode == 0 and r2.returncode == 0, "c_ok": r1.returncode == 0,
            "py_ok": r2.returncode == 0, "s": round(time.time() - t0, 1),
            "tail": (r1.stdout[-600:] + r1.stderr[-400:] + r2.stdout[-1200:] + r2.stderr[-400:])}


def t0_one(lib=None):
    """Tier-0 checks of one library (run in its own process: two libvernier builds never share a process)."""
    from . import accept
    plans = {sky: json.loads((ROOT / "tests/t0/plans" / f"t0_fstat_seg_{sky}.plan.json").read_text())
             for sky in ("C", "V")}
    outs = accept.t0_engine_outputs(plans, run_kw={"lib": str(lib)} if lib else None)
    rows = accept.t0_check(outs)
    return {"table": accept.table_md(rows), "all_pass": accept.all_pass(rows),
            "pass": {f"{c}|{sky}": ok for c, sky, ok, _ in rows if ok is not None}}


def t0_gate(lib_a, lib_b, mode="absolute", log=print):
    """Tier-0 correctness (vs the LAL references) on candidate B (and baseline A for mode 'nonregress').
    mode: 'absolute' (all checks PASS on B), 'nonregress' (B passes every check A passes), 'off'."""
    if mode == "off":
        return {"mode": mode, "ok": None}
    res = {}
    for tag, lib in (("A", lib_a), ("B", lib_b)):
        if tag == "A" and mode == "absolute":
            continue
        env = dict(os.environ, VERNIER_LIB=str(lib), PYTHONPATH=str(ROOT / "python"))
        env.setdefault("GLIBC_TUNABLES", "glibc.malloc.hugetlb=1")   # hugepage default
        env.setdefault("OPENBLAS_NUM_THREADS", "1")   # run environment (WORK MODE, user 2026-12-19)
        r = subprocess.run([sys.executable, "-m", "vernier.bench", "t0", "--lib", str(lib)], capture_output=True,
                           text=True, env=env)
        try:
            res[tag] = json.loads(r.stdout.strip().splitlines()[-1])
        except (IndexError, ValueError):
            res[tag] = {"error": f"T0 run failed (exit {r.returncode}): {r.stderr[-800:]}"}
    if "error" in res.get("B", {}):
        ok = None
    elif mode == "absolute":
        ok = res["B"]["all_pass"]
    else:
        pa, pb = res.get("A", {}).get("pass", {}), res["B"]["pass"]
        ok = all(pb.get(k, False) for k, v in pa.items() if v)
    return {"mode": mode, "ok": ok, **res}


# ---- smoke / merge ---------------------------------------------------------------------------------------------------
def smoke(baseline, panel_path=None, threads=1, rounds=3, reps=2, tests="quick", t0="absolute", workdir=None,
          out=None, cpus=None, log=print, baseline_lib=None, candidate_lib=None, shapes_only=None, baseline_tree=None,
          device=None, budget_s=None, ci_tol=None, max_pairs=WORKMODE_MAX_PAIRS):
    """Smoke level: baseline rev vs the working tree on this VM. Returns the smoke report dict (also written)."""
    t_start = time.time()
    panel = load_panel(panel_path)
    sess = session_record(quick=True)
    log(f"machine {sess['fingerprint']['cpu_model']} fp {sess['fingerprint']['fingerprint_id']} "
        f"ref score {sess['reference_score']:.3f}")
    wd = Path(workdir or tempfile.mkdtemp(prefix="vernier_bench_"))
    if baseline_lib is None:
        bdir = Path(baseline_tree) if baseline_tree else checkout_rev(baseline, wd / "baseline")
        log(f"building baseline {baseline} in {bdir}")
        baseline_lib = build_tree(bdir)
        inc_a = bdir / "include"
    else:
        inc_a = Path(baseline_lib).resolve().parents[1] / "include"
    log("building candidate (working tree)")
    cand_lib = Path(candidate_lib) if candidate_lib else build_tree(ROOT, scalar=False)
    t_build = time.time() - t_start
    gate_tests = run_unit_tests(tests, lib=cand_lib, log=log)
    log(f"unit tests ({tests}): {gate_tests.get('ok')}")
    gate_t0 = t0_gate(baseline_lib, cand_lib, mode=t0, log=log)
    log(f"T0 ({t0}): {gate_t0.get('ok')}")
    shapes = panel["shapes"]
    if shapes_only:
        shapes = {k: v for k, v in shapes.items() if v["kernel"] in shapes_only}
    t1 = time.time()
    device = device or default_device()
    idev = impl_device(device)
    if idev != "cpu":
        shapes = {_bc.shape_id(k["kernel"], k["variant"], k["shape"], k.get("impl", _bc.DEFAULT_IMPL), idev):
                  dict(k, device=idev) for k in shapes.values()}
    imp = key_importance(panel) if budget_s else None
    with DeviceSession(device, log=log, lock=not ci_tol) as dsess:
        ab, infos = ab_measure(shapes, baseline_lib, cand_lib, include_a=inc_a, threads=threads, rounds=rounds,
                               reps=reps, cpus=cpus or dsess.cpus, log=log, device=device, budget_s=budget_s,
                               importance=imp, dsess=dsess, ci_tol=ci_tol, max_pairs=max_pairs)
    dev_valid = dsess.validity()
    if ci_tol:   # WORK MODE: the clock is a diagnostic; validity = the per-shape B/A intervals (INT-WM-1 b, c)
        nc = [i for i, r in ab["ratio"].items() if not r["converged"]]
        dev_valid = {"valid": True, "clock_diagnostic": dev_valid, "not_converged": nc,
                     "rule": f"work mode: B/A CI within +-{ci_tol:.0%} per shape (not converged shapes listed)"}
    if ab["skipped"]:
        log(f"A/B time budget {budget_s:.0f} s: {len(ab['skipped'])} low-share shapes not measured "
            f"(max share {max((imp or {}).get(i, 0.0) for i in ab['skipped']):.2%}); priced by nearest shape")
    t_ab = time.time() - t1
    cmp = ab_compare(panel, ab["A"], ab["B"], noise_floor=noise_floor_for(device, rounds))
    gates_ok = all(g.get("ok") in (True, None) for g in (gate_tests, gate_t0))
    verdict = cmp["verdict"] if gates_ok else "FAIL (gates)"
    if not dev_valid["valid"]:
        verdict = f"INVALID ({device}: {dev_valid})"
    rep = {"schema": SCHEMA_SMOKE, "created": _now(), "baseline": baseline, "candidate": _git_rev(),
           "machine": sess["fingerprint"], "reference_score": sess["reference_score"], "threads": threads,
           "rounds": rounds, "reps": reps, "workers": infos, "gates": {"tests": gate_tests, "t0": gate_t0},
           "device": device, "device_log": dsess.readings, "device_valid": dev_valid,
           "verdict": verdict, "compare": cmp, "prices": {"A": ab["A"], "B": ab["B"]}, "skipped": ab["skipped"],
           "ratios": ab.get("ratio"), "ci_tol": ci_tol,
           "budget_s": budget_s,
           "timing_s": {"build": round(t_build, 1), "ab": round(t_ab, 1), "total": round(time.time() - t_start, 1)}}
    md = smoke_md(rep)
    if out:
        Path(out).write_text(json.dumps(rep, indent=1, default=float) + "\n")
        Path(out).with_suffix(".md").write_text(md)
    log(md)
    return rep


def smoke_md(rep):
    g = rep["gates"]
    s = [f"# vernier bench smoke: {rep['verdict']}", "",
         f"baseline `{rep['baseline']}` vs candidate `{rep['candidate']}` on {rep['machine']['cpu_model']} "
         f"(fp {rep['machine']['fingerprint_id']}, ref score {rep['reference_score']:.3f}), {rep['threads']} thread(s), "
         f"{rep['rounds']} interleaved rounds x {rep['reps']} reps per shape; {rep['timing_s']['total']:.0f} s total.",
         "", f"Gates: unit tests ({g['tests']['level']}) = {g['tests'].get('ok')}; T0 ({g['t0']['mode']}) = "
         f"{g['t0'].get('ok')}", "", ab_md(rep["compare"])]
    return "\n".join(s)


def e2e_anchor(point, lib=None, threads=1, tiles=None, log=print):
    """Run a (small) plan end to end on synthetic noise (same generator as the pass probe, one data set covering the
    plan's window and band) and return measured core-s per tile vs the kernel-price prediction for the same tiles."""
    from . import bench_probes as bp, lowlevel, plan as planmod
    from .run import run as _run
    plan = json.loads((ROOT / point["plan"]).read_text())
    ll = lowlevel.load(lib)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    n_tiles = cp.n_tiles()
    tiles = tiles or [n_tiles // 2]   # a middle tile: per-tile work grows with f (fd range ~ f / tau)
    T_read = float(plan["data"]["T_read"])
    w = plan["data"]["window_gps"]   # the executor reads the central T_read of the window
    w0 = 0.5 * (float(w[0]) + float(w[1])) - 0.5 * T_read - bp.T_SFT
    lo = min(cp.tile(t)["read_lo_hz"] for t in tiles)
    hi = max(cp.tile(t)["read_hi_hz"] for t in tiles)
    k0 = int(math.floor(lo * bp.T_SFT)) - 2
    nb = int(math.ceil((hi - lo) * bp.T_SFT)) + 5
    n_sft = int(math.ceil(T_read / bp.T_SFT)) + 2
    rng = np.random.default_rng(5)
    arrays, timing = [], []
    for X, det in enumerate(plan["data"]["detectors"]):
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * math.sqrt(bp.T_SFT / 4.0)
        arrays.append({"detector": det, "T_sft": bp.T_SFT, "k0": k0, "t_start": w0 + bp.T_SFT * np.arange(n_sft),
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bp._timing(w0 - 1200.0, w0 + n_sft * bp.T_SFT + 1200.0, 3 + X))   # prep needs +-600 s
    data = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(plan["data"]["detectors"])}
    with tempfile.TemporaryDirectory(prefix="vernier_e2e_") as td:
        t0 = time.time()
        res = _run(plan, data, uncertified=True, nthreads=threads, out_dir=td, tiles=tiles, lib=str(ll.path))
        wall = time.time() - t0
    rep = res.report
    per_stage_ns = {r["k"]: r["ns"] for r in rep["cost"]["per_stage"]}
    prim_ns = {-1: {}}
    for t in res.tiles:
        c = t["counters"]
        for name, v in c["prep"]["ns"].items():
            prim_ns[-1][name] = prim_ns[-1].get(name, 0.0) + v
        for k, st in enumerate(c["stages"]):
            for name, v in st["ns"].items():
                prim_ns.setdefault(k, {})[name] = prim_ns.setdefault(k, {}).get(name, 0.0) + v
    return {"id": point["id"], "tiles": tiles, "n_tiles": n_tiles, "wall_s": wall,
            "core_s": rep["cost"].get("core_s", rep["cost"]["cpu_s"]), "per_stage_ns": per_stage_ns,
            "prim_ns": prim_ns, "units": {r["k"]: r["units"] for r in rep["cost"]["per_stage"]}}


def merge(baseline=None, threads=1, rounds=3, reps=2, out_dir=None, e2e_points=("t1_i100", "t1_i40k", "b1e08",
          "b1e09"), replan=True, replan_time=120, workers=2, log=print, smoke_kw=None, prices=None):
    """Release-check level: smoke vs the previous baseline rev (or none), end-to-end anchors
    measured vs predicted, planner re-run at the panel budgets with the new prices -> frontier score; writes
    bench/baseline/<fingerprint>.json."""
    panel = load_panel()
    out_dir = Path(out_dir or REPORT_DIR)
    out_dir.mkdir(parents=True, exist_ok=True)
    sm = None
    if baseline:
        sm = smoke(baseline, threads=threads, rounds=rounds, reps=reps, out=out_dir / "merge_smoke.json", log=log,
                   **(smoke_kw or {}))
    cand_lib = build_tree(ROOT)
    if prices:   # kernel prices measured earlier in THIS session on this machine (checked by fingerprint)
        pr = json.loads(Path(prices).read_text())
        if pr["machine"]["fingerprint_id"] != _prices.machine_fingerprint()["fingerprint_id"]:
            raise RuntimeError("merge: the prices file is from another machine")
    else:
        pr = measure_kernels(panel["shapes"], lib=cand_lib, threads=(threads,), reps=max(3, reps), log=log)
    pt = pr["threads"][str(threads)]
    e2e = []
    dsess = DeviceSession(pr.get("device") or default_device(), log=log)
    dsess.__enter__()       # end-to-end runs on the same device (lock, CPUs, frequency log) as the prices
    old_aff = os.sched_getaffinity(0)
    if dsess.cpus:
        os.sched_setaffinity(0, {int(c) for c in dsess.cpus.split(",")})
    for pid in e2e_points:
        pts = [p for p in panel["points"] if p["id"] == pid]
        if not pts:
            continue
        try:
            m = e2e_anchor(pts[0], lib=cand_lib, threads=threads, log=log)
            dsess.loaded_reading(pid)   # right after the run, the core still loaded
            pred = price_point(_point_tiles(pts[0], m), pt)["core_s"]
            m["predicted_core_s"] = pred
            m["ratio"] = m["core_s"] / pred if pred > 0 else None
            m["flag"] = m["ratio"] is None or abs(m["ratio"] - 1.0) > E2E_TOL
            log(f"  e2e {pid}: measured {m['core_s']:.3g} core-s, predicted {pred:.3g} "
                f"({'FLAG' if m['flag'] else 'ok'})")
        except Exception as e:  # noqa: BLE001
            m = {"id": pid, "error": f"{type(e).__name__}: {e}"}
            log(f"  e2e {pid}: ERROR {m['error'][:200]}")
        e2e.append(m)
    os.sched_setaffinity(0, old_aff)
    dsess.__exit__(None, None, None)
    e2e_valid = dsess.validity()
    frontier = replan_frontier(panel, pr, threads=threads, time_limit=replan_time, workers=workers, log=log) \
        if replan else None
    dev = pr.get("device", "cpu")
    fp = pr["machine"]["fingerprint_id"] + ("" if dev == "cpu" else "-" + dev.replace(":", "_").replace("@", "_"))
    base = {"schema": SCHEMA_BASELINE, "device": pr.get("device", "cpu"), "created": _now(), "git_rev": _git_rev(), "machine": pr["machine"],
            "reference": pr["reference"], "threads": threads, "kernel_prices": pt,
            "fftw_wisdom": pr.get("fftw_wisdom", {"path": None}),
            "panel_core_s": {r["id"]: r["core_s"] for r in timeshare(panel, pr, threads)},
            "frontier_score": frontier, "e2e": e2e, "e2e_device_valid": e2e_valid, "device_log": pr.get("device_log"),
            "valid": pr.get("valid", True) and e2e_valid["valid"], "smoke": sm["verdict"] if sm else None}
    BASELINE_DIR.mkdir(parents=True, exist_ok=True)
    path = BASELINE_DIR / f"{fp}.json"
    path.write_text(json.dumps(base, indent=1, default=float) + "\n")
    log(f"baseline written: {path}")
    return base


def _point_tiles(point, m):
    """A point restricted to the tiles run end to end: units scale by tiles run / all tiles (pass and spectra are per
    tile; combiner units are box totals of the twin, spread evenly over tiles)."""
    f = len(m["tiles"]) / max(1, m["n_tiles"])
    q = dict(point)
    q["calls"] = [dict(g, units={k: v * f for k, v in g["units"].items()}) for g in point["calls"]]
    return q


UNIT_FAMILY = {"pass_sample": "pass", "sc_tap": "spectra", "demod_sample": "spectra", "fstat_bin": "spectra",
               "zoom_sample": "COH_DIRECT", "sum_term": "INCOH_DIRECT", "tree_node": "INCOH_TREE",
               "segcomb_flop": "COH_SEGCOMB", "child_term": "COH_SEGCOMB", "maxplus_cell": "MAXPLUS_TRACK",
               "child": "children"}


def family_ns_per_b(panel, prices, threads="1"):
    """Per kernel family: predicted seconds (measured kernel prices) / b of the planner twin's units (paper-M2), summed
    over the panel designs. Converts the shape-resolved measurement into scalar planner prices."""
    from . import planner_shapes as _shapes
    m2 = _prices.load_builtin("paper-M2")
    pt = prices["threads"][str(threads)]
    t_f, b_f = {}, {}
    for p in panel["points"]:
        if p["kind"] != "panel":
            continue
        r = price_point(p, pt)
        plan = json.loads((ROOT / p["plan"]).read_text())
        est = _shapes.estimate_plan_units(plan)
        for u, n in est["units"].items():
            f = UNIT_FAMILY.get(u)
            if f and u in m2["units"]:
                b_f[f] = b_f.get(f, 0.0) + n * m2["units"][u]["b"]
        fft_b = _prices.cost({"units": {}, "fft_calls": est["fft_calls"]}, m2)["excl"]
        b_f["spectra"] = b_f.get("spectra", 0.0) + fft_b
        for f, t in r["families"].items():
            t_f[f] = t_f.get(f, 0.0) + t
    return {f: (t_f.get(f, 0.0) * 1e9 / b_f[f]) for f in b_f if b_f[f] > 0 and t_f.get(f, 0.0) > 0}


def derived_price_table(prices, threads="1", name=None, panel=None):
    """A vernier-prices/1 table (kind local) for the planner's core_s objective from the measured kernel prices:
    unit ns = paper-M2 b x (ns per b of the unit's kernel family over the panel, family_ns_per_b); FFT classes at the
    spectra family's ns per b. A Python-side shim for shape-resolved spectra pricing."""
    if panel is None:
        try:
            panel = load_panel()
        except FileNotFoundError:
            panel = {"points": []}
    nspb = family_ns_per_b(panel, prices, threads)
    default = float(np.median(list(nspb.values()))) if nspb else 1.0 / _prices.REFERENCE_BASELINE["b_per_ns_ref"]
    m2 = _prices.load_builtin("paper-M2")
    units = {}
    for u, v in m2["units"].items():
        units[u] = {"b": v["b"], "ns": v["b"] * nspb.get(UNIT_FAMILY.get(u, ""), default)}
    fft = []
    for row in m2["fft"]:
        r = dict(row)
        r["ns_per_nlog2n"] = row["b_per_nlog2n"] * nspb.get("spectra", default)
        fft.append(r)
    rs = prices["reference"]["score"]
    fp = prices["machine"]
    tab = {"schema": "vernier-prices/1", "name": name or f"local-bench-{fp['fingerprint_id']}-{datetime.date.today()}",
           "kind": "local", "source": f"vernier.bench derived (family ns/b {json.dumps({k: round(v, 4) for k, v in nspb.items()})}) "
                                     f"| ref_cpu={_prices.REFERENCE_CPU} | ref_score={rs:.6f}",
           "host": fp["host_key"], "date": datetime.date.today().isoformat(), "units": units, "fft": fft,
           "kernels": kernel_price_entries(prices, threads)}
    return _prices.check_table(tab)


def kernel_price_entries(prices, threads="1"):
    """The `kernels` array of vernier-prices/1 (ABI 3, P2) from a vernier-bench-prices/1 document: one entry per
    measured (kernel, variant, impl, device, shape) at the given thread count."""
    out = []
    for e in prices.get("threads", {}).get(str(threads), {}).values():
        if not (isinstance(e, dict) and e.get("ns", 0) > 0 and "kernel" in e):
            continue
        r = {"kernel": e["kernel"], "variant": e["variant"], "impl": e.get("impl", "default"),
             "shape": e.get("shape", {}), "device": e.get("device", "cpu"), "unit": e.get("unit", "template"),
             "ns": float(e["ns"]), "threads": int(threads)}
        if e.get("spread") is not None:
            r["spread"] = float(e["spread"])
        out.append(r)
    return out


MEM_CAP_BYTES = int(float(os.environ.get("VERNIER_BENCH_MEM_GB", "16")) * (1 << 30))   # default 16 GB cap


def set_mem_cap(cap=None):
    """Cap this process's address space (RLIMIT_AS, inherited by children: workers, planner pools)."""
    import resource
    cap = int(cap or MEM_CAP_BYTES)
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        cap = min(cap, hard)
    if soft == resource.RLIM_INFINITY or soft > cap:
        resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
    return cap


def _replan_one(args):
    pid, budget_s, table, time_limit = args
    set_mem_cap()
    from . import planner, planner_shapes as S
    t0 = time.time()
    try:
        p, c, r = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, budget_s, objective="core_s", prices=table,
                               time_limit_s=time_limit)
        return {"id": pid, "budget_core_s": budget_s, "D": r["D_cert"], "shape": r["shape"],
                "core_s": r["cost_core_s"], "s": round(time.time() - t0, 1)}
    except MemoryError:
        return {"id": pid, "budget_core_s": budget_s,
                "error": f"memory cap {MEM_CAP_BYTES / (1 << 30):.0f} GB reached (RLIMIT_AS; VERNIER_BENCH_MEM_GB)"}
    except Exception as e:  # noqa: BLE001
        return {"id": pid, "budget_core_s": budget_s, "error": f"{type(e).__name__}: {e}"}


def replan_frontier(panel, prices, threads=1, time_limit=120, workers=2, log=print):
    """Frontier score D(budget): the planner (objective core_s, prices derived from the measured kernels) re-run at
    each panel budget, the budget being the predicted core-s of the frozen panel design under the same prices."""
    import concurrent.futures
    from . import planner_adapters as _ad
    table = derived_price_table(prices, threads, panel=panel)
    args = []
    for p in panel["points"]:
        if p["kind"] != "panel":
            continue
        plan = json.loads((ROOT / p["plan"]).read_text())
        # the budget is the planner's own cost of the frozen design under the derived table (feasible by
        # construction); D(budget) >= D_frozen unless the measured prices make another design cheaper
        c, _, _ = _ad._table_cost_of_plan(plan, table, "core_s")
        if c > 0:
            args.append((p["id"], float(c) * (1.0 + 1e-6), table, time_limit))
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        res = list(ex.map(_replan_one, args))
    frozen = {p["id"]: (p.get("D_cert"), p.get("shape")) for p in panel["points"]}
    for r in res:
        r["D_frozen"], r["shape_frozen"] = frozen.get(r["id"], (None, None))
        log(f"  replan {r['id']}: " + (f"D {r['D']:.2f} ({r['shape']}; frozen {r['D_frozen']} {r['shape_frozen']})"
                                        if "D" in r else r["error"][:150]))
    return res


# ---- CLI -------------------------------------------------------------------------------------------------------------
def cli_bench(argv=None):
    ap = argparse.ArgumentParser(prog="vernier bench", description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("panel", help="rebuild bench/panel/frontier.json")
    s.add_argument("--plans", default=None)
    s = sub.add_parser("kernels", help="measure the panel's kernel shape set")
    s.add_argument("--device", default=None, choices=sorted(TIMING_DEVICES),
                   help=f"timing device (default: {REF_DEVICE} on the desk machine, else cpu); lock, CPU / clock log")
    s.add_argument("--lib", default=None)
    s.add_argument("--threads", default="1")
    s.add_argument("--reps", type=int, default=5)
    s.add_argument("--only", default="")
    s.add_argument("--cpus", default=None)
    s.add_argument("--out", default=None)
    s.add_argument("--merge-into", default=None, help="update the entries of an existing prices file (same machine)")
    s.add_argument("--anchor", default=None, help="anchor build library; prices = anchor "
                   "price x interleaved B/A on the --cpus core")
    s.add_argument("--anchor-prices", default=None, help="frozen anchor price table (vernier-bench-prices/1 JSON)")
    s.add_argument("--anchor-python", default=None, help="python/ dir of the anchor tree (default: this tree)")
    s.add_argument("--ci-tol", type=float, default=WORKMODE_TOL)
    s.add_argument("--min-pairs", type=int, default=WORKMODE_MIN_PAIRS)
    s.add_argument("--max-pairs", type=int, default=WORKMODE_MAX_PAIRS)
    s = sub.add_parser("timeshare", help="time-share map from a prices file")
    s.add_argument("--prices", required=True)
    s.add_argument("--threads", default="1")
    s.add_argument("--out", default=str(REPORT_DIR / "timeshare"))
    s = sub.add_parser("smoke", help="A/B smoke level against a baseline git rev")
    s.add_argument("--device", default=None, choices=sorted(TIMING_DEVICES),
                   help=f"timing device (default: {REF_DEVICE} on the desk machine, else cpu); lock, CPU / clock log")
    s.add_argument("--baseline", required=True)
    s.add_argument("--threads", type=int, default=1)
    s.add_argument("--rounds", type=int, default=3)
    s.add_argument("--reps", type=int, default=2)
    s.add_argument("--tests", default="quick", choices=["quick", "full", "none"])
    s.add_argument("--t0", default="absolute", choices=["nonregress", "absolute", "off"])
    s.add_argument("--workdir", default=None)
    s.add_argument("--baseline-tree", default=None, help="an exported source tree of the baseline rev (no git on the VM)")
    s.add_argument("--budget-s", type=float, default=420.0,
                   help="A/B time budget [s] (default 420): shapes in order of their "
                        "largest panel time share, the rest skipped; 0 = all")
    s.add_argument("--only", default="", help="restrict the A/B to these kernels (comma-separated)")
    s.add_argument("--cpus", default=None)
    s.add_argument("--out", default=str(REPORT_DIR / "smoke.json"))
    s.add_argument("--workmode", action="store_true", help="WORK MODE (INT-WM-1): CI-driven pairs per shape "
                   "(stop at +-5 %%), no device lock, the clock is a diagnostic")
    s.add_argument("--max-pairs", type=int, default=WORKMODE_MAX_PAIRS)
    s = sub.add_parser("t0", help="Tier-0 checks of one library (JSON on stdout; used by smoke)")
    s.add_argument("--lib", default=None)
    s = sub.add_parser("merge", help="full regression benchmark")
    s.add_argument("--baseline", default=None)
    s.add_argument("--threads", type=int, default=1)
    s.add_argument("--no-replan", action="store_true")
    s.add_argument("--replan-time", type=float, default=120)
    s.add_argument("--workers", type=int, default=2)
    s.add_argument("--prices", default=None, help="kernel prices measured earlier in this session (same machine)")
    s.add_argument("--e2e", default="t1_i100,b1e10,b1e12")
    a = ap.parse_args(argv)
    cap = set_mem_cap()   # every bench run and its children (workers, planner pools) under the memory cap
    if a.cmd not in ("t0",):
        print(f"memory cap {cap / (1 << 30):.0f} GB (RLIMIT_AS)", file=sys.stderr)
    if a.cmd == "panel":
        doc = build_panel(a.plans)
        print(f"{len(doc['points'])} points, {len(doc['shapes'])} kernel shapes -> bench/panel/frontier.json")
    elif a.cmd == "kernels" and a.anchor:
        if not a.anchor_prices or not a.cpus:
            raise SystemExit("--anchor needs --anchor-prices and --cpus (one fixed physical core)")
        panel = load_panel()
        doc = measure_kernels_anchor(panel["shapes"], a.lib, a.anchor, json.loads(Path(a.anchor_prices).read_text()),
                                     threads=int(a.threads.split(",")[0]), reps=a.reps, cpus=a.cpus,
                                     only=set(a.only.split(",")) if a.only else None, device=a.device or "cpu",
                                     tol=a.ci_tol, min_pairs=a.min_pairs, max_pairs=a.max_pairs,
                                     python_a=a.anchor_python)
        out = Path(a.out or REPORT_DIR / f"prices_workmode_{_git_rev()[:7]}.json")
        out.write_text(json.dumps(doc, indent=1, default=float) + "\n")
        print(f"-> {out} (valid: {doc['valid']}, flagged {len(doc['flagged'])})")
    elif a.cmd == "kernels":
        panel = load_panel()
        thr = tuple(int(x) for x in a.threads.split(","))
        doc = measure_kernels(panel["shapes"], lib=a.lib, threads=thr, reps=a.reps, cpus=a.cpus,
                              only=set(a.only.split(",")) if a.only else None, device=a.device)
        if a.merge_into:
            base = json.loads(Path(a.merge_into).read_text())
            if base["machine"]["fingerprint_id"] != doc["machine"]["fingerprint_id"]:
                raise SystemExit("merge-into: other machine fingerprint; prices are only comparable on one machine")
            for thr, ent in doc["threads"].items():
                base["threads"].setdefault(thr, {}).update(ent)
            base.setdefault("merged", []).append({"created": doc["created"], "only": a.only, "git_rev": doc["git_rev"]})
            doc = base
        dev = "" if doc["device"] == "cpu" else "_" + doc["device"].replace(":", "_").replace("@", "_")
        out = Path(a.out or a.merge_into or REPORT_DIR / f"prices_{doc['machine']['fingerprint_id']}{dev}.json")
        out.write_text(json.dumps(doc, indent=1, default=float) + "\n")
        print(f"-> {out}")
    elif a.cmd == "timeshare":
        panel = load_panel()
        pr = json.loads(Path(a.prices).read_text())
        rows = timeshare(panel, pr, a.threads)
        Path(a.out + ".json").write_text(json.dumps({"rows": rows, "prices": a.prices}, indent=1, default=float))
        md = timeshare_md(rows, pr, a.threads)
        Path(a.out + ".md").write_text(md)
        print(md)
    elif a.cmd == "smoke":
        rep = smoke(a.baseline, threads=a.threads, rounds=a.rounds, reps=a.reps, tests=a.tests, t0=a.t0,
                    workdir=a.workdir, out=a.out, cpus=a.cpus, baseline_tree=a.baseline_tree,
                    shapes_only=set(a.only.split(",")) if a.only else None, device=a.device, budget_s=a.budget_s,
                    ci_tol=WORKMODE_TOL if a.workmode else None, max_pairs=a.max_pairs)
        return 0 if rep["verdict"] in ("PASS", "NEUTRAL") else 1
    elif a.cmd == "t0":
        print(json.dumps(t0_one(a.lib), default=str))
    elif a.cmd == "merge":
        merge(a.baseline, threads=a.threads, replan=not a.no_replan, replan_time=a.replan_time, workers=a.workers,
              prices=a.prices, e2e_points=tuple(x for x in a.e2e.split(",") if x))
    return 0


if __name__ == "__main__":
    sys.exit(cli_bench())
