# SPDX-License-Identifier: GPL-3.0-or-later
"""INT-WM-1 (work mode): CI-driven interleaved A/B per kernel shape and anchor x ratio price tables (no library
needed: fake workers)."""
import math
import random

from vernier import bench


class FakeWorker:
    """ns per unit = base x (1 + noise); B is `factor` x A."""
    registry = {}

    def __init__(self, lib, threads=1, include=None, python_dir=None, cpus=None, tag="A", device="cpu"):
        self.tag = tag
        self.factor = 1.0 if tag == "A" else FakeWorker.registry.get("factor", 1.0)
        self.noise = FakeWorker.registry.get("noise", 0.0)
        self.rng = random.Random(1 if tag == "A" else 2)
        self.calls = 0

    def measure(self, key, reps=2, seed=11):
        self.calls += 1
        base = 10.0 * self.factor
        return {"ok": True, "unit": "template",
                "ns_per_unit": [base * (1.0 + self.rng.gauss(0.0, self.noise)) for _ in range(reps)]}

    def close(self):
        pass


def test_ratio_ci():
    gm, lo, hi = bench.ratio_ci([math.log(1.2)] * 5)
    assert abs(gm - 1.2) < 1e-12 and abs(lo - 1.2) < 1e-12 and abs(hi - 1.2) < 1e-12
    gm, lo, hi = bench.ratio_ci([0.0])
    assert hi == float("inf")
    assert bench.ci_converged(1.0, 0.96, 1.04) and not bench.ci_converged(1.0, 0.9, 1.04)


def test_pairs_stop_at_min_when_quiet():
    FakeWorker.registry = {"factor": 0.8, "noise": 0.0}
    wa, wb = FakeWorker("a", tag="A"), FakeWorker("b", tag="B")
    ra, rb, info = bench.ab_pairs_until_ci(wa, wb, {"kernel": "INCOH_DIRECT"}, reps=2)
    assert info["pairs"] == bench.WORKMODE_MIN_PAIRS and info["converged"]
    assert abs(info["ratio"] - 0.8) < 1e-9
    assert wa.calls == wb.calls == bench.WORKMODE_MIN_PAIRS


def test_pairs_cap_when_noisy():
    FakeWorker.registry = {"factor": 1.0, "noise": 0.5}
    wa, wb = FakeWorker("a", tag="A"), FakeWorker("b", tag="B")
    _, _, info = bench.ab_pairs_until_ci(wa, wb, {"kernel": "INCOH_DIRECT"}, reps=1, max_pairs=6)
    assert info["pairs"] == 6 and not info["converged"]


def test_anchor_table_is_anchor_times_ratio():
    FakeWorker.registry = {"factor": 0.5, "noise": 0.0}
    key = {"kernel": "INCOH_DIRECT", "variant": "row", "impl": "default", "shape": {"N": 4}, "device": "cpu"}
    shapes = {"s1": key, "s2": dict(key, shape={"N": 8})}
    anchor = {"git_rev": "96face8", "threads": {"1": {"s1": {"ns": 3.0, "unit": "template"}}}}
    doc = bench.measure_kernels_anchor(shapes, "libB.so", "libA.so", anchor, worker_cls=FakeWorker, log=lambda *a: None)
    e1, e2 = doc["threads"]["1"]["s1"], doc["threads"]["1"]["s2"]
    assert abs(e1["ns"] - 1.5) < 1e-9 and e1["converged"] and e1["anchor_ns"] == 3.0
    assert e2.get("anchor_missing") and "s2" in doc["flagged"] and not doc["valid"]
    assert doc["mode"] == "workmode-anchor" and "diagnostics" in doc


def test_worker_env_has_workmode_settings(monkeypatch):
    seen = {}

    class P:
        def __init__(self, cmd, **kw):
            seen.update(kw["env"])
            self.stdin = self.stdout = None

    monkeypatch.setattr(bench.subprocess, "Popen", P)
    monkeypatch.setattr(bench.Worker, "call", lambda self, msg, timeout=None: {})
    bench.Worker("lib.so")
    assert seen["GLIBC_TUNABLES"] == "glibc.malloc.hugetlb=1" and seen["OPENBLAS_NUM_THREADS"] == "1"


# ---- Bench workers load the machine's FFTW wisdom explicitly ----------------------------------------------------------
def _capture_env(monkeypatch):
    seen = []

    class P:
        def __init__(self, cmd, **kw):
            seen.append(kw["env"])
            self.stdin = self.stdout = None

    monkeypatch.setattr(bench.subprocess, "Popen", P)
    monkeypatch.setattr(bench.Worker, "call", lambda self, msg, timeout=None: {})
    return seen


def test_worker_wisdom_explicit_on_every_side(monkeypatch, tmp_path):
    seen = _capture_env(monkeypatch)
    wf = tmp_path / "m.wisdom"
    wf.write_text("(fftw-3.3 fake)\n")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", str(wf))
    assert bench.fftw_wisdom_file("lib.so") == str(wf.resolve())
    w = bench.Worker("lib.so")
    assert seen[-1]["VERNIER_FFTW_WISDOM"] == str(wf.resolve()) and w.wisdom == str(wf.resolve())
    assert seen[-1]["VERNIER_FFTW_MODE"] == "eager"
    bench.Worker("lib.so", wisdom=None)                    # anchor side of anchor x ratio
    assert seen[-1]["VERNIER_FFTW_WISDOM"] == "none"
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    assert bench.fftw_wisdom_file("lib.so") is None
    bench.Worker("lib.so")
    assert seen[-1]["VERNIER_FFTW_WISDOM"] == "none"
    monkeypatch.delenv("VERNIER_FFTW_WISDOM")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM_DIR", str(tmp_path / "empty"))
    assert bench.fftw_wisdom_file("no-such-lib.so") is None  # no library / no file: no wisdom
    assert bench.wisdom_info(None) == {"path": None}
    assert len(bench.wisdom_info(str(wf))["sha256"]) == 64


def test_default_wisdom_name_matches_the_library(tmp_path, monkeypatch):
    """bench.fftw_wisdom_file resolves the same per-machine file as src/core/fftw_wisdom.c loads by default."""
    import ctypes
    import os
    import subprocess
    import sys
    from pathlib import Path
    import pytest
    lib = Path(os.environ.get("VERNIER_LIB", str(Path(__file__).resolve().parents[2] / "build" / "libvernier.so")))
    if not lib.exists():
        pytest.skip("libvernier.so not built")
    code = r"""
import ctypes, sys
lib = ctypes.CDLL(sys.argv[1])
if sys.argv[2] == "make":   # a real (tiny) wisdom file from the FFTW the library links
    lib.fftwf_malloc.restype = ctypes.c_void_p
    lib.fftwf_malloc.argtypes = [ctypes.c_size_t]
    lib.fftwf_plan_dft_1d.restype = ctypes.c_void_p
    lib.fftwf_plan_dft_1d.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_uint]
    lib.fftwf_export_wisdom_to_filename.argtypes = [ctypes.c_char_p]
    a, b = lib.fftwf_malloc(512), lib.fftwf_malloc(512)
    lib.fftwf_plan_dft_1d(64, a, b, -1, 0)
    lib.fftwf_export_wisdom_to_filename(sys.argv[3].encode())
else:
    lib.vn_x_fftw_wisdom_path.restype = ctypes.c_char_p
    print(lib.vn_x_fftw_wisdom_init(), lib.vn_x_fftw_wisdom_path().decode())
"""
    monkeypatch.delenv("VERNIER_FFTW_WISDOM", raising=False)
    monkeypatch.delenv("VERNIER_FFTW_MODE", raising=False)
    monkeypatch.setenv("VERNIER_FFTW_WISDOM_DIR", str(tmp_path))
    assert bench.fftw_wisdom_file(lib) is None                  # no file yet
    tmp = tmp_path / "w.tmp"
    assert subprocess.run([sys.executable, "-c", code, str(lib), "make", str(tmp)]).returncode == 0
    h = ctypes.CDLL(str(lib))
    ver = ctypes.cast(ctypes.addressof(ctypes.c_char.in_dll(h, "fftwf_version")), ctypes.c_char_p).value.decode()
    py = tmp_path / f"{bench._wisdom_fp(bench._cpu_model() or 'unknown-cpu')}__{bench._wisdom_fp(ver)}.wisdom"
    tmp.rename(py)
    assert bench.fftw_wisdom_file(lib) == str(py)
    out = subprocess.run([sys.executable, "-c", code, str(lib), "path"], capture_output=True, text=True,
                         env=dict(os.environ))
    loaded, cpath = out.stdout.split(" ", 1)
    assert loaded == "1" and cpath.strip() == str(py)            # the C library loads exactly that file
