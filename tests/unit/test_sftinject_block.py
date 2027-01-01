# SPDX-License-Identifier: GPL-3.0-or-later
"""SFTInjector.inject's cache-blocked default (method "block") and the optional GPU path (method "cupy") give
bins bit-identical to the original sparse-list path (method "sparse") on gapped, masked, multi-detector layouts with
several SFT lengths, block sizes and injection positions (inside, straddling and outside the band), and on real O4a
bands of the real-data search when the desk data are present."""
import json
import os
from pathlib import Path

import numpy as np
import pytest

from vernier import ephem, sftinject

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "tests" / "t0" / "plans" / "t0_fstat_seg_C.plan.json"
TIMING = ROOT / "tests" / "unit" / "data" / "t0_timing.npz"
T_LO, T_SPAN = 1368975618.0, 86000.0          # inside the t0 timing tables (1368973418 + 153 x 600 s)
REF = 1369018818.0


def _tabs():
    p = json.loads(PLAN.read_text())
    tabs = ephem.load(str(TIMING))
    return {d: ephem.find(tabs, d, p["box"]["sky"]["ra"], p["box"]["sky"]["dec"]) for d in ("H1", "L1")}


def _layout(rng, T_sft, n_sft, f_lo, nb, dets=("H1", "L1"), gap_frac=0.3, mask_frac=0.1):
    """Gapped SFT start times, noise bins and zeroed (masked) bin ranges, per detector."""
    out = {}
    for d in dets:
        slots = np.arange(int(T_SPAN // T_sft) - 1)
        keep = np.sort(rng.choice(slots, size=min(n_sft, int(len(slots) * (1 - gap_frac))), replace=False))
        ts = T_LO + T_sft * keep.astype(np.float64)
        X = ((rng.standard_normal((ts.size, nb)) + 1j * rng.standard_normal((ts.size, nb))) * np.sqrt(T_sft / 4))
        X = X.astype(np.complex64)
        for _ in range(3):                       # masked (zeroed) bin ranges, some only in part of the SFTs
            c = int(rng.integers(0, nb)); w = max(1, int(mask_frac * nb / 3))
            r0 = int(rng.integers(0, max(1, ts.size // 2)))
            X[r0:, c:c + w] = 0
        out[d] = dict(t_start=ts, bins=X, T_sft=float(T_sft), k0=int(round(f_lo * T_sft)))
    return out


def _injs(rng, f_lo, f_hi, n, h0=0.3):
    q = []
    for _ in range(n):
        q.append(dict(f=float(rng.uniform(f_lo, f_hi)), fd=float(rng.uniform(-3e-9, 0.0)), fdd=float(rng.uniform(0, 1e-18)),
                      h0=h0, cosi=float(rng.uniform(-1, 1)), psi=float(rng.uniform(0, np.pi)), phi0=float(rng.uniform(0, 2 * np.pi))))
    return q


def _same(a, b):
    return all(np.array_equal(a[d]["bins"].view(np.uint64), b[d]["bins"].view(np.uint64)) for d in a) and set(a) == set(b)


LAYOUTS = [  # (T_sft, n_sft, half, N, n_bins, detectors)
    (1800.0, 40, 200, 512, 540, ("H1", "L1")),
    (900.0, 70, 120, 512, 300, ("H1", "L1")),
    (240.0, 200, 40, 128, 96, ("H1", "L1")),
    (1800.0, 30, 200, 512, 900, ("H1", "L1", "V1")),     # 3 detectors (V1 reuses the H1 table)
]


@pytest.mark.parametrize("lay", LAYOUTS, ids=["T1800", "T900", "T240", "3det"])
@pytest.mark.parametrize("B", [1, 7, 64, 10000])
def test_block_equals_sparse_bitwise(lay, B):
    T_sft, n_sft, half, N, nb, dets = lay
    rng = np.random.default_rng(int(T_sft) + B + len(dets))
    tabs = _tabs(); tabs["V1"] = tabs["H1"]
    f_lo = 200.0
    arr = _layout(rng, T_sft, n_sft, f_lo, nb, dets)
    f_hi = f_lo + nb / T_sft
    injs = _injs(rng, f_lo + 2 / T_sft, f_hi - 2 / T_sft, 5)
    injs += [dict(injs[0], f=f_lo - 0.4 * half / T_sft),            # window straddles the low edge
             dict(injs[1], f=f_hi + 0.4 * half / T_sft),            # window straddles the high edge
             dict(injs[2], f=f_hi + 5.0 * half / T_sft)]            # entirely outside the block: no bin touched
    S = sftinject.SFTInjector(arr, tabs, REF, half=half, N=N, rows_per_block=B)
    ref = S.inject(injs, method="sparse")
    blk = S.inject(injs, method="block")
    assert _same(ref, blk)
    for d in dets:   # inputs untouched, complex64 out, not aliased
        assert blk[d]["bins"].dtype == np.complex64 and not np.shares_memory(blk[d]["bins"], arr[d]["bins"])
    # single injections, an empty list and the outside-only injection
    for sub in (injs[3:4], [], injs[-1:]):
        assert _same(S.inject(sub, method="sparse"), S.inject(sub, method="block"))
    assert _same(S.inject(injs[-1:]), {d: dict(arr[d]) for d in dets})


def test_default_and_env_switch(monkeypatch):
    rng = np.random.default_rng(3)
    arr = _layout(rng, 1800.0, 30, 200.0, 540)
    tabs = _tabs()
    injs = _injs(rng, 200.01, 200.29, 3)
    S = sftinject.SFTInjector(arr, tabs, REF, half=200, N=512)
    calls = []
    for name in ("_inject_block", "_inject_sparse"):
        orig = getattr(S, name)
        monkeypatch.setattr(S, name, (lambda o, n: (lambda *a, **k: calls.append(n) or o(*a, **k)))(orig, name))
    monkeypatch.delenv("VERNIER_SFTINJECT_METHOD", raising=False)
    a = S.inject(injs)
    monkeypatch.setenv("VERNIER_SFTINJECT_METHOD", "sparse")
    b = S.inject(injs)
    c = S.inject(injs, method="block")                                   # keyword beats env
    d = S.inject(injs, sparse={k: S.sparse(k, injs) for k in arr})      # precomputed lists -> sparse path
    assert calls == ["_inject_block", "_inject_sparse", "_inject_block", "_inject_sparse"]
    assert _same(a, b) and _same(a, c) and _same(a, d)
    monkeypatch.setenv("VERNIER_SFTINJECT_METHOD", "bogus")
    with pytest.raises(ValueError):
        S.inject(injs)
    with pytest.raises(ValueError):
        S.inject(injs, method="bogus")


def _cupy_ok():
    """cupy importable, a CUDA device present and cuFFT loadable (a tiny FFT runs)."""
    try:
        import cupy as cp
        if cp.cuda.runtime.getDeviceCount() < 1:
            return False
        cp.fft.fft(cp.ones(8, dtype=cp.complex128))
        cp.get_default_memory_pool().free_all_blocks()
        return True
    except Exception:
        return False


@pytest.mark.skipif(not _cupy_ok(), reason="cupy / CUDA device not available")
def test_cupy_equals_sparse_bitwise_and_frees_memory():
    import cupy as cp
    rng = np.random.default_rng(11)
    tabs = _tabs()
    arr = _layout(rng, 1800.0, 40, 200.0, 540)
    injs = _injs(rng, 200.01, 200.29, 6) + [dict(f=199.95, fd=0.0, fdd=0.0, h0=0.2)]
    S = sftinject.SFTInjector(arr, tabs, REF, half=200, N=512)
    pool = cp.get_default_memory_pool()
    pool.free_all_blocks()
    assert _same(S.inject(injs, method="sparse"), S.inject(injs, method="cupy"))
    assert pool.total_bytes() == 0


# --- real O4a bands of the real-data search (desk only) ---------------------------------------------------------------------
# VERNIER_REALDATA_DIR: directory with sfts/{H1,L1}_<band>.sft and timing_velajr_o4a.npz of the O4a real-data search
RD = Path(os.environ.get("VERNIER_REALDATA_DIR", "benchmark/external/realdata"))


def _realdata(stem, f0, n_sft=None):
    arr = sftinject.read_band_arrays([str(RD / "sfts" / f"H1_{stem}.sft"), str(RD / "sfts" / f"L1_{stem}.sft")],
                                     f0 - 1.0, f0 + 2.0, detectors=("H1", "L1"), clip=True)
    if n_sft:
        arr = {d: dict(b, t_start=b["t_start"][:n_sft], bins=b["bins"][:n_sft]) for d, b in arr.items()}
    tim = {t.detector: t for t in ephem.load(str(RD / "timing_velajr_o4a.npz"))}
    return arr, tim


def _realdata_injs(f0, n):
    rng = np.random.default_rng(f0)
    injs = _injs(rng, f0, f0 + 1.0, n, h0=1e-24)
    for q in injs:
        q["fd"] = float(rng.uniform(-f0 / (4 * 5.1e3 * 3.156e7), 0.0))   # Vela Jr age box
    return injs


_NEED_RD = pytest.mark.skipif(not (RD / "sfts" / "H1_b00_020_040.sft").exists(), reason="real-data O4a SFTs not on this machine")


@_NEED_RD
@pytest.mark.timeout(300)
@pytest.mark.parametrize("stem,f0", [("b00_020_040", 27), ("b20_420_440", 434)])
def test_realdata_bands_bitwise(stem, f0):
    """The real-data rerun's array path (read_band_arrays over [f0 - 1, f0 + 2] Hz, H1 + L1, its timing, the first
    1500 gapped O4a SFTs per detector): block == sparse for 4 injections and for one (the sub-box case)."""
    arr, tim = _realdata(stem, f0, n_sft=1500)
    injs = _realdata_injs(f0, 4)
    S = sftinject.SFTInjector(arr, tim, 1381750000.0)
    assert _same(S.inject(injs, method="sparse"), S.inject(injs))
    assert _same(S.inject(injs[:1], method="sparse"), S.inject(injs[:1]))


@_NEED_RD
@pytest.mark.slow
@pytest.mark.parametrize("stem,f0", [("b00_020_040", 27), ("b20_420_440", 434)])
def test_realdata_full_bands_bitwise(stem, f0):
    """As above on all ~7400 SFTs per detector with 12 injections (the real-data rerun's level size)."""
    arr, tim = _realdata(stem, f0)
    injs = _realdata_injs(f0, 12)
    S = sftinject.SFTInjector(arr, tim, 1381750000.0)
    assert _same(S.inject(injs, method="sparse"), S.inject(injs))
