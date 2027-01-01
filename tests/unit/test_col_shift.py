# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-segment fd-column shift (`col_shift: per_segment`) + column-averaged law (`col_avg/1` & `col_avg/2`).

Tests:
  1. col_mixture (`col_avg/1`) & col_tmix (`col_avg/2`): valid distributions, C-4 tail, MC dominance.
  2. plan_law opt-in activation, VERNIER_SUBBIN_LAW=off override, certified D lift.
  3. Schema + Python plan.validate + C lowlevel.Plan validation (accepts valid, rejects invalid).
  4. Bit-identity when col_shift is off ("none" vs omitted, and vs baseline build if present).
  5. AVX2 (libvernier.so) == scalar (libvernier_scalar.so) across INCOH_DIRECT (full + child_batch) and COH_SEGCOMB.
  6. Direct C vn_spectra_build no-clamping grid check (col_fd, col_fd_u, col_dfd, zero edge clamping).
  7. Real C executor noiseless CW signal injection recovery at interior worst-case and tile-edge fd.
"""
import copy
import ctypes
import math
import os
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from vernier import bench_probes as bp  # noqa: E402
from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402
from vernier import plan_law as PL  # noqa: E402
from vernier import sftinject  # noqa: E402
from vernier import subbin_law as SL  # noqa: E402
from vernier.ephem import TimingTable  # noqa: E402
from vernier.schema import SchemaError  # noqa: E402

import test_spectra as TS  # noqa: E402

T_SFT = 1800.0


# ---- 1. Law tests ----------------------------------------------------------------------------------------------

@pytest.mark.parametrize("subbin", [True, False])
@pytest.mark.parametrize("P,y,z,M", [(2, 1.5, 0.0, 64), (4, 2.2, 0.05, 48), (2, 0.4, 0.0, 12)])
def test_col_mixture_distribution_and_mc(P, y, z, M, subbin):
    mx = SL.col_mixture(P, y, z, M, has_subbin=subbin)
    sig = [s for s, _ in mx]
    ps = [p for _, p in mx]
    assert all(p >= 0.0 for p in ps)
    assert sum(ps) == pytest.approx(1.0, abs=1e-12) and sum(ps) >= 1.0 - 1e-15
    assert sig == sorted(sig)
    assert sig[-1] == PL.sigma_e(P, y, z)

    a, b, c = SL.zparams(P, y, z)
    rng = np.random.default_rng(17)
    n = 150000
    Q = np.zeros(n)
    for _ in range(M):
        eta = rng.uniform(-0.5, 0.5, n)
        if subbin:
            eps = np.abs(rng.uniform(-0.5, 0.5, n))
            Q += (a * eps + b) ** 2 + (2.0 * c * eta) ** 2
        else:
            Q += (0.5 * a + b) ** 2 + (2.0 * c * eta) ** 2
    Q /= M
    tail = 1.0
    for s, p in mx[:-1]:
        tail -= p
        emp = float(np.mean(Q > s * s))
        se = math.sqrt(max(emp * (1.0 - emp), 1.0 / n) / n)
        assert emp <= tail + 5.0 * se + 1e-12, (P, y, M, subbin, s, emp, tail)


@pytest.mark.parametrize("subbin", [True, False])
@pytest.mark.parametrize("alloc", ["equal", "one_a", "one_b", "mixed", "split"])
def test_col_tmix_tails_dominate_mc(subbin, alloc):
    P, y, z, M, mu = 2, 1.8, 0.0, 32, 0.25
    t = np.array([0.0, 0.3, 0.85])
    items = SL.col_tmix(P, y, z, M, mu, t, has_subbin=subbin)
    a, b, c = SL.zparams(P, y, z)
    d = 2.0 * c
    rng = np.random.default_rng(29)
    n = 100000
    for it_t in range(t.size):
        S = M * mu * t[it_t]
        al = np.zeros(M)
        be = np.zeros(M)
        if alloc == "equal":
            if subbin:
                al[:] = math.sqrt(0.5 * S / M)
                be[:] = math.sqrt(0.5 * S / M)
            else:
                be[:] = math.sqrt(S / M)
        elif alloc == "one_a":
            al[0] = math.sqrt(S)
        elif alloc == "one_b":
            be[0] = math.sqrt(S)
        elif alloc == "mixed":
            al[: M // 2] = math.sqrt(0.6 * S / (M // 2))
            be[M // 2 :] = math.sqrt(0.4 * S / (M - M // 2))
        else:
            be[: M // 2] = math.sqrt(S / (M // 2))
        eta = rng.uniform(-0.5, 0.5, (n, M))
        if subbin:
            eps = rng.uniform(-0.5, 0.5, (n, M))
            Y = np.mean(a * a * eps * eps + 2.0 * a * al[None, :] * eps
                        + d * d * eta * eta + 2.0 * d * be[None, :] * eta, axis=1)
        else:
            Y = np.mean(d * d * eta * eta + 2.0 * d * be[None, :] * eta, axis=1)
        tail = 1.0
        for t_eff, _sig, p in items[:-1]:
            tail -= p[it_t]
            yj = (t_eff[it_t] - t[it_t]) * mu
            emp = float(np.mean(Y > yj))
            assert emp <= tail + 5.0 * math.sqrt(max(emp, 1.0 / n) / n) + 1e-12


def test_plan_law_col_shift_opt_in_and_depth_gain(monkeypatch):
    # Minimal coarse fstat_seg stage with large column residual (y ~ 2.4, similar to cl_hp50/55 with cc=1)
    T_seg = 10000.0
    N = 40
    dfd = 2.4 / (T_seg * T_seg)
    n_col_fd = 10
    plan = {
        "schema": "vernier-plan/1",
        "meta": {"name": "col_shift_law_test"},
        "box": {"sky": {"ra": 1.0, "dec": 0.5}, "ref_time_gps": 1000200000.0,
                "f": [100.0, 100.05],
                "fd": {"rule": "range", "lo": -0.5 * n_col_fd * dfd, "hi": 0.5 * n_col_fd * dfd},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1000000000.0, 1000400000.0],
                 "T_read": 400000.0, "T_sft": 1800.0, "noise": "known"},
        "prep": {"resampler": {"kind": "wls"}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": False, "tile": {"df_hz": 0.05, "dfd": n_col_fd * dfd}},
        "spectra": [{"id": "c", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": N}, "P": 2,
                     "cols": {"fd": n_col_fd, "fdd": 1}, "pad_bins": 2,
                     "subbin_shift": "per_segment"}],
        "stages": [{"k": 0, "T": T_seg, "L": 400000.0, "N": N, "spectra": "c",
                    "combine": {"kind": "INCOH_DIRECT", "variant": "auto"},
                    "bank": {"kind": "fftgrid", "mu": 0.25},
                    "select": {"kind": "union_final", "alpha": 0.01, "dof": 4 * N,
                               "x": float(stats.chi2.isf(1e-12, 4 * N))}}],
        "rng": {"seed": 42, "generator": "philox4x32-10"},
    }
    st_sb = PL.plan_ladder_stages(plan)
    assert "sigma_mix" in st_sb[0] and len(st_sb[0]["shift_geo"]) == 4
    D_sb, _ = PL.certify_ladder(st_sb)

    plan_col = copy.deepcopy(plan)
    plan_col["spectra"][0]["col_shift"] = "per_segment"
    st_col = PL.plan_ladder_stages(plan_col)
    assert len(st_col[0]["shift_geo"]) == 6 and st_col[0]["shift_geo"][4] is True
    D_col, _ = PL.certify_ladder(st_col)
    assert D_col > 1.03 * D_sb, f"Expected >3% certified D gain, got {D_sb:.3f} -> {D_col:.3f}"

    # col_shift alone (without subbin_shift) also lifts over unshifted C-4
    plan_only = copy.deepcopy(plan_col)
    plan_only["spectra"][0]["subbin_shift"] = "none"
    plan_c4 = copy.deepcopy(plan)
    plan_c4["spectra"][0]["subbin_shift"] = "none"
    D_c4, _ = PL.certify_ladder(PL.plan_ladder_stages(plan_c4))
    D_only, _ = PL.certify_ladder(PL.plan_ladder_stages(plan_only))
    assert D_only > 1.02 * D_c4

    monkeypatch.setenv("VERNIER_SUBBIN_LAW", "off")
    st_off = PL.plan_ladder_stages(plan_col)
    assert "sigma_mix" not in st_off[0] and "shift_geo" not in st_off[0]


# ---- helpers for C executor tests ------------------------------------------------------------------------------

def _multistage_fstat_plan(col_shift="none", subbin_shift="none", n_col_fd=4, seed=4711,
                           n_seg=8, T_seg=3600.0, y_target=1.6, fine_col_shift="none"):
    """Small 3-stage fstat_seg plan exercising INCOH_DIRECT full, INCOH_DIRECT child_batch, and COH_SEGCOMB."""
    T_read = n_seg * T_seg
    dfd = y_target / (T_seg * T_seg)
    fd_span = n_col_fd * dfd
    f0 = 200.0
    df_tile = 0.02
    t0 = bp.GPS0
    ref_time = t0 + 0.5 * T_read
    sp0 = {
        "id": "coarse", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
        "segments": {"select": "all", "count": n_seg}, "P": 2,
        "cols": {"fd": n_col_fd, "fdd": 1}, "pad_bins": 4,
        "subbin_shift": subbin_shift,
    }
    if col_shift is not None:
        sp0["col_shift"] = col_shift
    sp1 = {
        "id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T_seg,
        "segments": {"select": "all", "count": n_seg}, "P": 2,
        "cols": {"fd": n_col_fd, "fdd": 1}, "pad_bins": 4,
        "subbin_shift": subbin_shift,
    }
    if fine_col_shift is not None:
        sp1["col_shift"] = fine_col_shift
    dof0 = 4 * n_seg
    # Low thresholds so stage 0 -> 1 -> 2 all have survivors to compare
    x0 = float(stats.chi2.isf(0.05, dof0))
    x1 = float(stats.chi2.isf(0.02, dof0))
    x2 = float(stats.chi2.isf(0.01, 4 * (n_seg // 2)))
    return {
        "schema": "vernier-plan/1", "meta": {"name": "col_shift_test"},
        "box": {"sky": {"ra": 1.0, "dec": 0.5}, "ref_time_gps": ref_time,
                "f": [f0, f0 + df_tile],
                "fd": {"rule": "range", "lo": -0.5 * fd_span, "hi": 0.5 * fd_span},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [t0, t0 + T_read],
                 "T_read": T_read, "T_sft": T_SFT, "noise": "known"},
        "prep": {"resampler": {"kind": "wls"}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": False, "tile": {"df_hz": df_tile, "dfd": fd_span}},
        "spectra": [sp0, sp1],
        "stages": [
            {"k": 0, "T": T_seg, "L": T_read, "N": n_seg, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "auto"},
             "bank": {"kind": "fftgrid", "step": [1.0 / (2.0 * T_seg), 1.0 / (T_seg * T_read), 0.0]},
             "select": {"kind": "empirical", "dof": dof0, "x": x0, "cap": {"per_tile": 512, "overflow": "declare"}}},
            {"k": 1, "T": T_seg, "L": T_read, "N": n_seg, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "shift": "uniform_cell",
                      "enclosure": "rect_window", "win": [1, 1, 0],
                      "step": [1.0 / (4.0 * T_seg), 0.5 / (T_seg * T_read), 0.0],
                      "m_max": 16, "rng_stream": 1},
             "select": {"kind": "empirical", "dof": dof0, "x": x1, "cap": {"per_tile": 256, "overflow": "declare"}}},
            {"k": 2, "T": 2.0 * T_seg, "L": T_read, "N": n_seg // 2, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 2},
             "bank": {"kind": "children", "lattice": "fftgrid", "shift": "uniform_cell",
                      "enclosure": "rect_window", "win": [1, 1, 0],
                      "step": [1.0 / (4.0 * T_seg), 0.25 / (T_seg * T_read), 0.0],
                      "m_max": 16, "rng_stream": 2},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4 * (n_seg // 2), "x": x2}},
        ],
        "rng": {"seed": seed, "generator": "philox4x32-10"},
    }


def _make_noise_data(ll, plan, seed=11):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * T_SFT)) - 2
    nb = int(math.ceil((hi - lo) * T_SFT)) + 5
    T_read = float(plan["data"]["T_read"])
    n_sft = int(round(T_read / T_SFT)) + 2
    t_all = bp.GPS0 - T_SFT + T_SFT * np.arange(n_sft)
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * math.sqrt(T_SFT / 4.0)
        arrays.append({"detector": det, "T_sft": T_SFT, "k0": k0, "t_start": t_all,
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bp._timing(bp.GPS0 - 3 * T_SFT, bp.GPS0 + T_read + 3 * T_SFT, seed + X))
    d = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
         "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"]}
    return cp, lowlevel.Data(ll, d), d


# ---- 2. Schema + C decoder tests -------------------------------------------------------------------------------

def test_schema_and_c_decoder_col_shift():
    ll = lowlevel.load()
    good = _multistage_fstat_plan(col_shift="per_segment", fine_col_shift="per_segment")
    planmod.validate(good)
    lowlevel.Plan(ll, planmod.canonical_bytes(good))

    bad_cases = [
        ("n_col_fd=1", lambda p: p["spectra"][0]["cols"].update(fd=1)),
        ("n_col_fdd=2", lambda p: p["spectra"][0]["cols"].update(fdd=2)),
        ("wrong_kind", lambda p: p["spectra"][0].update(kind="fft_seg", emit="power")),
        ("lazy", lambda p: p["spectra"][0].update(lazy=True)),
    ]
    for name, mut in bad_cases:
        bad = copy.deepcopy(good)
        mut(bad)
        with pytest.raises(SchemaError, match="col_shift"):
            planmod.validate(bad)
        with pytest.raises(lowlevel.VernierError):
            lowlevel.Plan(ll, planmod.canonical_bytes(bad))


# ---- 3. Bit-identity when col_shift is off ---------------------------------------------------------------------

def test_col_shift_off_bit_identical(monkeypatch):
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    ll = lowlevel.load()
    p_omit = _multistage_fstat_plan(col_shift=None, fine_col_shift=None, subbin_shift="per_segment")
    p_none = _multistage_fstat_plan(col_shift="none", fine_col_shift="none", subbin_shift="per_segment")
    cp_omit, data, d = _make_noise_data(ll, p_omit, seed=19)
    cp_none = lowlevel.Plan(ll, planmod.canonical_bytes(p_none))

    r_omit = lowlevel.execute_tile(ll, cp_omit, data, 0, nthreads=1, flags=1)
    r_none = lowlevel.execute_tile(ll, cp_none, data, 0, nthreads=1, flags=1)
    assert r_omit["conformance"] == r_none["conformance"]
    for k in ("f", "fd", "fdd", "stat"):
        np.testing.assert_array_equal(r_omit["candidates"][k], r_none["candidates"][k])

    base_env = os.environ.get("VERNIER_BASE_LIB")
    if base_env and Path(base_env).exists():
        ll_base = lowlevel.load(base_env)
        cp_base = lowlevel.Plan(ll_base, planmod.canonical_bytes(p_omit))
        data_base = lowlevel.Data(ll_base, d)
        r_base = lowlevel.execute_tile(ll_base, cp_base, data_base, 0, nthreads=1, flags=1)
        assert r_omit["conformance"] == r_base["conformance"]
        for k in ("f", "fd", "fdd", "stat"):
            np.testing.assert_array_equal(r_omit["candidates"][k], r_base["candidates"][k])


# ---- 4. AVX2 vs scalar exact agreement when col_shift is ON ----------------------------------------------------

@pytest.mark.parametrize("subbin_shift", ["none", "per_segment"])
@pytest.mark.parametrize("n_col_fd", [3, 7])
def test_col_shift_avx2_matches_scalar(subbin_shift, n_col_fd, monkeypatch):
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    scalar_so = ROOT / "build/libvernier_scalar.so"
    if not scalar_so.exists():
        pytest.skip("build/libvernier_scalar.so not built")
    ll_avx = lowlevel.load(str(ROOT / "build/libvernier.so"))
    ll_sca = lowlevel.load(str(scalar_so))

    p = _multistage_fstat_plan(col_shift="per_segment", fine_col_shift="per_segment",
                               subbin_shift=subbin_shift, n_col_fd=n_col_fd, seed=77 + n_col_fd)
    cp_avx, data_avx, d = _make_noise_data(ll_avx, p, seed=23 + n_col_fd)
    cp_sca = lowlevel.Plan(ll_sca, planmod.canonical_bytes(p))
    data_sca = lowlevel.Data(ll_sca, d)

    r_avx = lowlevel.execute_tile(ll_avx, cp_avx, data_avx, 0, nthreads=1, flags=1)
    r_sca = lowlevel.execute_tile(ll_sca, cp_sca, data_sca, 0, nthreads=1, flags=1)

    assert r_avx["conformance"]["evaluated"] == r_sca["conformance"]["evaluated"]
    assert r_avx["conformance"]["survivors"] == r_sca["conformance"]["survivors"]
    assert len(r_avx["candidates"]["stat"]) > 0
    for k in ("f", "fd", "fdd"):
        np.testing.assert_allclose(r_avx["candidates"][k], r_sca["candidates"][k], rtol=0, atol=1e-12)
    np.testing.assert_allclose(r_avx["candidates"]["stat"], r_sca["candidates"]["stat"], rtol=1e-5, atol=1e-4)


# ---- 5. Direct C vn_spectra_build no-clamping grid check -------------------------------------------------------

@pytest.mark.parametrize("n_col_fd", [2, 4, 11])
def test_col_shift_grid_no_clamping_c(n_col_fd):
    lib = TS._load_lib("libvernier.so")
    n_seg = 12
    T_seg = 1024.0
    dt = 1.0
    n_samp = int(n_seg * T_seg / dt)
    rng_np = np.random.default_rng(5)
    z = (rng_np.standard_normal((2, 2, n_samp)) + 1j * rng_np.standard_normal((2, 2, n_samp))).astype(np.complex64)
    w = np.ones((2, 2, n_samp), dtype=np.float32)
    bs, _bufs = TS._make_bs_arrays(z, weight=w, t0_gps=1e9, dt=dt, f_het=100.0,
                                   ref_time_gps=1e9 + 0.5 * n_seg * T_seg)
    fd_lo, fd_hi = -3.0e-7, 1.0e-7
    tile = TS._VnTileGeom()
    tile.f[0], tile.f[1] = 100.0 - 0.1, 100.0 + 0.1
    tile.fd[0], tile.fd[1] = fd_lo, fd_hi
    tile.fdd[0], tile.fdd[1] = 0.0, 0.0
    tile.f_c, tile.fd_c, tile.fdd_c = 100.0, 0.5 * (fd_lo + fd_hi), 0.0
    tile.band_hz = 0.2

    sp = TS._VnSpectraSpec()
    sp.kind = TS.VN_SPEC_FSTAT_SEG
    sp.emit = TS.VN_EMIT_POWER
    sp.T_seg = T_seg
    sp.n_seg = n_seg
    sp.segments.kind = TS.VN_SEGSEL_ALL
    sp.segments.count = n_seg
    sp.P = 2
    sp.n_col_fd = n_col_fd
    sp.n_col_fdd = 1
    sp.pad_bins = 2
    sp.col_shift = TS.VN_SHIFT_PER_SEGMENT

    rng = TS._VnRngStream()
    rng.key[0], rng.key[1] = 12345, 67890
    rng.ctr2 = 0
    rng.ctr3 = (TS.VN_RNG_SUBBIN_SHIFT << 8)
    out = TS._VnSegspectra()
    a_ptr = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(a_ptr)) == 0
    try:
        rc = lib.vn_spectra(ctypes.byref(sp), ctypes.byref(bs), ctypes.byref(tile),
                            ctypes.byref(rng), a_ptr, ctypes.byref(out), None)
        assert rc == 0
        W = fd_hi - fd_lo
        dfd_exp = W / (n_col_fd - 1)
        assert out.col_dfd == pytest.approx(dfd_exp, rel=1e-14)
        col_fd = np.ctypeslib.as_array(ctypes.cast(out.col_fd, ctypes.POINTER(ctypes.c_double)), shape=(n_col_fd,))
        col_u = np.ctypeslib.as_array(ctypes.cast(out.col_fd_u, ctypes.POINTER(ctypes.c_double)), shape=(n_seg,))
        rel_lo = fd_lo - tile.fd_c
        for i in range(n_col_fd):
            assert col_fd[i] == pytest.approx(rel_lo + i * dfd_exp, abs=1e-22)
        assert np.all(col_u >= -0.5) and np.all(col_u < 0.5)
        assert np.std(col_u) > 0.05  # genuinely distinct per-segment shifts

        # Verify zero clamping across [rel_lo, rel_hi] including exact endpoints
        rel_hi = fd_hi - tile.fd_c
        test_fds = np.linspace(rel_lo, rel_hi, 501)
        for s in range(n_seg):
            fd0_s = col_fd[0] + col_u[s] * out.col_dfd
            idx = np.floor((test_fds - fd0_s) / out.col_dfd + 0.5).astype(np.int64)
            assert int(idx.min()) >= 0 and int(idx.max()) <= n_col_fd - 1, f"clamped at s={s}"
            eta = (test_fds - (fd0_s + idx * out.col_dfd)) / out.col_dfd
            assert float(np.max(np.abs(eta))) <= 0.5 + 1e-12
    finally:
        lib.vn_arena_destroy(a_ptr)


# ---- 6. Real C executor noiseless CW signal injection recovery -------------------------------------------------

def test_col_shift_signal_injection_recovery(monkeypatch):
    """Noiseless CW injection through real C executor (vn_prep_bandseries + fstat_seg + incoh_direct):
    verifies interior worst-case SNR recovery and zero edge clamping under col_shift='per_segment'."""
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    ll = lowlevel.load()

    n_seg = 24
    T_seg = 3600.0
    T_read = n_seg * T_seg
    n_col_fd = 9
    y_unshifted = 2.6
    dfd_unshifted = y_unshifted / (T_seg * T_seg)
    fd_span = n_col_fd * dfd_unshifted
    f0 = 200.0
    df_tile = 0.01
    t0 = bp.GPS0
    ref_time = t0 + 0.5 * T_read

    def _plan_1stage(col_shift, seed):
        return {
            "schema": "vernier-plan/1", "meta": {"name": "col_shift_inj"},
            "box": {"sky": {"ra": 1.0, "dec": 0.5}, "ref_time_gps": ref_time,
                    "f": [f0, f0 + df_tile],
                    "fd": {"rule": "range", "lo": -0.5 * fd_span, "hi": 0.5 * fd_span},
                    "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
            "data": {"detectors": ["H1", "L1"], "window_gps": [t0, t0 + T_read],
                     "T_read": T_read, "T_sft": T_SFT, "noise": "known"},
            "prep": {"resampler": {"kind": "wls"}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                     "merge_detectors": False, "tile": {"df_hz": df_tile, "dfd": fd_span}},
            "spectra": [{"id": "c", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
                         "segments": {"select": "all", "count": n_seg}, "P": 4,
                         "cols": {"fd": n_col_fd, "fdd": 1}, "pad_bins": 4,
                         "subbin_shift": "none", "col_shift": col_shift}],
            "stages": [{"k": 0, "T": T_seg, "L": T_read, "N": n_seg, "spectra": "c",
                        "combine": {"kind": "INCOH_DIRECT", "variant": "auto"},
                        "bank": {"kind": "fftgrid",
                                 "step": [1.0 / (4.0 * T_seg), 0.25 / (T_seg * T_read), 0.0]},
                        "select": {"kind": "union_final", "alpha": 0.01, "dof": 4 * n_seg, "x": 1.0,
                                   "cap": {"per_tile": 65536, "overflow": "declare"}}}],
            "rng": {"seed": seed, "generator": "philox4x32-10"},
        }

    p0 = _plan_1stage("none", 1)
    cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p0))
    g = cp0.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * T_SFT)) - 2
    nb = int(math.ceil((hi - lo) * T_SFT)) + 5
    n_sft = int(round(T_read / T_SFT)) + 2
    t_all = t0 - T_SFT + T_SFT * np.arange(n_sft)

    # Zero Roemer delay + orthogonal constant antenna (H1: a=1,b=0; L1: a=0,b=1 -> A=B=1, C=0, D=1!)
    dt_tab = 60.0
    n_tab = int(math.ceil((T_read + 6 * T_SFT) / dt_tab)) + 8
    t_tab0 = t0 - 3 * T_SFT - 4 * dt_tab
    zeros = np.zeros(n_tab, dtype=np.float64)
    ones = np.ones(n_tab, dtype=np.float64)
    timing_dicts = [
        {"t0_gps": t_tab0, "dt": dt_tab, "delay": zeros, "ddelay": zeros, "a": ones, "b": zeros},
        {"t0_gps": t_tab0, "dt": dt_tab, "delay": zeros, "ddelay": zeros, "a": zeros, "b": ones},
    ]
    timing_objs = {
        "H1": TimingTable(detector="H1", alpha=1.0, delta=0.5,
                          t0_gps=t_tab0, dt=dt_tab, delay=zeros, ddelay=zeros, a=ones, b=zeros),
        "L1": TimingTable(detector="L1", alpha=1.0, delta=0.5,
                          t0_gps=t_tab0, dt=dt_tab, delay=zeros, ddelay=zeros, a=zeros, b=ones),
    }

    f_sig = f0 + 0.5 * df_tile  # exact bin center inside tile

    def _peak_stat(fd_sig, col_shift, seed):
        inj = [{"f": f_sig, "fd": fd_sig, "fdd": 0.0, "h0": 0.05, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]
        arrs = []
        for det in ("H1", "L1"):
            sig = sftinject.signal_sft_bins(t_all, T_SFT, k0, nb, timing_objs[det], inj, ref_time)
            arrs.append({"detector": det, "T_sft": T_SFT, "k0": k0, "t_start": t_all,
                         "bins": sig.astype(np.complex64), "sqrt_sn": None})
        data = lowlevel.Data(ll, {"source": "arrays", "arrays": arrs, "timing": timing_dicts,
                                  "noise": "known", "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"]})
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(_plan_1stage(col_shift, seed)))
        res = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
        st = res["candidates"]["stat"]
        assert len(st) > 0
        return float(np.max(st))

    # Reference at exact center column (fd = 0 = col_fd[4] of n_col_fd=9 unshifted)
    S_ref = _peak_stat(0.0, "none", 1)
    assert S_ref > 100.0

    # 1. Worst-case interior midpoint between unshifted col 3 (-dfd) and col 4 (0): fd_mid = -0.5 * dfd_unshifted
    fd_mid = -0.5 * dfd_unshifted
    R_none_mid = _peak_stat(fd_mid, "none", 1) / S_ref

    # Average col_shift='per_segment' over 12 seeds at interior worst-case and tile edge
    seeds = list(range(101, 113))
    R_col_mid = [(_peak_stat(fd_mid, "per_segment", sd) / S_ref) for sd in seeds]
    # 2. Exact tile edge fd_lo = -0.5 * fd_span (tests zero boundary clamping!)
    fd_edge = -0.5 * fd_span
    R_col_edge = [(_peak_stat(fd_edge, "per_segment", sd) / S_ref) for sd in seeds]

    # For n_col_fd=9, unshifted worst-case mismatch is c^2 ~ 9.3% (R_none_mid ~ 0.90-0.91);
    # col_shift averages eta^2 -> E[eta^2]=1/12 (expected mean R ~ 0.96) at BOTH interior AND edge!
    assert R_none_mid < 0.93, f"Expected noticeable unshifted midpoint mismatch, got {R_none_mid:.4f}"
    assert float(np.mean(R_col_mid)) > R_none_mid + 0.03, (
        f"col_shift failed to beat unshifted worst-case: {np.mean(R_col_mid):.4f} vs {R_none_mid:.4f}"
    )
    assert float(np.mean(R_col_edge)) > R_none_mid + 0.03, (
        f"Edge clamping detected: R_col_edge mean={np.mean(R_col_edge):.4f} vs R_none_mid={R_none_mid:.4f}"
    )


# ---- 7. GPU backend: col_shift runs on CUDA kernels and matches CPU --------------------------------------------

@pytest.mark.parametrize("col_shift,fine_col_shift", [("per_segment", "none"), ("per_segment", "per_segment"),
                                                      ("none", "none")])
def test_col_shift_gpu_backend_matches_cpu(col_shift, fine_col_shift, monkeypatch):
    """CUDA fstat_seg, INCOH_DIRECT, and COH_SEGCOMB support per-segment col_shift: the plan is GPU-eligible,
    runs on the GPU path, and matches CPU per-stage template/survivor counts and candidates within fp32 tolerance."""
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    p = _multistage_fstat_plan(col_shift=col_shift, fine_col_shift=fine_col_shift, subbin_shift="per_segment")
    cp, data, _ = _make_noise_data(ll, p, seed=19)
    assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1
    r_cpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend=0)
    r_gpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend=3)  # VN_BACKEND_GPU
    for k, (sc, sg) in enumerate(zip(r_cpu["counters"]["stages"], r_gpu["counters"]["stages"])):
        for u in ("template", "survivor"):
            assert sc["units"].get(u) == sg["units"].get(u), f"stage {k} {u}: cpu {sc['units'].get(u)} gpu {sg['units'].get(u)}"
    cc, cg = r_cpu["candidates"], r_gpu["candidates"]
    assert len(cc["stat"]) == len(cg["stat"])
    oc = np.lexsort((cc["fd"], cc["f"]))
    og = np.lexsort((cg["fd"], cg["f"]))
    for k in ("f", "fd", "fdd"):  # GPU child generation: last-ulp double rounding in fd
        np.testing.assert_allclose(cc[k][oc], cg[k][og], rtol=1e-12, atol=1e-20)
    np.testing.assert_allclose(cc["stat"][oc], cg["stat"][og], rtol=1e-3)


@pytest.mark.parametrize("variant,G,P", [("rec", 2, 2), ("rec", 4, 2), ("d4", 2, 1)])
def test_col_shift_gpu_coh_segcomb_variants(variant, G, P, monkeypatch):
    """Exercise GPU COH_SEGCOMB with col_shift across rec (G=2, G=4) and d4 (P=1) with nonzero fdd."""
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    p = _multistage_fstat_plan(col_shift="per_segment", fine_col_shift="per_segment",
                               subbin_shift="per_segment", n_col_fd=5, seed=313)
    p["spectra"][1]["P"] = P
    p["stages"][2]["combine"]["variant"] = variant
    p["stages"][2]["combine"]["G"] = G
    p["stages"][2]["N"] = 8 // G
    p["stages"][2]["T"] = G * 3600.0
    p["stages"][2]["select"]["dof"] = 4 * (8 // G)
    p["stages"][2]["select"]["x"] = float(stats.chi2.isf(0.05, 4 * (8 // G)))
    cp, data, _ = _make_noise_data(ll, p, seed=31)
    assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1
    r_cpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend=0)
    r_gpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend=3)
    cc, cg = r_cpu["candidates"], r_gpu["candidates"]
    assert len(cc["stat"]) > 0 and len(cg["stat"]) > 0
    x2 = p["stages"][2]["select"]["x"]
    mc = {(round(float(f), 9), round(float(fd), 15)): float(st)
          for f, fd, st in zip(cc["f"], cc["fd"], cc["stat"])}
    mg = {(round(float(f), 9), round(float(fd), 15)): float(st)
          for f, fd, st in zip(cg["f"], cg["fd"], cg["stat"])}
    both = set(mc) & set(mg)
    assert len(both) >= 0.99 * max(len(mc), len(mg))
    for k in both:
        assert mc[k] == pytest.approx(mg[k], rel=1e-3, abs=1e-3)
    for k in (set(mc) - both):
        assert abs(mc[k] - x2) < 1e-2 * x2
    for k in (set(mg) - both):
        assert abs(mg[k] - x2) < 1e-2 * x2
