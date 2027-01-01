# SPDX-License-Identifier: GPL-3.0-or-later
"""SFT-level injection (vernier.sftinject) and the opt-in mask noise fill (plan key prep.mask_fill;
formerly the VERNIER_MASK_FILL switch)."""
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, ephem, lowlevel, plan as planmod, sftinject

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "tests" / "t0" / "plans" / "t0_fstat_seg_C.plan.json"
TIMING = ROOT / "tests" / "unit" / "data" / "t0_timing.npz"
T0_START, T_SFT, K0, NB = 1368975618.0, 1800.0, int(round(199.9 * 1800)), 540
INJ = dict(f=200.050001446759, fd=-2e-10, fdd=0.0, h0=0.2, cosi=0.3, psi=0.4, phi0=1.0)
REF = 1369018818.0
_EXTRA = """
void vn_x_inject_bandseries_host(vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                 const vn_x_injection *inj, int32_t n_inj, int nthr);
"""
_ABI = {}


def _ll():
    if "ll" not in _ABI:
        from cffi import FFI
        cdef, consts = lowlevel.make_cdef()
        ffi = FFI()
        ffi.cdef(cdef)
        ffi.cdef(_EXTRA)
        path = lowlevel.library_path()
        _ABI["ll"] = lowlevel.LowLevel(ffi, ffi.dlopen(str(path)), path, "abi", consts)
    return _ABI["ll"]


def _timings():
    p = json.loads(PLAN.read_text())
    tabs = ephem.load(str(TIMING))
    return {d: ephem.find(tabs, d, p["box"]["sky"]["ra"], p["box"]["sky"]["dec"]) for d in ("H1", "L1")}


def _arrays(noise_seed=None):
    rng = np.random.default_rng(noise_seed) if noise_seed is not None else None
    out = {}
    for d in ("H1", "L1"):
        ts = T0_START + T_SFT * np.arange(48)
        if rng is None:
            X = np.zeros((48, NB), np.complex64)
        else:
            X = ((rng.standard_normal((48, NB)) + 1j * rng.standard_normal((48, NB))) * np.sqrt(T_SFT / 4)).astype(np.complex64)
        out[d] = dict(t_start=ts, bins=X, T_sft=T_SFT, k0=K0)
    return out


def _data(ll, arrays, tim, masks=(), noise="known"):
    dets = list(arrays)
    return lowlevel.Data(ll, {
        "source": "arrays", "noise": noise, "sqrt_sn_known": [1.0, 1.0],
        "arrays": [dict(detector=d, **{k: arrays[d][k] for k in ("t_start", "bins", "T_sft", "k0")}) for d in dets],
        "timing": [dict(t0_gps=tim[d].t0_gps, dt=tim[d].dt, delay=tim[d].delay, ddelay=tim[d].ddelay, a=tim[d].a,
                        b=tim[d].b) for d in dets],
        "masks": [dict(det=m[0], f_lo=m[1], f_hi=m[2]) for m in masks]})


def _bandseries(ll, plan, data, inj=None):
    ffi, lib = ll.ffi, ll.lib
    geom = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(plan.ptr, data.ptr, 0, geom), "vn_plan_tile")
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "vn_arena_create")
    arena = ffi.gc(ar[0], lib.vn_arena_destroy)
    bs = ffi.new("vn_bandseries *")
    ll.check(lib.vn_prep_bandseries(data.ptr, ffi.new("vn_prep_spec *", plan.prep()), ffi.new("vn_box *", plan.box()),
                                    geom, arena, bs, ffi.NULL), "vn_prep_bandseries")
    if inj is not None:
        a = ffi.new("vn_x_injection[]", 1)
        for k in ("f", "fd", "fdd", "h0", "cosi", "psi", "phi0"):
            setattr(a[0], k, float(inj[k]))
        lib.vn_x_inject_bandseries_host(bs, plan.ptr, geom, a, 1, 1)
    b = bs[0]
    n, st, nrow = b.n_samp, b.stride, b.n_det * b.n_chan
    re = np.frombuffer(ffi.buffer(b.re, 4 * nrow * st), np.float32).reshape(nrow, st)[:, :n].astype(float)
    im = np.frombuffer(ffi.buffer(b.im, 4 * nrow * st), np.float32).reshape(nrow, st)[:, :n].astype(float)
    return re + 1j * im


def _track_centre(tim):
    t = T0_START + T_SFT * (np.arange(48) + 0.5)
    return float(np.mean([INJ["f"] * (1.0 + ephem.evaluate(tim[d], t)[1]) for d in ("H1", "L1")]))


@pytest.mark.external_data
@pytest.mark.skipif(not (accept.T0_DIR / "inj.json").exists(), reason="benchmark/T0 not found")
def test_signal_bins_match_lalpulsar_makefakedata():
    T0 = accept.T0_DIR
    q = json.loads((T0 / "inj.json").read_text())["injections"]["loudC"]
    zs, zn = np.load(T0 / "data" / "s0_loudC.npz"), np.load(T0 / "data" / "s0_noise.npz")
    T = 1.0 / float(zs["df"])
    k0 = int(round(float(zs["f0"]) * T))
    tabs = ephem.load(str(accept.T0_TIMING))
    for d in ("H1", "L1"):
        lal = zs[f"X_{d}"].astype(np.complex128) - zn[f"X_{d}"].astype(np.complex128)
        ours = sftinject.signal_sft_bins(zs[f"ts_{d}"].astype(float), T, k0, lal.shape[1],
                                         ephem.find(tabs, d, q["Alpha"], q["Delta"]),
                                         [dict(f=q["Freq"], fd=q["f1dot"], fdd=q["f2dot"], h0=q["h0"], cosi=q["cosi"],
                                               psi=q["psi"], phi0=q["phi0"])], q["refTime"])
        assert abs(np.vdot(ours, ours).real / np.vdot(lal, lal).real - 1.0) < 3e-3
        assert abs(np.vdot(lal, ours)) / np.sqrt(np.vdot(lal, lal).real * np.vdot(ours, ours).real) > 0.999


def test_fast_injector_matches_full_generator():
    tim = _timings()
    arr = _arrays()
    S = sftinject.SFTInjector(arr, tim, REF, half=200, N=512)
    for d in ("H1", "L1"):
        full = sftinject.signal_sft_bins(arr[d]["t_start"], T_SFT, K0, NB, tim[d], [INJ], REF)
        fast = S.signal(d, [INJ])
        assert abs(np.vdot(fast, fast).real / np.vdot(full, full).real - 1.0) < 3e-3   # dropped sinc^2 tails ~1e-3
        assert abs(np.vdot(full, fast)) / np.sqrt(np.vdot(full, full).real * np.vdot(fast, fast).real) > 0.998


def test_injector_inject_equals_bins_plus_signal():
    tim = _timings()
    arr = _arrays(5)
    S = sftinject.SFTInjector(arr, tim, REF, half=200, N=512)
    injs = [INJ, dict(INJ, f=INJ["f"] + 0.01, phi0=2.0, h0=0.1)]
    out = S.inject(injs)
    for d in ("H1", "L1"):
        ref = (arr[d]["bins"].astype(np.complex128) + S.signal(d, injs)).astype(np.complex64)
        assert np.allclose(out[d]["bins"], ref, rtol=0, atol=1e-5 * float(np.abs(ref).max()))
        assert out[d]["bins"].dtype == np.complex64 and not np.shares_memory(out[d]["bins"], arr[d]["bins"])


def test_sft_injection_agrees_with_w2_unmasked_and_removes_masked_signal():
    """Known noise, no mask: the SFT-level injection through prep and the W2 band-series injection agree (coherent
    SNR^2 ratio 0.989 measured; prep resampler fidelity). With a +-1 bin mask on the detector-frame track the real
    signal is gone (SNR^2 ratio < 0.02) while W2 still injects all of it (the defect of the earlier injector)."""
    ll, tim = _ll(), _timings()
    plan = lowlevel.Plan(ll, planmod.canonical_bytes(json.loads(PLAN.read_text())))
    z0 = _arrays()
    z1 = sftinject.inject_arrays(z0, tim, [INJ], REF)
    fc = _track_centre(tim)

    def proj2(masks):
        a = _bandseries(ll, plan, _data(ll, z0, tim, masks), INJ)
        b = _bandseries(ll, plan, _data(ll, z1, tim, masks))
        return (np.vdot(a, b).real / np.vdot(a, a).real) ** 2

    assert 0.975 < proj2(()) < 1.005
    assert proj2([(X, fc - 1 / T_SFT, fc + 1 / T_SFT) for X in (0, 1)]) < 0.02


def _fill_plan(ll, fill=None, rng_seed=0):
    p = json.loads(PLAN.read_text())
    if fill is not None:
        p["prep"]["mask_fill"] = fill
    p["rng"]["seed"] = rng_seed
    return lowlevel.Plan(ll, planmod.canonical_bytes(p))


def _fill_stats(fill, seed):
    ll, tim = lowlevel.load(), _timings()
    plan = _fill_plan(ll, fill, 100 + seed)
    fc = _track_centre(tim)
    d = _data(ll, _arrays(seed), tim, [(X, fc - 3 / T_SFT, fc + 3 / T_SFT) for X in (0, 1)])
    o = lowlevel.execute_tile(ll, plan, d, 0, nthreads=1, flags=1, backend=0)
    f = np.asarray(o["candidates"]["f"], float)
    s = np.asarray(o["candidates"]["stat"], float)
    lo, hi = INJ["f"] - 2.0 / T_SFT, INJ["f"] + 2.0 / T_SFT
    m = (f >= lo) & (f <= hi)
    return [float(s[m].mean()), float(s[~m].mean()), int(m.sum())]


@pytest.mark.timeout(240)
def test_mask_fill_noise_restores_unit_normalisation():
    """Templates of the masked frequencies: zero fill (default) has mean 2F << 4; prep.mask_fill = "noise" gives the
    calibrated E[2F] = 4 (within the scatter of 6 realisations); templates away from the mask are unaffected."""
    zero = [_fill_stats(None, s) for s in range(6)]
    fill = [_fill_stats("noise", s) for s in range(6)]
    zin, fin = np.mean([z[0] for z in zero]), np.mean([z[0] for z in fill])
    assert zin < 1.5
    assert 3.3 < fin < 4.7
    assert abs(np.mean([z[1] for z in zero]) - np.mean([z[1] for z in fill])) < 0.3


def test_mask_fill_default_is_zero_fill():
    """Without prep.mask_fill the masked prep is the zero fill ("zero" == absent key, bit-identical, independent of
    rng.seed); "noise" changes it, deterministically per rng.seed."""
    ll, tim = _ll(), _timings()
    fc = _track_centre(tim)
    masks = [(X, fc - 3 / T_SFT, fc + 3 / T_SFT) for X in (0, 1)]
    d = _data(ll, _arrays(3), tim, masks)
    a = _bandseries(ll, _fill_plan(ll), d)
    assert np.array_equal(a, _bandseries(ll, _fill_plan(ll, "zero", 5), d))
    n1 = _bandseries(ll, _fill_plan(ll, "noise", 1), d)
    assert not np.array_equal(a, n1)
    assert np.array_equal(n1, _bandseries(ll, _fill_plan(ll, "noise", 1), d))
    assert not np.array_equal(n1, _bandseries(ll, _fill_plan(ll, "noise", 2), d))
