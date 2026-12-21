# SPDX-License-Identifier: GPL-3.0-or-later
"""Prep tests on the Tier-0 data (benchmark/T0; skipped when absent) and the timing tables.

- SFT v3 reader = the npz bins of the same data set (bit-identical), CRC-64 ok; file- and array-based data give
  bit-identical band series; layout hash C = Python twin.
- coherent 2F from the band series (FFT of a~ z, b~ z, A, B, C from the weights) against LAL CFSv2 (ref/twoF_*.npz):
  T0 check 2 (peak bin identical, peak 2F within 2 %) on the loud injections, noise 2F correlation >= 0.99.
- band series against LAL's (ref/bandseries_s0.npz, XLALExtractResampledTimeseries) in the grid band: < 6 % rms.
  LAL interpolates an un-oversampled detector series with a 17-tap Hamming sinc; the difference sits at SFT seams
  (away from seams our resampler equals an fp64 64-tap reference to < 5e-5, measured 1e-5).
- scalar = AVX2 within 5e-5; in-band noise level 1 (convention: two-sided PSD dt); running-median floors; line masks.
- timing: C evaluation = python twin (1e-12 s); vs LAL < 1 us when lalpulsar is importable.
"""
import ctypes as C
import os
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _prep_lib as L  # noqa: E402
from vernier import ephem  # noqa: E402

pytestmark = [
    pytest.mark.external_data,
    pytest.mark.skipif(not L.t0_available(), reason="benchmark/T0 data not available"),
]
DT = 5.2734375            # LAL's band-series step on T0 (2 d / 32768)
FH = 200.05


@pytest.fixture(scope="module")
def lib():
    return L.load()


@pytest.fixture(scope="module")
def tabs():
    return ephem.load(L.FIXTURE)


def t0_data(lib, tabs, sky, kind, seed=0, dets=("H1", "L1"), **kw):
    D = np.load(L.T0DIR / "data" / f"s{seed}_{kind}.npz")
    s = L.t0_inj()["sky"][sky]
    arr = [(d, D["X_" + d], D["ts_" + d].astype(float), float(D["f0"]), 1800.0) for d in dets]
    tb = [ephem.find(tabs, d, s["Alpha"], s["Delta"]) for d in dets]
    data = L.Data(lib, arr, tb, **kw)
    assert data.status == 0
    return data


def run(lib, data, **kw):
    st, r, cn = L.prep(lib, data, FH, 1 / DT / 1.25, L.t0_grid()["refTime"], **kw)
    assert st == 0, st
    return r, cn


def twoF(r):
    g = L.t0_grid()
    NF = 32768
    tref = g["refTime"]
    n = r["n"]
    t = r["t0"] + DT * np.arange(n) - tref
    m0 = int(round((r["t0"] - tref) / DT))
    xa = [r["w"][X, 0] * r["z"][X, 0] for X in range(r["n_det"])]
    xb = [r["w"][X, 1] * r["z"][X, 0] for X in range(r["n_det"])]
    w = r["w"].astype(float)
    A, B, Cc = (w[:, 0] ** 2).sum(), (w[:, 1] ** 2).sum(), (w[:, 0] * w[:, 1]).sum()
    k = np.arange(g["nF"]) - int(round((FH - g["Freq"]) / g["dFreq"]))
    out = np.zeros((g["nF"], g["nFd"]))
    for i in range(g["nFd"]):
        ch = np.exp(-1j * np.pi * (g["f1dot"] + i * g["df1dot"]) * t ** 2)
        ph = np.exp(-2j * np.pi * k / NF * m0)
        Fa = sum(np.fft.fft(x.astype(complex) * ch, NF) for x in xa)[k % NF] * ph
        Fb = sum(np.fft.fft(x.astype(complex) * ch, NF) for x in xb)[k % NF] * ph
        out[:, i] = 2.0 / (A * B - Cc * Cc) * (B * abs(Fa) ** 2 + A * abs(Fb) ** 2 - 2 * Cc * np.real(Fa * np.conj(Fb)))
    return out


# ---------------------------------------------------------------------------------------------------------------------
def test_sft_reader_equals_npz(lib, tmp_path):
    D = np.load(L.T0DIR / "data" / "s0_loudC.npz")
    files = sorted(str(p) for p in (L.T0DIR / "data" / "sft" / "s0_loudC").glob("*.sft"))
    assert len(files) == 2
    for p in files:
        assert lib.vn__sft_check_crc(p.encode(), 0) == 0
    paths = (C.c_char_p * 2)(*[p.encode() for p in files])
    ar = C.c_void_p()
    lib.vn_arena_create(0, C.byref(ar))
    for det in ("H1", "L1"):
        rr = L.SftReadResult()
        cnt = L.Counters()
        f0 = float(D["f0"])
        st = lib.vn_sft_read(paths, 2, det.encode(), f0 + 10 / 1800, f0 + 509 / 1800, ar, C.byref(rr), C.byref(cnt))
        assert st == 0
        b = rr.block
        assert b.n_sft == 36 and b.n_bins == 500 and b.k0 == int(round(f0 * 1800)) + 10
        bins = np.ctypeslib.as_array(C.cast(b.bins, C.POINTER(C.c_float)), shape=(36 * 500 * 2,))
        bins = bins.view(np.complex64).reshape(36, 500)
        assert np.array_equal(bins, D["X_" + det][:, 10:510])
        ts = np.ctypeslib.as_array(b.t_start, shape=(36,))
        assert np.array_equal(ts, D["ts_" + det].astype(float))
        assert len(rr.path_sha256) == 64 and cnt.u[1] == 36 * 500
    lib.vn_arena_destroy(ar)


def test_files_equal_arrays_and_layout_hash(lib, tabs):
    s = L.t0_inj()["sky"]["C"]
    files = sorted(str(p) for p in (L.T0DIR / "data" / "sft" / "s0_loudC").glob("*.sft"))
    tb = [ephem.find(tabs, d, s["Alpha"], s["Delta"]) for d in ("H1", "L1")]
    df = L.Data(lib, None, tb, paths=files, names=["H1", "L1"])
    assert df.status == 0
    da = t0_data(lib, tabs, "C", "loudC")
    rf, _ = run(lib, df)
    ra, _ = run(lib, da)
    assert np.array_equal(rf["z"], ra["z"]) and np.array_equal(rf["w"], ra["w"])
    D = np.load(L.T0DIR / "data" / "s0_loudC.npz")
    py = ephem.data_layout_sha256([dict(name=d, T_sft=1800.0, t_start=D["ts_" + d], sqrt_sn_known=1.0)
                                   for d in ("H1", "L1")])
    assert df.layout_sha256() == da.layout_sha256() == py
    df.close()
    da.close()


@pytest.mark.parametrize("sky,kind", [("C", "loudC"), ("V", "loudV")])
def test_twoF_against_lal(lib, tabs, sky, kind):
    ref = np.load(L.T0DIR / "ref" / f"twoF_{sky}.npz")
    g = L.t0_grid()
    bw = g["FreqBand"]
    for seed in (0, 1, 2):
        d = t0_data(lib, tabs, sky, kind, seed)
        st, r, _ = L.prep(lib, d, FH, bw, g["refTime"], fs_over_band=1 / DT / bw)
        assert st == 0, st
        d.close()
        o = twoF(r)
        R = ref[f"{kind}_s{seed}"]
        ip = np.unravel_index(np.argmax(R), R.shape)
        assert np.unravel_index(np.argmax(o), o.shape) == ip
        assert abs(o[ip] / R[ip] - 1) < 0.02, (seed, o[ip], R[ip])
    d = t0_data(lib, tabs, sky, "noise", 0)
    st, r, _ = L.prep(lib, d, FH, bw, g["refTime"], fs_over_band=1 / DT / bw)
    assert st == 0, st
    d.close()
    o = twoF(r)
    R = ref["noise_s0"]
    assert np.corrcoef(o.ravel(), R.ravel())[0, 1] > 0.99
    assert abs(o.mean() / R.mean() - 1) < 0.02


def band_rel(ours, lal, dt):
    g = L.t0_grid()
    n = ours.size
    f = FH + np.fft.fftfreq(2 * n, dt)
    keep = (f >= g["Freq"]) & (f <= g["Freq"] + g["FreqBand"])
    A, B = np.fft.fft(ours, 2 * n)[keep], np.fft.fft(lal, 2 * n)[keep]
    c = np.vdot(A, B) / np.vdot(A, A)
    return np.sqrt(np.mean(abs(c * A - B) ** 2) / np.mean(abs(B) ** 2)), c


def test_bandseries_against_lal(lib, tabs):
    BS = np.load(L.T0DIR / "ref" / "bandseries_s0.npz")
    for sky, kind in (("C", "noise"), ("V", "loudV")):
        for X, det in enumerate(("H1", "L1")):
            d = t0_data(lib, tabs, sky, kind, dets=(det,))
            ep = float(BS[f"{sky}_{kind}_epoch_{X}"])
            n = BS[f"{sky}_{kind}_Fa_{X}_{det}"].size
            r, _ = run(lib, d, opts=L.PrepOpts(L.OPT_LAL | L.OPT_T0 | L.OPT_N, ep, n))
            d.close()
            nyq = np.exp(1j * np.pi * np.arange(n))     # LAL centres the band on the Nyquist bin
            for ch, nm in ((0, "a"), (1, "b")):
                lal = BS[f"{sky}_{kind}_F{nm}_{X}_{det}"].astype(complex) * nyq
                rel, c = band_rel((r["w"][0, ch] * r["z"][0, 0]).astype(complex), lal, DT)
                assert rel < 0.06, (sky, kind, det, nm, rel)
                assert abs(abs(c) / 0.01022 - 1) < 0.01   # fixed normalisation ratio LAL / ours


def test_resampler_against_fp64_reference(lib, tabs):
    d = t0_data(lib, tabs, "C", "noise", dets=("H1",))
    tab = ephem.find(tabs, "H1", *[L.t0_inj()["sky"]["C"][k] for k in ("Alpha", "Delta")])
    ts = np.load(L.T0DIR / "data" / "s0_noise.npz")["ts_H1"].astype(float)
    for taps in (12, 16):
        rw, _ = run(lib, d, taps=taps)
        rr, _ = run(lib, d, taps=taps, resampler=1)
        tau = rw["t0"] + DT * np.arange(rw["n"])
        dl = ephem.evaluate(tab, ts)[0]
        far = np.ones(rw["n"], bool)
        for a in range(ts.size):
            for e in (ts[a] + dl[a], ts[a] + 1800 + dl[a]):
                far &= np.abs(tau - e) > 40 * DT
        zr = rr["z"][0, 0]
        far &= abs(zr) > 0
        dz = rw["z"][0, 0][far] - zr[far]
        rel = np.sqrt(np.mean(abs(dz) ** 2) / np.mean(abs(zr[far]) ** 2))
        assert rel < 5e-5, (taps, rel)
    d.close()


def test_scalar_equals_avx2(lib, tabs):
    env_lib = os.environ.get("VERNIER_LIB")
    p = (Path(env_lib).parent / "libvernier_scalar.so") if env_lib else (L.ROOT / "build" / "libvernier_scalar.so")
    if not p.exists():
        pytest.skip("scalar library not built")
    ls = L.load(str(p))
    da, ds = t0_data(lib, tabs, "V", "loudV"), t0_data(ls, tabs, "V", "loudV")
    for merge in (0, 1):
        ra, _ = run(lib, da, merge=merge)
        rs, _ = run(ls, ds, merge=merge)
        rms = np.sqrt(np.mean(abs(ra["z"]) ** 2))
        assert np.max(abs(ra["z"] - rs["z"])) / rms < 5e-5
        assert np.max(abs(ra["w"] - rs["w"])) < 1e-6
        assert np.array_equal(ra["valid"], rs["valid"])
    da.close()
    ds.close()


def test_noise_level_and_counters(lib, tabs):
    lev = []
    for seed in range(4):
        d = t0_data(lib, tabs, "C", "noise", seed)
        r, cn = run(lib, d)
        d.close()
        for X in range(2):
            z, v = r["z"][X, 0].astype(complex), r["valid"][X]
            F = np.fft.fft(z * v)
            f = np.fft.fftfreq(r["n"], DT)
            lev.append(np.mean(abs(F[abs(f) < 0.06]) ** 2) / v.sum())
        assert cn["dechirp_sample"] == 2 * r["n"] and cn["pass_sample"] == 2 * round(r["n"] / 1.25)
        assert cn["sft_bin_read"] > 0 and cn["series_in"] > 0 and cn["resample_out"] == 2 * r["n"]
        assert np.all(r["w"][~r["valid"][:, None, :].repeat(2, 1)] == 0)
    assert abs(np.mean(lev) - 1) < 0.02, np.mean(lev)


def test_running_median_and_line_mask(lib, tabs):
    dk = t0_data(lib, tabs, "C", "loudC")
    rk, _ = run(lib, dk)
    dm = t0_data(lib, tabs, "C", "loudC", noise=1)
    rm, _ = run(lib, dm, noise=1, median_bins=101)
    wk, wm = rk["w"][:, 0][rk["valid"]], rm["w"][:, 0][rm["valid"]]
    # estimated floors: weights within 10 % of the known-floor ones, series nearly identical
    assert np.median(abs(wm / wk - 1)) < 0.1
    c = np.vdot(rk["z"].ravel(), rm["z"].ravel()) / np.vdot(rk["z"].ravel(), rk["z"].ravel())
    assert abs(abs(c) - 1) < 0.1
    o_k, o_m = twoF(rk), twoF(rm)
    ip = np.unravel_index(np.argmax(o_k), o_k.shape)
    assert np.unravel_index(np.argmax(o_m), o_m.shape) == ip and abs(o_m[ip] / o_k[ip] - 1) < 0.1
    # mask the injection's detector-frame band (SSB frequency +- Doppler 0.022 Hz) in both detectors: the peak disappears
    f_inj = L.t0_inj()["injections"]["loudC"]["Freq"]
    masks = [(X, f_inj - 0.025, f_inj + 0.025, 0.0, 0.0) for X in range(2)]
    dl = t0_data(lib, tabs, "C", "loudC", masks=masks)
    rl, _ = run(lib, dl)
    assert twoF(rl)[ip] < 0.1 * o_k[ip]
    assert dl.layout_sha256() != dk.layout_sha256()
    for d in (dk, dm, dl):
        d.close()


def test_timing_c_equals_python(lib, tabs):
    rng = np.random.default_rng(3)
    for tab in tabs:
        keep = []
        tt = L.timing_struct(tab, keep)
        t = tab.t0_gps + rng.uniform(tab.dt, (tab.n - 2) * tab.dt, 200)
        py = ephem.evaluate(tab, t)
        out = [C.c_double() for _ in range(4)]
        for i, ti in enumerate(t):
            lib.vn__timing_eval(C.byref(tt), ti, *[C.byref(o) for o in out])
            assert abs(out[0].value - py[0][i]) < 1e-12 and abs(out[1].value - py[1][i]) < 1e-15
            assert abs(out[2].value - py[2][i]) < 1e-14 and abs(out[3].value - py[3][i]) < 1e-14
            tau = ti + py[0][i]
            assert abs(lib.vn__timing_det_time(C.byref(tt), tau) - ti) < 5e-7


@pytest.mark.skipif(not ephem.have_lal(), reason="lalpulsar not installed")
def test_timing_against_lal(tabs):
    for tab in tabs:
        err = ephem.check_against_lal(tab, n=300)
        assert err["delay_s"] < 1e-6 and err["a"] < 1e-4 and err["b"] < 1e-4, err


def test_data_description_npz(lib, tmp_path):
    """vernier-data/1 (docs/DATA_FORMAT.md): npz source, timing file, masks; layout hash = C library."""
    import json
    inj = L.t0_inj()
    desc = {"schema": "vernier-data/1", "source": "npz", "npz": str(L.T0DIR / "data" / "s0_loudC.npz"),
            "detectors": ["H1", "L1"], "noise": {"kind": "known", "sqrt_sn": [1.0, 1.0]},
            "timing": {"file": str(L.FIXTURE)}, "masks": [{"det": "L1", "f_lo": 200.0, "f_hi": 200.001}]}
    p = tmp_path / "data.json"
    p.write_text(json.dumps(desc))
    o = ephem.load_data_description(p, (inj["sky"]["C"]["Alpha"], inj["sky"]["C"]["Delta"]))
    tabs = [ephem.TimingTable(dn, 0, 0, t["t0_gps"], t["dt"], t["delay"], t["ddelay"], t["a"], t["b"])
            for dn, t in zip(o["detectors"], o["timing"])]
    arr = [(a["detector"], a["bins"], a["t_start"], a["k0"] / a["T_sft"], a["T_sft"]) for a in o["arrays"]]
    m = [(x["det"], x["f_lo"], x["f_hi"], x["t_lo"], x["t_hi"]) for x in o["masks"]]
    d = L.Data(lib, arr, tabs, masks=m)
    assert d.status == 0 and d.layout_sha256() == o["layout_sha256"]
    d.close()


def test_wls_exact_class_vs_sinc_ref_twoF(lib, tabs):
    """Lever 1/2: fused WLS agrees with ref WLS (impl=1) to <5e-6 and with sinc_ref in 2F to <5e-3 on T0 loudC."""
    d = t0_data(lib, tabs, "C", "loudC")
    for taps in (12, 16):
        rw, _ = run(lib, d, taps=taps, resampler=0, resampler_impl=0)
        rr_ref, _ = run(lib, d, taps=taps, resampler=0, resampler_impl=1)
        rs, _ = run(lib, d, taps=taps, resampler=1, resampler_impl=0)
        rel_impl = np.sqrt(np.mean(abs(rw["z"] - rr_ref["z"]) ** 2) / np.mean(abs(rr_ref["z"]) ** 2))
        assert rel_impl < 5e-6, (taps, rel_impl)
        assert np.max(abs(rw["w"] - rr_ref["w"])) == 0.0
        assert np.array_equal(rw["valid"], rr_ref["valid"])
        f_w, f_s = twoF(rw), twoF(rs)
        ip_w = np.unravel_index(np.argmax(f_w), f_w.shape)
        ip_s = np.unravel_index(np.argmax(f_s), f_s.shape)
        assert ip_w == ip_s
        rel_pk = abs(f_w[ip_w] - f_s[ip_s]) / f_s[ip_s]
        assert rel_pk < 5e-3, (taps, rel_pk)
        corr = float(np.corrcoef(f_w.ravel(), f_s.ravel())[0, 1])
        assert corr > 0.9999, (taps, corr)
    d.close()
