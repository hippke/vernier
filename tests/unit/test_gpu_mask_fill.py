# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU port of the masked-bin noise fill (prep.mask_fill = "noise").

The fill values come from one host/device function (src/prep/mask_fill.h). Checked here:
- GPU prep (cuda_wls; known noise = k_prep_sft_ingress_known, running median = k_prep_rm_run kernel) matches the CPU prep
  within fp32 rounding with masks and noise fill, and the fill is really applied on the GPU;
- the running-median kernel (k_prep_rm_run, both median modes) gives a band series bit-identical to the host
  floor path (VN_GPU_RM_HOST=1) with masks and noise fill, also when every fill value goes through the host fix-up
  (VN_GPU_RM_FILL_FIXALL=1, incl. the list-overflow rerun);
- the fused pipelined GPU executor (its fused ingress kernel) gives the CPU candidates with masks and noise fill.
"""
import math

import numpy as np
import pytest

from vernier import bench_probes, lowlevel, plan as planmod


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _plan(noise, fill, x=1e9, rng_seed=4711, n_tiles=1, median_bias=None, n_sft=4):
    p = bench_probes.probe_plan(1.0, 1.25, n_sft * 1800.0)
    if n_tiles > 1:   # n tiles of 1/n Hz over the same 1-Hz box (the pipelined executor's double-buffered path)
        p["prep"]["tile"]["df_hz"] = 1.0 / n_tiles
    p["data"]["noise"] = noise
    p["rng"]["seed"] = rng_seed
    if fill is not None:
        p["prep"]["mask_fill"] = fill
    if median_bias is not None:
        p["prep"]["median_bias"] = median_bias
    p["stages"][0]["select"]["x"] = float(x)
    return p


def _data(ll, cp, noise, seed=11, n_sft=4):
    g = cp.tile(0)
    gs = [cp.tile(i) for i in range(cp.n_tiles())]
    lo, hi = min(t["read_lo_hz"] for t in gs), max(t["read_hi_hz"] for t in gs)
    k0 = int(math.floor(lo * 1800.0)) - 64
    nb = int(math.ceil((hi - lo) * 1800.0)) + 128
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        ts = bench_probes.GPS0 + 1800.0 * np.arange(n_sft, dtype=np.float64)
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * math.sqrt(1800.0 / 4.0)
        arrays.append({"detector": det, "T_sft": 1800.0, "k0": k0, "t_start": ts, "bins": z.astype(np.complex64),
                       "sqrt_sn": None})
        timing.append(bench_probes._timing(bench_probes.GPS0 - 600.0, bench_probes.GPS0 + (n_sft + 1) * 1800.0 + 600.0,
                                           10 + X))
    fc = g["f_c"]
    masks = [dict(det=0, f_lo=fc - 0.05, f_hi=fc + 0.05), dict(det=1, f_lo=fc + 0.2, f_hi=fc + 0.26),
             dict(det=0, f_lo=fc - 0.3, f_hi=fc - 0.28, t_lo=bench_probes.GPS0, t_hi=bench_probes.GPS0 + 2000.0)]
    return lowlevel.Data(ll, {"source": "arrays", "arrays": arrays, "timing": timing, "noise": noise,
                              "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"], "masks": masks})


def _prep(ll, cp, data, gpu):
    ffi, lib = ll.ffi, ll.lib
    spec = ffi.new("vn_prep_spec *", cp.prep())
    if gpu:
        spec.resampler_impl = lib.vn_impl_id(b"pass", b"wls", b"cuda_wls")
        assert spec.resampler_impl > 0
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, data.ptr, 0, tile), "vn_plan_tile")
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "vn_arena_create")
    arena = ffi.gc(ar[0], lib.vn_arena_destroy)
    bs = ffi.new("vn_bandseries *")
    ll.check(lib.vn_prep_bandseries(data.ptr, spec, ffi.new("vn_box *", cp.box()), tile, arena, bs, ffi.NULL),
             "gpu prep" if gpu else "cpu prep")
    b = bs[0]
    n = b.n_det * b.n_chan * b.stride
    re = np.frombuffer(ffi.buffer(b.re, 4 * n), np.float32).astype(float)
    im = np.frombuffer(ffi.buffer(b.im, 4 * n), np.float32).astype(float)
    w = np.frombuffer(ffi.buffer(b.weight, 4 * (3 if b.merged else 2 * b.n_det) * b.stride), np.float32).copy()
    return re + 1j * im, w


def _prep_raw(ll, cp, data):
    """GPU prep; (re, im, weight) as raw fp32 arrays for bit comparisons."""
    ffi, lib = ll.ffi, ll.lib
    spec = ffi.new("vn_prep_spec *", cp.prep())
    spec.resampler_impl = lib.vn_impl_id(b"pass", b"wls", b"cuda_wls")
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, data.ptr, 0, tile), "vn_plan_tile")
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "vn_arena_create")
    arena = ffi.gc(ar[0], lib.vn_arena_destroy)
    bs = ffi.new("vn_bandseries *")
    ll.check(lib.vn_prep_bandseries(data.ptr, spec, ffi.new("vn_box *", cp.box()), tile, arena, bs, ffi.NULL), "gpu prep")
    b = bs[0]
    n = b.n_det * b.n_chan * b.stride
    return tuple(np.frombuffer(ffi.buffer(a, 4 * m), np.float32).copy()
                 for a, m in ((b.re, n), (b.im, n), (b.weight, (3 if b.merged else 2 * b.n_det) * b.stride)))


@pytest.mark.gpu
@pytest.mark.parametrize("median_bias", ["unbiased", "lal"])
def test_gpu_rm_kernel_fill_bit_identical_to_host_path(median_bias, monkeypatch, capfd):
    """Running-median prep with masks and noise fill, kernel (k_prep_rm_run) vs the host floor path: bit-identical
    band series (re, im, weights), also with every fill value recomputed by the host fix-up and with the overflow rerun."""
    ll = _gpu_ll()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(_plan("running_median", "noise", median_bias=median_bias, n_sft=24)))
    d = _data(ll, cp, "running_median", n_sft=24)
    monkeypatch.setenv("VN_GPU_DEBUG", "1")
    capfd.readouterr()
    kern = _prep_raw(ll, cp, d)
    err = capfd.readouterr().err
    assert "rm kernel noise fill det 0" in err and "rm kernel noise fill det 1" in err, err   # the kernel path ran
    monkeypatch.setenv("VN_GPU_RM_FILL_FIXALL", "1")
    fixall = _prep_raw(ll, cp, d)
    err = capfd.readouterr().err
    assert "fix-all test mode" in err, err
    n_fix = [int(x.split("det ")[1].split(": ")[1].split(" ")[0]) for x in err.splitlines() if "rm kernel noise fill" in x]
    assert min(n_fix) > 64, n_fix                                                           # list overflow -> rerun
    monkeypatch.delenv("VN_GPU_RM_FILL_FIXALL")
    monkeypatch.setenv("VN_GPU_RM_HOST", "1")
    host = _prep_raw(ll, cp, d)
    assert "rm kernel noise fill" not in capfd.readouterr().err                              # the host path ran
    for a, b, c in zip(kern, fixall, host):
        assert a.shape == c.shape
        assert np.array_equal(a.view(np.uint32), c.view(np.uint32))
        assert np.array_equal(b.view(np.uint32), c.view(np.uint32))
    # the fill is in: zero fill differs
    monkeypatch.delenv("VN_GPU_RM_HOST")
    cz = lowlevel.Plan(ll, planmod.canonical_bytes(_plan("running_median", "zero", median_bias=median_bias, n_sft=24)))
    zero = _prep_raw(ll, cz, _data(ll, cz, "running_median", n_sft=24))
    assert not np.array_equal(zero[0], kern[0])


@pytest.mark.gpu
@pytest.mark.parametrize("noise", ["known", "running_median"])
def test_gpu_prep_mask_fill_matches_cpu(noise):
    ll = _gpu_ll()
    out = {}
    for fill in ("zero", "noise"):
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(_plan(noise, fill)))
        d = _data(ll, cp, noise)
        out[fill] = (_prep(ll, cp, d, False), _prep(ll, cp, d, True))
    for fill, ((zc, wc), (zg, wg)) in out.items():
        scale = max(1.0, float(np.max(np.abs(zc))))
        assert float(np.max(np.abs(zg - zc))) < 2e-4 * scale, fill
        np.testing.assert_allclose(wg, wc, rtol=1e-5, atol=1e-6)
    # the fill is applied on the GPU: noise - zero difference is the same on both backends and far above rounding
    dc = out["noise"][0][0] - out["zero"][0][0]
    dg = out["noise"][1][0] - out["zero"][1][0]
    scale = max(1.0, float(np.max(np.abs(out["noise"][0][0]))))
    assert float(np.sqrt(np.mean(np.abs(dc) ** 2))) > 1e-2 * scale / 10
    assert float(np.max(np.abs(dg - dc))) < 4e-4 * scale


def _cat(cands):
    return {k: np.concatenate([np.asarray(c[k]) for c in cands]) for k in ("f", "fd", "stat")}


@pytest.mark.gpu
@pytest.mark.parametrize("n_tiles", [1, 3])
def test_gpu_pipeline_mask_fill_matches_cpu(n_tiles):
    """Pipelined GPU executor (known noise, arrays, WLS; 1 tile: per-tile prep, >= 2 tiles: fused ingress kernel) with
    masks and noise fill = CPU."""
    ll = _gpu_ll()
    res = {}
    for fill in ("zero", "noise"):
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(_plan("known", fill, x=14.0, n_tiles=n_tiles)))
        d = _data(ll, cp, "known")
        tiles = list(range(cp.n_tiles()))
        assert len(tiles) == n_tiles
        c = _cat([lowlevel.execute_tile(ll, cp, d, t, nthreads=1, flags=1, backend=0)["candidates"] for t in tiles])
        g_res, _ = lowlevel.execute_tiles_gpu(ll, cp, d, tiles, nthreads=1, flags=1)
        g = _cat([r["candidates"] for r in g_res])
        res[fill] = (c, g)
    for fill, (c, g) in res.items():
        kc = {(round(float(f), 9), round(float(fd), 18)): float(s) for f, fd, s in zip(c["f"], c["fd"], c["stat"])}
        kg = {(round(float(f), 9), round(float(fd), 18)): float(s) for f, fd, s in zip(g["f"], g["fd"], g["stat"])}
        assert len(kc) > 50, fill
        common = set(kc) & set(kg)
        assert len(common) >= 0.98 * max(len(kc), len(kg)), fill      # threshold-edge flips only (ROUNDING class)
        assert max(abs(kc[k] - kg[k]) for k in common) < 2e-3 * max(1.0, max(kc.values())), fill
    # the fill changes the candidates on both backends in the same way
    cz, gz = res["zero"]
    cn, gn = res["noise"]
    assert not (len(cz["f"]) == len(cn["f"]) and np.array_equal(np.asarray(cz["stat"]), np.asarray(cn["stat"])))
    assert abs(len(gn["f"]) - len(cn["f"])) <= 0.02 * len(cn["f"]) + 2


@pytest.mark.gpu
@pytest.mark.parametrize("median_bias", ["unbiased", "lal"])
def test_gpu_rm_kernel_fill_candidates_identical(median_bias, monkeypatch):
    """GPU execution of a running-median plan with masks and noise fill: candidates and survivors from the
    kernel prep are bit-identical to the host floor path (VN_GPU_RM_HOST=1)."""
    ll = _gpu_ll()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(_plan("running_median", "noise", x=14.0, median_bias=median_bias, n_sft=24)))
    d = _data(ll, cp, "running_median", n_sft=24)
    flags = int(ll.lib.VN_EXEC_UNCERTIFIED)
    out = {}
    for mode in ("kernel", "host"):
        if mode == "host":
            monkeypatch.setenv("VN_GPU_RM_HOST", "1")
        r = lowlevel.execute_tile(ll, cp, d, tile=0, flags=flags, backend="gpu", nthreads=1)
        c = r["candidates"]
        out[mode] = ({k: np.asarray(c[k]).copy() for k in ("f", "fd", "stat")},
                     [int(x) for x in r["conformance"]["survivors"]])
    (ck, sk), (ch, sh) = out["kernel"], out["host"]
    assert len(ck["f"]) > 20
    for k in ("f", "fd", "stat"):
        assert np.array_equal(ck[k], ch[k]), k
    assert sk == sh
