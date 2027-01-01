# SPDX-License-Identifier: GPL-3.0-or-later
"""Plan defaults of the running-median floor (prep.median_bias) and the masked-bin fill (prep.mask_fill).

- A plan without prep.median_bias decodes to "unbiased" for running-median data and to "lal" (unused) for known noise.
- prep.mask_fill = "zero" (default) | "noise"; the noise fill is seeded from rng.seed (decoder), deterministic, and a
  no-op without masks. The removed environment switches VERNIER_MASK_FILL / VERNIER_MASK_FILL_SEED are refused.
GPU parity of the fill: tests/unit/test_gpu_mask_fill.py.
"""
import math

import numpy as np
import pytest

from vernier import bench_probes, lowlevel, plan as planmod

M64 = (1 << 64) - 1


def _mix(z):
    z = (z + 0x9E3779B97F4A7C15) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def _seed_from_rng(s):
    return _mix((s ^ 0x6D61736B66696C6C) & M64)


def _plan(noise="known", **prep):
    p = bench_probes.probe_plan(1.0, 1.25, 4 * 1800.0)
    p["data"]["noise"] = noise
    rng_seed = prep.pop("rng_seed", None)
    if rng_seed is not None:
        p["rng"]["seed"] = rng_seed
    p["prep"].update(prep)
    return p


def _setup(ll, p, n_mask=1, seed=3):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * 1800.0)) - 64
    nb = int(math.ceil((hi - lo) * 1800.0)) + 128
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        ts = bench_probes.GPS0 + 1800.0 * np.arange(4, dtype=np.float64)
        z = (rng.standard_normal((4, nb)) + 1j * rng.standard_normal((4, nb))) * math.sqrt(1800.0 / 4.0)
        arrays.append({"detector": det, "T_sft": 1800.0, "k0": k0, "t_start": ts, "bins": z.astype(np.complex64),
                       "sqrt_sn": None})
        timing.append(bench_probes._timing(bench_probes.GPS0 - 600.0, bench_probes.GPS0 + 5 * 1800.0 + 600.0, 10 + X))
    fc = g["f_c"]
    masks = [dict(det=X, f_lo=fc - 0.02 + 0.1 * i, f_hi=fc + 0.02 + 0.1 * i) for X in (0, 1) for i in range(n_mask)]
    data = lowlevel.Data(ll, {"source": "arrays", "arrays": arrays, "timing": timing, "noise": p["data"]["noise"],
                              "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"], "masks": masks})
    return cp, data


def _bandseries(ll, cp, data):
    ffi, lib = ll.ffi, ll.lib
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, data.ptr, 0, tile), "vn_plan_tile")
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "vn_arena_create")
    arena = ffi.gc(ar[0], lib.vn_arena_destroy)
    bs = ffi.new("vn_bandseries *")
    st = lib.vn_prep_bandseries(data.ptr, ffi.new("vn_prep_spec *", cp.prep()), ffi.new("vn_box *", cp.box()), tile,
                                arena, bs, ffi.NULL)
    if st != 0:
        return st, None
    b = bs[0]
    n = b.n_det * b.n_chan * b.stride
    re = np.frombuffer(ffi.buffer(b.re, 4 * n), np.float32).copy()
    im = np.frombuffer(ffi.buffer(b.im, 4 * n), np.float32).copy()
    w = np.frombuffer(ffi.buffer(b.weight, 4 * (3 if b.merged else 2 * b.n_det) * b.stride), np.float32).copy()
    return 0, (re, im, w)


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def _spec(ll, p):
    return lowlevel.Plan(ll, planmod.canonical_bytes(p)).prep()


def test_median_bias_default_by_noise_kind(ll):
    assert _spec(ll, _plan("known")).median_bias == 0
    assert _spec(ll, _plan("running_median")).median_bias == 1           # plan default
    assert _spec(ll, _plan("running_median", median_bias="lal")).median_bias == 0
    assert _spec(ll, _plan("running_median", median_bias="unbiased")).median_bias == 1
    assert _spec(ll, _plan("known", median_bias="unbiased")).median_bias == 1   # explicit key kept (unused)


def test_mask_fill_decoding_and_seed(ll):
    s0 = _spec(ll, _plan())
    assert s0.mask_fill == 0 and s0.mask_fill_seed == 0
    assert _spec(ll, _plan(mask_fill="zero")).mask_fill == 0
    for rs in (0, 4711, 2**64 - 1):
        s = _spec(ll, _plan(mask_fill="noise", rng_seed=rs))
        assert s.mask_fill == 1 and s.mask_fill_seed == _seed_from_rng(rs)
    with pytest.raises(Exception, match="mask_fill"):
        _spec(ll, _plan(mask_fill="gauss"))
    with pytest.raises(Exception):
        planmod.validate(_plan(mask_fill="gauss"))
    planmod.validate(_plan("running_median", mask_fill="noise", median_bias="lal"))


@pytest.mark.parametrize("noise", ["known", "running_median"])
def test_mask_fill_noise_deterministic_seeded_and_noop_without_masks(ll, noise):
    def bs(n_mask=1, **kw):
        cp, d = _setup(ll, _plan(noise, **kw), n_mask=n_mask)
        st, out = _bandseries(ll, cp, d)
        assert st == 0
        return out

    z, n1, n1b = bs(), bs(mask_fill="noise"), bs(mask_fill="noise")
    n2 = bs(mask_fill="noise", rng_seed=99)
    for a, b in zip(n1, n1b):
        assert np.array_equal(a, b)                       # deterministic
    assert np.array_equal(z[0], bs(mask_fill="zero")[0])  # "zero" == absent key
    assert not np.array_equal(z[0], n1[0]) and not np.array_equal(n1[0], n2[0])
    assert np.array_equal(z[2], n1[2])                    # per-SFT weights do not see the fill
    # filled bins carry unit-variance noise: the band series power rises by about the masked fraction
    p_z, p_n = float(np.sum(z[0] ** 2 + z[1] ** 2)), float(np.sum(n1[0] ** 2 + n1[1] ** 2))
    assert p_n > p_z
    # without masks the fill is a no-op (bit-identical)
    a, b = bs(n_mask=0), bs(n_mask=0, mask_fill="noise")
    for x, y in zip(a, b):
        assert np.array_equal(x, y)


def test_running_median_default_is_unbiased_and_known_unaffected(ll):
    def bs(noise, **kw):
        cp, d = _setup(ll, _plan(noise, **kw), n_mask=0)
        return _bandseries(ll, cp, d)[1]

    d0, du, dl = bs("running_median"), bs("running_median", median_bias="unbiased"), bs("running_median", median_bias="lal")
    assert np.array_equal(d0[0], du[0]) and np.array_equal(d0[2], du[2])
    assert not np.array_equal(d0[0], dl[0])
    k0, kl = bs("known"), bs("known", median_bias="lal")
    for x, y in zip(k0, kl):
        assert np.array_equal(x, y)


@pytest.mark.parametrize("var,val", [("VERNIER_MASK_FILL", "noise"), ("VERNIER_MASK_FILL_SEED", "7")])
def test_removed_env_switch_is_refused(ll, monkeypatch, var, val):
    cp, d = _setup(ll, _plan())
    monkeypatch.setenv(var, val)
    st, _ = _bandseries(ll, cp, d)
    assert st != 0
    monkeypatch.delenv(var)
    assert _bandseries(ll, cp, d)[0] == 0
