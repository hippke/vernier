# SPDX-License-Identifier: GPL-3.0-or-later
"""Certificate bank counts vs the executed bank on small and degenerate boxes.

The certificate's q14.bank[k] is the executor's conformance limit (exec.c cert_K: per tile, the stage-0 bank count
and the templates evaluated at stage k; run.py: the box sums). It was the planner's price-model expectation, which
for A3* stage-0 banks is a continuum volume count without the covering pad: on a 0.2 Hz box with a zero-width fdd
range it gave K = 1 against a 3.4e10-template executed bank (certified runs stopped with VN_ECONFORM). Property:
for random small boxes (fdd = 0, tiny fdd ranges, narrow / spin-up fd ranges, narrow f bands; rect and per-tile
boxes; A3* and FFT-grid stage-0 banks) the certificate bound is >= the C executor's stage-0 bank (vn_bank_count on
vn_bank_realise of every tile), per tile and summed, and the A3* price model equals the executed count."""
import copy
import json
import math
import zlib
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, planner_adapters as A, planner_shapes as S

DATA = Path(__file__).resolve().parent / "data" / "planbox"
BASES = sorted(p.name.replace(".plan.json", "") for p in DATA.glob("*.plan.json"))


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def c_stage0_counts(ll, p):
    """[vn_bank_count(vn_bank_realise(decoded stage 0, tile)) for every tile] = the executor's stage-0 bank."""
    ffi, lib = ll.ffi, ll.lib
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    st = ffi.new("vn_stage_spec *", cp.stage(0))
    box = ffi.new("vn_box *", cp.box())
    S0 = p["stages"][0]
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], 0, 0xFFFFFFFF, 1,
                                                            S0["bank"].get("rng_stream", 0)))
    out = ffi.new("vn_bank_tile *")
    n = ffi.new("int64_t *")
    counts = []
    for i in range(cp.n_tiles()):
        t = cp.tile(i)
        ct = ffi.new("vn_tile_geom *")
        for key in ("f", "fd", "fdd"):
            setattr(ct, key, t[key])
        for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
            setattr(ct, key, t[key])
        assert lib.vn_bank_realise(st, box, ct, rng, out) == 0
        assert lib.vn_bank_count(out, box, ct, n) == 0
        counts.append(int(n[0]))
    return counts


def _load(name):
    return json.loads((DATA / f"{name}.plan.json").read_text())


def _with_box(p, f, fd, fdd, mode):
    q = copy.deepcopy(p)
    q["box"]["f"] = [float(f[0]), float(f[1])]
    q["box"]["fd"] = {"rule": "range", "lo": float(fd[0]), "hi": float(fd[1])}
    q["box"]["fdd"] = {"rule": "range", "lo": float(fdd[0]), "hi": float(fdd[1])}
    q["box"]["rect_at_fmax"] = mode
    if mode is True:
        q["prep"]["tile"].pop("dfd", None)
    return q


FDD_CASES = [(0.0, 0.0), (0.0, 1e-24), (0.0, 1e-21), (-1e-21, 1e-21), (-1e-20, 1e-20), (0.0, 1e-18)]


def _random_boxes(seed, n):
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(n):
        f0 = 250.0 + rng.uniform(0.0, 0.1)
        bw = float(rng.choice([0.01, 0.05, 0.2]))
        kind = rng.integers(0, 4)
        if kind == 0:     # spin-down range (like the kernel-benchmark box)
            fd = (-10 ** rng.uniform(-10, -8), 10 ** rng.uniform(-11, -9))
        elif kind == 1:   # spin-up only
            lo = 10 ** rng.uniform(-11, -9)
            fd = (lo, lo * (1.0 + rng.uniform(0.01, 3.0)))
        elif kind == 2:   # narrow fd range
            c = -10 ** rng.uniform(-10, -8)
            fd = (c, c + 10 ** rng.uniform(-13, -11))
        else:             # zero-width fd range
            c = -10 ** rng.uniform(-10, -8)
            fd = (c, c)
        fdd = FDD_CASES[int(rng.integers(0, len(FDD_CASES)))]
        out.append(((f0, f0 + bw), fd, fdd))
    return out


def _check(ll, q):
    try:
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(q))
    except Exception:  # noqa: BLE001 - the decoder refuses this mutated layout (tile/column rules): not a case
        return None
    if cp.n_tiles() > 64:
        return None
    est = S.estimate_plan_units(q)
    bank = A.q14_bank_bounds(q, est)
    counts = c_stage0_counts(ll, q)
    K0 = float(bank[0])
    assert max(counts) <= K0, (q["box"], counts, bank)
    assert sum(counts) <= K0, (q["box"], sum(counts), bank)
    # the run-time check exactly as run.py / exec.c apply it
    assert all(c <= min(int(float(K0)), 1 << 62) for c in counts)
    if q["stages"][0]["bank"]["kind"] == "a3star" and S.stage0_pad_factor(q) > S.THIN_PAD_MIN:
        # thin box: price model = the executed bank (was the continuum volume count: K = 1 at fdd = 0)
        assert est["per_stage"][0]["evaluated"] == pytest.approx(sum(counts), rel=1e-12, abs=1.0)
    return sum(counts), K0


@pytest.mark.parametrize("name", BASES)
def test_cert_bank_bounds_executed_stage0_random_small_boxes(ll, name):
    p = _load(name)
    mode0 = p["box"].get("rect_at_fmax", True)
    n_ok = 0
    for i, (f, fd, fdd) in enumerate(_random_boxes(zlib.crc32(name.encode()), 12)):
        for mode in ([mode0] if S.plan_has_anchored_bank(p) else [True, "per_tile"]):
            r = _check(ll, _with_box(p, f, fd, fdd, mode))
            n_ok += r is not None
    assert n_ok >= 6, f"{name}: too few decodable random boxes ({n_ok})"


@pytest.mark.parametrize("fdd", FDD_CASES)
def test_kbench_box_fdd_cases(ll, fdd):
    """The kernel-benchmark box itself (f in [250.0, 250.2], fd in [-1e-8, 1e-9]) for each fdd range, both box modes."""
    p = _load("kb_scbcc_rect")
    for mode in (True, "per_tile"):
        r = _check(ll, _with_box(p, (250.0, 250.2), (-1e-8, 1e-9), fdd, mode))
        assert r is not None
        n, K0 = r
        assert n > 1e6     # (was K = 1 at fdd = 0)


def test_fdd0_regression_numbers(ll):
    """Numbers of the original report: fdd = (0, 0) sc_bcc plan, certified K was 1 against 3.4e10 executed templates."""
    p = _load("kb_scbcc_rect")
    est = S.estimate_plan_units(p)
    counts = c_stage0_counts(ll, p)
    assert sum(counts) > 3e10
    assert float(A.q14_bank_bounds(p, est)[0]) >= sum(counts)
    assert est["per_stage"][0]["evaluated"] == sum(counts)


def test_thin_box_pad_factor():
    p = _load("kb_scbcc_rect")
    assert S.stage0_pad_factor(p) > 1e9                            # fdd = 0: continuum ~ 1, bank 3.4e10
    q = _load("kb_scbcc_tile")                                     # fdd in [0, 1e-18]
    assert 3.0 < S.stage0_pad_factor(q) < 20.0
    wide = _with_box(p, (250.0, 250.2), (-1e-8, 1e-9), (-1e-17, 1e-17), True)
    assert S.stage0_pad_factor(wide) < S.THIN_PAD_MIN
    # the cheap estimate flags every box the exact factor flags (it only gates the exact count)
    for x in (p, q):
        assert S._stage0_pad_estimate(x) > S.THIN_PAD_MIN


def test_degenerate_box_price_rule():
    """Atlas rows are priced by box volume; only degenerate boxes (zero-width fd / fdd range, volume ratio at its
    floor) switch to the stage-0 template-count ratio (kernel-benchmark box, fdd = 0: 2.5e4 x the volume ratio)."""
    p = _load("kb_scbcc_rect")                                     # fdd = (0, 0)
    assert S.box_is_degenerate(p["box"])
    vol = S.box_volume_ratio(p["box"])
    cr = S.degenerate_box_count_ratio(p, vol)
    assert cr is not None and cr / vol > 1e3
    q = _load("kb_scbcc_tile")                                     # fdd in [0, 1e-18]: volume price kept
    assert not S.box_is_degenerate(q["box"])
    assert S.degenerate_box_count_ratio(q) is None


def test_fmt_dec_up_never_rounds_down():
    for v in (1.0, 294912.0, 2.0 ** 53 - 1, 2.0 ** 53 + 7, 4.391734812528464e15, 2.278270424696612e17, 6.35e22):
        s = A._fmt_dec_up(v)
        assert float(s) >= v and (v < 2 ** 53 or float(s) <= v * (1 + 2e-9))
        assert planmod is not None and s.replace("e", "").isdigit()
    assert math.isfinite(float(A._fmt_dec_up(1e25)))
