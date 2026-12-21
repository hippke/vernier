# SPDX-License-Identifier: GPL-3.0-or-later
"""Exact stage-0 count regression: plans whose stage-0 rectangular bank runs the inter-segment drift
lattice get their stage-0 templates counted exactly (sum over tiles of the bank twin's count), equal to the C library's
vn_bank_count on the bank vn_bank_realise builds from the decoded plan; the certificate takes its Q14 bank, tails and
stage-0 cap Markov terms from that count, so the interim measured-only guard (fbb3e29) is gone."""
import json
from pathlib import Path

import pytest

from vernier import lowlevel, plan as planmod, planner_adapters as A, planner_shapes as S, prices

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def c_stage0_count(ll, p):
    """Sum over tiles of vn_bank_count(vn_bank_realise(decoded stage 0, tile))."""
    ffi, lib = ll.ffi, ll.lib
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    st = ffi.new("vn_stage_spec *", cp.stage(0))
    box = ffi.new("vn_box *", cp.box())
    S0 = p["stages"][0]
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], 0, 0xFFFFFFFF, 1,
                                                            S0["bank"].get("rng_stream", 0)))
    out = ffi.new("vn_bank_tile *")
    n = ffi.new("int64_t *")
    tot, i = 0, 0
    while True:
        try:
            t = cp.tile(i)
        except Exception:
            break
        ct = ffi.new("vn_tile_geom *")
        for key in ("f", "fd", "fdd"):
            setattr(ct, key, t[key])
        for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
            setattr(ct, key, t[key])
        assert lib.vn_bank_realise(st, box, ct, rng, out) == 0
        assert lib.vn_bank_count(out, box, ct, n) == 0
        tot += int(n[0])
        i += 1
    return tot, i


@pytest.mark.parametrize("name,drift", [("b1e10", True), ("b1e12", True), ("b3e10", True), ("b1e14", True),
                                        ("b1e08", False), ("b1e09", False), ("b1e20", False), ("delta_1e13", False)])
def test_stage0_exact_count_equals_c(ll, name, drift):
    p = json.loads((PLANS / f"{name}.plan.json").read_text())
    assert S.stage0_drift_lattice(p) == drift
    if not drift:
        return
    n_c, n_tiles = c_stage0_count(ll, p)
    assert n_tiles == len(__import__("vernier.twins_bank", fromlist=["x"]).plan_tiles(p))
    est = S.estimate_plan_units(p)["per_stage"][0]
    assert S.stage0_exact_count(p) == n_c == S.stage0_exact_count_tiles(p)
    assert est["evaluated"] == est["K_full"] == float(n_c)
    # the continuum count the planner used before (n_fd = fd_span T L) is ~P (N - 1) / N too low on these banks
    assert S.stage0_resolution(p) > 1.2


def test_build_certificate_uses_exact_stage0_count():
    """The stored b1e10 caps were sized for the old (2x low) stage-0 count: the certificate now refuses them
    (fail-closed); after conform_caps on the exact count it certifies with Q14 bank[0] = the exact count."""
    p = json.loads((PLANS / "b1e10.plan.json").read_text())
    table = prices.load_builtin("paper-M2")
    with pytest.raises(ValueError, match="cap Markov terms"):
        A._build_certificate(p, None, 10.0, 1.0, 1.0, table)
    S.conform_caps(p)
    c = A._build_certificate(p, {"layout_sha256": "0" * 64}, 10.0, 1.0, 1.0, table)
    n0 = S.stage0_exact_count(p)
    assert float(c["q14"]["bank"][0]) == float(n0)
    cap0 = [t for t in c["size"]["terms"] if t.get("kind") == "cap_markov" and t["stage"] == 0]
    if cap0:   # stage-0 Markov term from the exact count: E0 #surv_0 = K_exact q_0
        q0 = float(p["stages"][0]["select"].get("q", 0.0)) or None
        if q0:
            assert n0 * q0 <= float(cap0[0]["E_surv"]) <= 1.001 * n0 * q0
