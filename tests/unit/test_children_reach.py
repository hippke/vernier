# SPDX-License-Identifier: GPL-3.0-or-later
"""Children-bank reach: the executor keeps a children bank's c box in int32 (bank.c region_cbox, VN_CBOX_LIM) and
returns VN_ERANGE when a tile's f range plus band spans more than half of that range in lattice steps around the tile
offset. twins_bank.children_reach mirrors that check; the planner never picks a design that fails it, and atlas rows
whose conformed reference plan fails it are flagged certified-but-not-executable (D and certificate kept)."""
import copy
import json
from pathlib import Path

import pytest

import vernier
from vernier import lowlevel, plan as planmod
from vernier import planner_atlas as PA
from vernier import twins_bank as tb

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"
VN_ERANGE = 10

# certified atlas rows whose conformed reference plan exceeds the reach (C: VN_ERANGE on the last children stage)
FLAGGED = frozenset({
    "u2-phase2-0346", "unify-0696", "n3-cert-018", "n3-cert-019", "unify-0697", "n3-cert-021", "n3-cert-020",
    "n3-cert-022", "u2-phase1-0054", "u2-phase2-0235", "u2-phase2-0236", "u2-phase2-0367",
    "sj-n3-e1600-r1-n3_k6_fex1_st4", "sj-n3-e1600-r2-n3_k7_fex1_st5", "sj-n3-e1675-top-n3_k7_fex1_st5",
    "sj-n3-e1700-r0-n3_k7_fex1_st5", "sj-n3-e1700-r1-n3_k8_fex1_st6", "sj-n3-e1700-r2-n3_k6_fex1_st4",
    "sj-n3-e1725-top-n3_k7_fex1_st5",
})


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def c_reach(ll, p, tile_ids):
    """{children stage k: [vn_bank_realise status on each tile]} from the C library."""
    ffi, lib = ll.ffi, ll.lib
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    out = {}
    for k, Sk in enumerate(p["stages"]):
        if Sk["bank"]["kind"] != "children":
            continue
        st = ffi.new("vn_stage_spec *", cp.stage(k))
        box = ffi.new("vn_box *", cp.box())
        rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], k, 0xFFFFFFFF, 2,
                                                                Sk["bank"].get("rng_stream", 0)))
        res = []
        for i in tile_ids:
            t = cp.tile(i)
            ct = ffi.new("vn_tile_geom *")
            for key in ("f", "fd", "fdd"):
                setattr(ct, key, t[key])
            for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
                setattr(ct, key, t[key])
            bt = ffi.new("vn_bank_tile *")
            res.append(int(lib.vn_bank_realise(st, box, ct, rng, bt)))
        out[k] = res
    return out, cp


def fixture_plans():
    out = []
    for f in sorted(PLANS.glob("*.plan.json")):
        p = json.loads(f.read_text())
        if any(s["bank"]["kind"] == "children" for s in p["stages"]):
            out.append((f.name, p))
    return out


def narrowed(p, df):
    q = copy.deepcopy(p)
    q["prep"]["tile"]["df_hz"] = float(df)
    return q


@pytest.mark.parametrize("name,p", fixture_plans(), ids=[n for n, _ in fixture_plans()])
def test_twin_reach_matches_c(ll, name, p):
    """Per children stage and tile (first, middle, last): twin ok <=> vn_bank_realise does not return VN_ERANGE, and the
    twin's tile band equals the C tiler's band_hz. Covers both outcomes (b1e16..b1e25 fail at their last stage)."""
    for q in (p, narrowed(p, 0.25)):
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(q))
        n = cp.n_tiles()
        ids = sorted({0, n // 2, n - 1})
        c, cp = c_reach(ll, q, ids)
        tiles = tb.plan_tiles(q, ids)
        for t in tiles:
            assert tb.tile_band_hz(q, t) == pytest.approx(cp.tile(t["id"])["band_hz"], rel=1e-12, abs=1e-12)
        for e in tb.children_reach(q, tiles):
            st = c[e["k"]]
            assert all(s in (0, VN_ERANGE) for s in st), (name, e["k"], st)
            assert e["ok"] == all(s == 0 for s in st), (name, e["k"], st, e)


def test_reach_fails_for_legacy_wide_tile_fixture_and_passes_when_narrowed(ll):
    p = json.loads((PLANS / "b1e20.plan.json").read_text())
    r = tb.children_reach(p)
    assert not r[-1]["ok"] and all(e["ok"] for e in r[:-1])
    assert tb.children_reach_ok(narrowed(p, 0.25))


def test_flagged_rows_keep_depth_and_certificate_and_refuse_to_design():
    flagged = [e for e in vernier.atlas() if not e.executable]
    assert {e.id for e in flagged} == FLAGGED
    for e in flagged:
        assert e.certified and isinstance(e.raw.get("cert"), dict) and e.depth > 0
        assert e.raw["executable"] is False and "children" in e.raw["executable_note"]
        with pytest.raises(ValueError, match="not executable"):
            e.to_design()


def test_planner_never_seeds_flagged_rows():
    rows = PA.load_atlas()
    for b in (5.62e16, 1.0e17, 1.78e17, 3.16e17):
        for sh in ("mtf", "h", "sc_bcc", "coherent_prefix"):
            seeds = PA.nearest_seeds(rows, b, shape=sh, objective="b_incl", n=48, certified_only=True)
            assert not {r["id"] for r in seeds} & FLAGGED


@pytest.mark.slow
def test_flagged_rows_fail_the_reach_and_a_sample_of_others_passes():
    """Conformed reference plans: every flagged row fails the twin reach; 24 other certified mtf rows (the shape of all
    flagged rows) pass. (The full sweep over all certified rows is tools/atlas_exec_flag.py, about 1 h.)"""
    import random
    from vernier import planner_adapters as pad, planner_shapes as S, prices
    tab = prices.resolve_table("paper-V2")
    rows = [e for e in vernier.atlas() if e.certified and isinstance(e.raw.get("plan"), dict)]
    others = [e for e in rows if e.id not in FLAGGED and e.shape == "mtf"]
    sample = [e for e in rows if e.id in FLAGGED] + random.Random(5).sample(others, min(24, len(others)))
    for e in sample:
        row = {k: v for k, v in e.raw.items() if k not in ("cert", "cert_linear", "cert_v010")}
        with S.mtf_geom_set("plan"):   # the flags describe the old generic mtf translation (the family geometry differs)
            ev = pad.AtlasShapeAdapter(row["shape"]).evaluate(
                {"atlas_row": row}, 1e40, dict(S.REF_BOX, rect_at_fmax=True), S.REF_DATA_LAYOUT, tab, objective="b_incl",
                max_ram_bytes=int(59.0 * (1 << 30)))
        assert tb.children_reach_ok(ev["plan"]) == (e.id not in FLAGGED), e.id
