# SPDX-License-Identifier: GPL-3.0-or-later
"""Guard: SS-chain plans are certified as executed only through an entry for their OWN executed key.

* every certified SS-chain atlas row (frontier.jsonl and the antenna-'f' rows of frontier_scafix.jsonl) has an executed
  geometry (every stage INCOH_DIRECT on sc_a power) and its atlas certificate carries meta.ss_fidelity;
* without an entry the certificate is 'unproven' in report mode (value kept) and REFUSED in enforce mode;
* an entry for the plan's own key proves it (min(D, cap)); another key is 'transfer unproven' (refused in enforce);
* plans of other shapes are untouched."""
import ast
import copy
import json
import os

import pytest

from vernier import ss_fidelity as SSF

DATA = os.path.join(os.path.dirname(SSF.__file__), "data")


def _rows():
    out = []
    for fn in ("frontier.jsonl", "frontier_scafix.jsonl"):
        for line in open(os.path.join(DATA, fn)):
            r = json.loads(line)
            if r.get("shape") == "ss_chain" and str(r.get("certified")) == "True":
                r = {k: (ast.literal_eval(v) if isinstance(v, str) and k in ("plan", "params", "ladder") else v)
                     for k, v in r.items()}
                out.append(r)
    return out


@pytest.fixture(autouse=True)
def _report_mode(monkeypatch):
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    SSF._rows.cache_clear()
    SSF._rows_by_row.cache_clear()
    yield
    for f in (SSF._rows, SSF._rows_by_row):
        if hasattr(f, "cache_clear"):        # a test may have monkeypatched them
            f.cache_clear()


def _plan(r):
    p = copy.deepcopy(r["plan"])
    p.setdefault("meta", {})["atlas_id"] = r["id"]
    return p


def test_every_ss_row_has_executed_geometry():
    rows = _rows()
    assert len(rows) >= 100
    for r in rows:
        p = _plan(r)
        assert SSF.applies(p)
        g = SSF.geometry(p)
        assert len(g["stages"]) == len(p["stages"])
        # B1: child stages run the stage-0 f step (f_bin = 1/(2h)), not a finer family lattice
        for s in g["stages"]:
            assert abs(s["f_step"] * 2.0 * s["h"] - 1.0) < 1e-6
        assert SSF.exec_key(p).startswith("ss:")


def test_no_entry_unproven_and_refused(monkeypatch):
    r = next(x for x in _rows() if x["id"] == "unify-0061")          # Js > 1 (provider columns): law not modelled
    assert r["id"] not in {e["row"] for e in SSF._rows().values()}
    p = _plan(r)
    D, rec = SSF.certificate_adjust(p, 20.0)
    assert D == 20.0 and rec["verdict"].startswith("unproven")
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        SSF.certificate_adjust(p, 20.0)
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "off")
    assert SSF.certificate_adjust(p, 20.0) == (20.0, None)


def _atlas_plan(r):
    """The planner's atlas-path plan of a row (AtlasShapeAdapter.evaluate at ATLAS_BOX, as lean_record)."""
    from vernier import planner_adapters as pa, planner_shapes as S, prices
    row = {k: v for k, v in r.items() if k != "cert"}
    row["certified"] = True
    ev = pa.AtlasShapeAdapter(row["shape"]).evaluate({"atlas_row": row}, 1e40, S.ATLAS_BOX, S.REF_DATA_LAYOUT,
                                                     prices.resolve_table("paper-V2"), objective="b_incl", alpha=0.01,
                                                     p_det=0.9, max_ram_bytes=int(59 * (1 << 30)))
    return ev["plan"]


def test_every_entry_proven_on_its_rows_atlas_plan_and_never_raises():
    rows = {r["id"]: r for r in _rows()}
    ents = list(SSF._rows().values())
    assert ents
    for e in ents:
        r = rows[e["row"]]
        assert e["D_cap"] <= float(r["D"]) + 1e-12 and e["D_cap_base"] <= e["D_base_row"] + 1e-12
        p = _atlas_plan(r)
        p.setdefault("meta", {})["atlas_id"] = r["id"]
        D, rec = SSF.certificate_adjust(p, float(r["D"]), d_start=float(r["D"]))
        assert rec["transfer"] == "proven", (e["row"], rec)
        assert D <= float(r["D"]) + 1e-12


def test_figure_plans_proven():
    """Injection-campaign figure plans fr_pt_ab_hm40 / fr_pt_hm35 (per-tile box) share their rows' executed key."""
    fig = {"unify-0306": 2.5100, "unify-0315-f": 4.3955}    # unify-0306: per-segment off-bin law, min(S1 combined 2.5797, offbin_seg/3 2.5100)
    rows = {r["id"]: r for r in _rows()}
    for rid, dval in fig.items():
        p = _atlas_plan(rows[rid])
        p.setdefault("meta", {})["atlas_id"] = rid
        p["box"]["rect_at_fmax"] = "per_tile"
        D, rec = SSF.certificate_adjust(p, float(rows[rid]["D"]), d_start=float(rows[rid]["D"]))
        assert rec["transfer"] == "proven" and abs(D - dval) < 1e-3, (rid, D)


def test_atlas_certificate_carries_flag(monkeypatch):
    from vernier import lean_record as LR
    r = next(x for x in _rows() if x["id"] == "unify-0306")
    cd = LR.atlas_row_certificate(r)
    assert cd["meta"]["ss_fidelity"]["verdict"].startswith(("unproven", "covered"))
    if cd["meta"]["ss_fidelity"]["verdict"].startswith("unproven"):
        monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
        with pytest.raises(ValueError):
            LR.atlas_row_certificate(r)


def test_own_key_proven_other_key_refused(monkeypatch):
    r = next(x for x in _rows() if x["id"] == "unify-0315-f")
    p = _plan(r)
    key = SSF.exec_key(p)
    e = {"row": r["id"], "exec_key": key, "D_cap_base": 4.0, "D_cap": 4.0, "D_base_row": 4.415, "cap_rel": 4.0 / 4.415}
    monkeypatch.setattr(SSF, "_rows", lambda: {(r["id"], key): e})
    monkeypatch.setattr(SSF, "_rows_by_row", lambda: {r["id"]: [e]})
    D, rec = SSF.certificate_adjust(p, 4.415, d_start=4.415)
    assert rec["transfer"] == "proven" and abs(D - 4.0) < 1e-12
    q = copy.deepcopy(p)
    q["stages"][-1]["select"]["x"] = float(q["stages"][-1]["select"]["x"]) * 1.01      # other final threshold
    D2, rec2 = SSF.certificate_adjust(q, 4.415, d_start=4.415)
    assert rec2["transfer"].startswith("unproven") and D2 <= 4.0 + 1e-12
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        SSF.certificate_adjust(q, 4.415, d_start=4.415)


def test_other_shapes_untouched():
    for line in open(os.path.join(DATA, "frontier.jsonl")):
        r = json.loads(line)
        if r.get("shape") == "mtf":
            assert not SSF.applies(r["plan"])
            assert SSF.certificate_adjust(r["plan"], 5.0) == (5.0, None)
            break
