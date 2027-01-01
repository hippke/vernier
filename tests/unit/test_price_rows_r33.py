# SPDX-License-Identifier: GPL-3.0-or-later
"""Price-rows table r33 (refits on current main): default table, r20 kept loadable and unchanged, only the refitted rows
differ; children/a3star priced per child as a + b G, COH_SEGCOMB/rec/a3star with an N G term for G > 32."""
import hashlib
import json

import pytest

from vernier import price_rows as PR
from vernier import prices as P


def _fp(doc):
    return hashlib.sha256(json.dumps(doc["rows"], sort_keys=True, default=float).encode()).hexdigest()[:12]


def test_r33_default_and_r20_kept():
    d = PR.default_rows()
    assert d["version"] == "r33" and _fp(d) == d["fingerprint"]
    r20 = PR.load_named("r20")
    assert r20["fingerprint"] == "4e46d60d9fd6" and _fp(r20) == r20["fingerprint"]
    assert PR.load_named("rows-ref-r20.json")["fingerprint"] == "4e46d60d9fd6"
    # only the refitted rows differ
    k = lambda r: (r["key"]["kernel"], r["key"]["variant"], r["key"]["scope"], r["key"]["regime"])
    m20 = {k(r): r["model"] for r in r20["rows"]}
    changed = {k(r) for r in d["rows"] if r["model"] != m20[k(r)]}
    assert changed == {("INCOH_DIRECT", "bcc", "full", "a3star"), ("INCOH_TREE", "cs_fdmt", "full", "fftgrid"),
                       ("COH_SEGCOMB", "rec", "list", "a3star"), ("children", "a3star", "list", "inner"),
                       ("children", "a3star", "list", "last")}


def test_r33_new_features(atlas_by_id):
    d = PR.default_rows()
    plan = atlas_by_id["n4-cert-089"]["plan"]
    pc = PR.plan_cost(plan, P.resolve_table("paper-M2"), d)
    rc = PR._match(d["rows"], "children", "a3star", "list", "inner")
    assert rc["model"]["x"] == "G"
    st1 = pc["per_stage"][1]
    G1 = float(plan["stages"][1]["combine"]["G"])
    want = st1["children"] * (rc["model"]["a_ns"] + rc["model"]["b_ns"] * G1) * 1e-9
    assert st1["parts"]["children"] == pytest.approx(want, rel=1e-12)
    # G > 32 term: zero inside the fast path, N G outside
    ns_in = PR.segcomb_variant_ns(d, "rec", "a3star", N=5, G=32)
    ns_out = PR.segcomb_variant_ns(d, "rec", "a3star", N=5, G=43)
    m = PR._match(d["rows"], "COH_SEGCOMB", "rec", "list", "a3star")["model"]
    assert ns_out - ns_in == pytest.approx(m["c_ns"] * 5 * 11 + m["d_ns"] * 5 * 43, rel=1e-12)
