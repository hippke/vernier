# SPDX-License-Identifier: GPL-3.0-or-later
"""Tier 0: check_t0 port against external Tier-0 reference data (identical tables on LAL's self-check
outputs and on negative controls), candidate -> grid mapping, T0 plans (Python + C decoder), T0 data descriptions,
and the end-to-end engine T0 regression tests across fstat_seg, coh_span, and coherent-combine on both skies."""
import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, lowlevel, plan as planmod

T0 = accept.T0_DIR
PLANS = sorted((Path(__file__).parent / "plans").glob("*.plan.json"))
need_t0 = pytest.mark.skipif(not (T0 / "check_t0.py").exists(), reason=f"benchmark/T0 not found at {T0}")
ext_t0 = pytest.mark.external_data


@pytest.fixture(scope="module")
def selfcheck():
    return accept._as_dict(T0 / "lal_selfcheck.npz")


@pytest.fixture(scope="module")
def refs():
    return {s: accept._as_dict(T0 / "ref" / f"twoF_{s}.npz") for s in ("C", "V")}


def _script_table(tmp_path, outputs, prev=None):
    """Run the original benchmark/T0/check_t0.py on an outputs dict; returns (exit code, table text)."""
    p = tmp_path / "o.npz"
    np.savez(p, **outputs)
    cmd = [sys.executable, "-I", str(T0 / "check_t0.py"), str(p)]
    if prev is not None:
        q = tmp_path / "p.npz"
        np.savez(q, **prev)
        cmd += ["--prev", str(q)]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout.strip()


@ext_t0
@need_t0
def test_selfcheck_all_pass_and_equal_to_script(tmp_path, selfcheck, refs):
    rows = accept.t0_check(selfcheck, prev=selfcheck, refs=refs)
    assert accept.all_pass(rows)
    assert [r[2] for r in rows if r[0] != "info weak inj"] == [True] * 7
    rc, txt = _script_table(tmp_path, selfcheck, prev=selfcheck)
    assert rc == 0
    assert accept.table_md(rows) == txt


@ext_t0
@need_t0
@pytest.mark.parametrize("control,fails", [
    ("scale103", {"2 2F vs LAL"}),
    ("shift3", {"2 2F vs LAL", "3 loud recovered"}),
    ("noise105", {"1 null law", "4 regression"}),
])
def test_negative_controls_fail_like_script(tmp_path, selfcheck, refs, control, fails):
    O = dict(selfcheck)
    for k in list(O):
        if not k.startswith("twoF_"):
            continue
        if control == "scale103" and "_loud" in k:
            O[k] = (O[k] * 1.03).astype(np.float32)
        if control == "shift3" and "_loud" in k:
            O[k] = np.roll(O[k], 3, axis=0)
        if control == "noise105" and "_noise" in k:
            O[k] = (O[k] * 1.05).astype(np.float32)
    rows = accept.t0_check(O, prev=selfcheck, refs=refs)
    failed = {r[0] for r in rows if r[2] is False}
    assert fails <= failed
    assert not accept.all_pass(rows)
    rc, txt = _script_table(tmp_path, O, prev=selfcheck)
    assert rc == 1 and accept.table_md(rows) == txt


@ext_t0
@need_t0
def test_candidates_on_grid_roundtrip(refs):
    G = json.loads((T0 / "grid.json").read_text())
    L = refs["C"]["loudC_s0"]
    i, j = np.meshgrid(np.arange(G["nF"]), np.arange(G["nFd"]), indexing="ij")
    rng = np.random.default_rng(1)
    jit = rng.uniform(-0.3, 0.3, (2,) + i.shape)       # engine grids need not hit the nodes exactly
    cands = {"f": (G["Freq"] + (i + jit[0]) * G["dFreq"]).ravel(),
             "fd": (G["f1dot"] + (j + jit[1]) * G["df1dot"]).ravel(), "stat": L.ravel()}
    M = accept.candidates_on_grid(cands, G)
    assert np.array_equal(M, L.astype(float))
    cands["stat"] = cands["stat"][::2]
    cands["f"], cands["fd"] = cands["f"][::2], cands["fd"][::2]
    assert np.isnan(accept.candidates_on_grid(cands, G)).sum() == L.size // 2


@pytest.mark.smoke
@pytest.mark.parametrize("path", PLANS, ids=[p.stem for p in PLANS])
def test_t0_plans_decode(vernier_lib, path):
    p = planmod.validate(json.loads(path.read_text()))
    c = lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))
    assert c.sha256 == planmod.sha256(p)
    assert c.n_tiles() == 1
    G = json.loads((T0 / "grid.json").read_text()) if (T0 / "grid.json").exists() else None
    if G:
        assert abs(p["box"]["f"][0] - (G["Freq"] - 0.5 * G["dFreq"])) < 1e-9
        assert abs(p["box"]["f"][1] - (G["Freq"] + (G["nF"] - 0.5) * G["dFreq"])) < 1e-9
        assert abs(p["box"]["fd"]["lo"] - (G["f1dot"] - 0.5 * G["df1dot"])) < 1e-18
        assert abs(p["box"]["fd"]["hi"] - (G["f1dot"] + (G["nFd"] - 0.5) * G["df1dot"])) < 1e-18
        assert p["box"]["ref_time_gps"] == G["refTime"]


@ext_t0
@need_t0
def test_t0_data_desc_builds_vn_data(vernier_lib):
    from vernier import ephem
    d = accept.t0_data_desc(0, "loudC")
    assert d["schema"] == "vernier-data/1"
    p = json.loads((Path(__file__).parent / "plans" / "t0_fstat_seg_C.plan.json").read_text())
    r = ephem.load_data_description(d, (p["box"]["sky"]["ra"], p["box"]["sky"]["dec"]))
    assert [b["bins"].shape for b in r["arrays"]] == [(36, 540), (36, 540)]
    assert r["arrays"][0]["k0"] == round(199.9 * 1800)
    assert np.all(np.diff(r["arrays"][0]["t_start"]) % 1800 == 0)
    data = lowlevel.Data(vernier_lib, r)
    assert data.layout_sha256() == r["layout_sha256"]


@ext_t0
@need_t0
@pytest.mark.parametrize("kernel", ["fstat_seg", "coh_span", "segcomb"])
def test_engine_t0_all_pass(tmp_path, refs, kernel):
    plans = {s: json.loads((Path(__file__).parent / "plans" / f"t0_{kernel}_{s}.plan.json").read_text())
             for s in ("C", "V")}
    data = accept.t0_data_desc(0, "noise")
    if not accept.engine_available(plans["C"], data, out_dir=str(tmp_path)):
        pytest.skip("primitives not implemented in this build")
    out = accept.t0_engine_outputs(plans)
    rows = accept.t0_check(out, refs=refs)
    assert accept.all_pass(rows), accept.table_md(rows)
    for sky in ("C", "V"):
        corrs = [np.corrcoef(out[f"twoF_{sky}_noise_s{s}"].ravel(), refs[sky][f"noise_s{s}"].ravel())[0, 1]
                 for s in accept.T0_SEEDS]
        assert min(corrs) > 0.99, (kernel, sky, min(corrs))
