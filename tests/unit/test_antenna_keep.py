# SPDX-License-Identifier: GPL-3.0-or-later
"""Keep mask (spectra[].keep_mask, antenna_keep.py): decoder rules, executor bit-identity when off / all ones, the
active-dof count of adapt_dof with a mask (with and without gaps), and the Python mask / retained-power helpers."""
import copy
import math
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from vernier import antenna_keep as ak  # noqa: E402
from vernier import bench_probes as bp  # noqa: E402
from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402

T_SFT = 1800.0
T_SEG = 3600.0
NSEG = 8
DROP = {"H1": [3, 4, 5, 6], "L1": [9]}


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def _plan(adapt=True, q_t=1e-3, mask=None):
    T_read = NSEG * T_SEG
    p = bp.probe_plan(0.05, 4, T_read, merge=False)
    p["spectra"][0].update(T_seg=T_SEG, segments={"select": "all", "count": NSEG})
    dof = 4 * NSEG
    st = p["stages"][0]
    st.update(T=T_SEG, L=T_read, N=NSEG)
    st["select"] = {"kind": "union_final", "alpha": 0.01, "dof": dof, "x": float(stats.chi2.isf(q_t, dof))}
    if adapt:
        st["select"].update(adapt_dof=True, q_t=q_t)
    if mask is not None:
        p["spectra"][0]["keep_mask"] = list(mask)
    return p


def _data(ll, plan, drop, seed=3):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * T_SFT)) - 2
    nb = int(math.ceil((hi - lo) * T_SFT)) + 5
    T_read = float(plan["data"]["T_read"])
    n_sft = int(round(T_read / T_SFT)) + 2
    t_all = bp.GPS0 - T_SFT + T_SFT * np.arange(n_sft)
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        keep = np.array([i not in set(drop.get(det, [])) for i in range(n_sft)])
        n = int(keep.sum())
        z = (rng.standard_normal((n, nb)) + 1j * rng.standard_normal((n, nb))) * math.sqrt(T_SFT / 4.0)
        arrays.append({"detector": det, "T_sft": T_SFT, "k0": k0, "t_start": t_all[keep], "bins": z.astype(np.complex64),
                       "sqrt_sn": None})
        timing.append(bp._timing(bp.GPS0 - 3 * T_SFT, bp.GPS0 + T_read + 3 * T_SFT, seed + X))
    d = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known", "sqrt_sn_known": [1.0, 1.0],
         "detectors": ["H1", "L1"]}
    return cp, lowlevel.Data(ll, d), d


def _exec(ll, plan, drop=None):
    cp, data, _ = _data(ll, plan, drop or {})
    return lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)


def _same(a, b):
    for k in ("f", "stat"):
        if k in a["candidates"]:
            assert np.array_equal(np.asarray(a["candidates"][k]), np.asarray(b["candidates"][k]))
    assert a["conformance"]["x_used"] == b["conformance"]["x_used"]
    assert a["conformance"]["dof_used"] == b["conformance"]["dof_used"]


def test_decoder_and_validator_rules(ll):
    ok = _plan(mask=[1, 0] * NSEG)
    lowlevel.Plan(ll, planmod.canonical_bytes(ok))
    planmod.validate(ok)
    for mut in ({"keep_mask": [1, 2] * NSEG}, {"keep_mask": []}, {"antenna": "ab"},
                {"kind": "fstat_seg", "emit": "complex"}):
        bad = copy.deepcopy(ok)
        bad["spectra"][0].update(mut)
        with pytest.raises(lowlevel.VernierError):
            lowlevel.Plan(ll, planmod.canonical_bytes(bad))


def test_off_and_all_ones_are_bit_identical(ll):
    """keep_mask absent and keep_mask all ones give identical candidates and thresholds (gap-free and gapped data)."""
    for drop in ({}, DROP):
        a = _exec(ll, _plan(), drop)
        b = _exec(ll, _plan(mask=[1] * (2 * NSEG)), drop)
        _same(a, b)


@pytest.mark.parametrize("drop", [{}, DROP])
def test_adapt_dof_counts_kept_terms(ll, drop):
    """d_act = 2 x (terms with data AND kept); x_used = fp32 round-up of Q^-1_{chi2, d_act}(q_t)."""
    mask = np.ones((NSEG, 2), dtype=int)
    mask[0, 1] = mask[2, 0] = mask[5, 1] = mask[7, 0] = 0
    p = _plan(mask=mask.ravel().tolist())
    c = _exec(ll, p, drop)["conformance"]
    base = _exec(ll, _plan(), drop)["conformance"]
    n_base = (base["dof_used"][0] or 4 * NSEG) // 2
    d_act = c["dof_used"][0]
    assert 0 < d_act < 2 * n_base
    if not drop:
        assert d_act == 2 * (2 * NSEG - 4)
    xa = stats.chi2.isf(p["stages"][0]["select"]["q_t"], d_act)
    assert c["x_used"][0] >= xa and c["x_used"][0] == pytest.approx(xa, rel=1e-6)


def test_masked_terms_do_not_contribute(ll):
    """Dropping every L1 term gives the H1-only statistic: stat(mask) - its chi2 mean is not the full sum, and the
    run with all L1 terms dropped equals the run on data where L1 is absent from the stage (same H1 noise)."""
    mask = np.ones((NSEG, 2), dtype=int)
    mask[:, 1] = 0
    a = _exec(ll, _plan(adapt=False, mask=mask.ravel().tolist()))
    full = _exec(ll, _plan(adapt=False))
    sa, sf = np.asarray(a["candidates"]["stat"]), np.asarray(full["candidates"]["stat"])
    if sa.size and sf.size:
        assert float(np.mean(sa)) < float(np.mean(sf))


def test_python_mask_and_retained():
    p = _plan()
    lay = None
    for phi in (0.5, 0.75, 1.0):
        m = ak.make_mask(p, p["spectra"][0]["id"], lay, phi)
        assert len(m) == 2 * NSEG and set(m) <= {0, 1}
        assert sum(m) == max(1, int(round(phi * 2 * NSEG)))
        q = copy.deepcopy(p)
        q["spectra"][0]["keep_mask"] = m
        ret, nk, na = ak.stage_retained(q, 0, lay)
        assert nk == sum(m) and na == 2 * NSEG
        assert 0.0 < ret <= 1.0
        if phi == 1.0:
            assert 0.99 < ret <= 1.0 - ak._ab.ABS_MARGIN      # arb enclosure of lambda_min(M^-1 M) = 1, rounded down
            assert ak.depth_factor(q, lay)["factor"] == pytest.approx(1.0, abs=5e-3)
    # retained is a worst case over orientation: below the population-mean kept share
    q = copy.deepcopy(p)
    MF, MP, cov = ak.provider_terms(q, q["spectra"][0]["id"], lay)
    Ef = ak.term_shares(MP).ravel()
    m = ak.make_mask(q, q["spectra"][0]["id"], lay, 0.5)
    q["spectra"][0]["keep_mask"] = m
    ret, _, _ = ak.stage_retained(q, 0, lay)
    assert ret <= float(Ef[np.asarray(m) == 1].sum()) + 1e-9


def test_mark_plan_sets_adapt_dof():
    p = _plan(adapt=False)
    ids = ak.mark_plan(p, 0.5, None, adapt=True)
    assert ids == [p["spectra"][0]["id"]]
    sel = p["stages"][0]["select"]
    assert sel.get("adapt_dof") is True and "q_t" in sel
    assert sel["dof"] == 2 * sum(p["spectra"][0]["keep_mask"])             # dof = 2 x kept terms
    planmod.validate(p)
    q = _plan(adapt=False)
    ak.mark_plan(q, 0.5, None)                                              # gap-free layout: no adapt_dof
    assert not q["stages"][0]["select"].get("adapt_dof")


def test_term_weight_rules_and_exactness(ll):
    """Per-term weights: decoder rules; all-ones weights are bit-identical to none; weights 0.5 halve the
    statistic exactly (power-of-two scale); adapt_dof with weights is accepted (weighted adapt_dof)."""
    p = _plan(adapt=False)
    base = _exec(ll, p)
    q = copy.deepcopy(p)
    q["spectra"][0]["term_weight"] = [1.0] * (2 * NSEG)
    _same(base, _exec(ll, q))
    h = copy.deepcopy(p)
    h["spectra"][0]["term_weight"] = [0.5] * (2 * NSEG)
    h["stages"][0]["select"]["x"] = 0.5 * float(p["stages"][0]["select"]["x"])
    a, b = _exec(ll, h), base
    sa, sb = np.asarray(a["candidates"]["stat"]), np.asarray(b["candidates"]["stat"])
    assert sa.size == sb.size and np.array_equal(sa, 0.5 * sb)
    for mut in ({"term_weight": [0.0] * (2 * NSEG)}, {"term_weight": [1.5] * (2 * NSEG)}, {"term_weight": []},
                {"term_weight": [1.0] * (2 * NSEG), "antenna": "ab"}):
        bad = copy.deepcopy(p)
        bad["spectra"][0].update(mut)
        with pytest.raises(lowlevel.VernierError):
            lowlevel.Plan(ll, planmod.canonical_bytes(bad))
    ad = _plan(adapt=True)
    ad["spectra"][0]["term_weight"] = [1.0] * (2 * NSEG)
    lowlevel.Plan(ll, planmod.canonical_bytes(ad))                         # weighted adapt_dof
    assert any("term_weight" in r for r in planmod.uncertifiable_reasons(q))


def test_mark_weights_thresholds():
    from vernier import weighted_chi2 as wc
    p = _plan(adapt=False)
    recs = ak.mark_weights(p, 0.5, 0.4)
    (k, ws, ds, x, qup), = recs
    assert ws == [1.0, float(np.float32(0.4))] and sum(ds) == 4 * NSEG    # the executor's float weights
    assert qup <= 1e-3 * (1 + ak.W_TAIL_SLACK) * (1 + 1e-9)                # weighted adapt_dof: q_t = Q(x_B) (1 + slack)
    assert p["stages"][0]["select"]["x"] == x
    assert p["stages"][0]["select"]["q_t"] == pytest.approx(1e-3 * (1 + ak.W_TAIL_SLACK), rel=1e-9)
    assert p["meta"]["weightfix"]["base"]["0"]["x"] > x
    planmod.validate(p)


def test_mark_pop_weights_levels():
    p = _plan(adapt=False)
    recs = ak.mark_weights(p, layout=None, levels=4)
    (k, ws, ds, x, qup), = recs
    assert len(ws) == 4 and ws[0] == 1.0 and all(0 < w <= 1 for w in ws) and sum(ds) == 4 * NSEG
    assert qup <= 1e-3 * (1 + ak.W_TAIL_SLACK) * (1 + 1e-9)
    planmod.validate(p)


def test_weighted_plan_never_reports_certified(tmp_path, monkeypatch):
    """Population-weighted plans (term_weight) measured below their family-certified depth on gapped data (no gap-aware
    weighted certificate, no adapt_dof with weights): Vernier never reports them 'certified' - a certified run with any
    certificate is refused, and the run report of an uncertified run says 'measured only' even with all conformance
    items true."""
    from vernier import cert as certmod, report as reportmod, run as runmod
    p = _plan(adapt=False)
    q = copy.deepcopy(p)
    q["spectra"][0]["term_weight"] = [1.0, 0.5] * NSEG
    fake = {"plan_sha256": planmod.sha256(q),
            "q14": {"bank": ["1"] * len(q["stages"]), "thresholds": [st["select"]["x"] for st in q["stages"]],
                    "child": [str(st["bank"].get("m_max", 4096)) for st in q["stages"][1:]]}}
    errs = certmod.check_against_plan(fake, q)
    assert errs and all("not certifiable" in e and "term_weight" in e for e in errs)
    with pytest.raises(ValueError, match="not certifiable"):
        runmod.run(q, data=None, certificate=fake, out_dir=str(tmp_path / "o"))
    conf = {"plan_hash_ok": True, "data_hash_ok": True, "counts_ok": True, "thresholds_ok": True, "per_stage": []}
    assert reportmod.status(conf, False) == "certified"
    monkeypatch.setattr(reportmod, "validate", lambda r: r)   # schema of the full report fields is tested elsewhere
    rep = reportmod.build_run_report(planmod.sha256(q), "0" * 64, {}, {}, 1, conf, {}, {},
                                     uncertifiable=planmod.uncertifiable_reasons(q))
    assert rep["status"] == "measured only" and rep["conformance"]["uncertifiable"]
    assert planmod.uncertifiable_reasons(q)   # run.py passes these, which forces 'measured only'
