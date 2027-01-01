# SPDX-License-Identifier: GPL-3.0-or-later
"""The numbers a Lean instance needs for a planner or atlas certificate (`meta.lean_inputs`).

Planner certificates (`vernier plan`, every atlas row) price the design with the planner's unit model and bound the
false-alarm probability with the distinct-point survivor bounds of `planner_shapes` (final term min(L_fin Q(x'_fin),
E0 #distinct final survivors), cap Markov terms E0 #surv_k / cap_k). Their `q14` block keeps the planner's expected
counts (it is not changed). `planner_record` writes, next to it, the hypotheses and numbers of the Lean instance
(`vernier.lean_emit`), computed with the same arb machinery:

  bank   NB_k: stage-k templates the search can evaluate, for every shift (stage 0: exact count; stage k >= 1:
         min(reach count, padded-box count); planner_shapes.stage_instance_counts with global_distinct=True; NB_K is
         the final-bank bound L_fin of the final size term). Per-tile designs with fd / fdd cells: the
         templates are (cell, lattice point) instances, since neighbouring cells evaluate the points of their pad
         overlap each and the run merge keeps the union of the final copies; NB_k = padded-box count + the extra copies
         in the cells' overlap strips (planner_shapes.per_tile_cell_overlap_extra). The Lean instance is unchanged:
         its search model's bank is that instance set (hypothesis hNB).
  tails  q_k: arb upper bound of Q_dof(x_k (1 - guard)) (cert.arb_chi2_sf at cert.x_eff)
  child  m_k: children per parent (bank.m_max of stage k + 1, enforced by the executor)
  surv   per stage the bound on E0[#surv_k | shift] the instance re-derives: 'tail' NB_k q_k, 'eval' m_{k-1} Sv_{k-1},
         'pair' NB_j desc p (desc: distinct stage-k descendants of one stage-j point; p: arb pair tail
         P0(S_j >= x_j, S_k >= x_k)), 'triple' T p (T: linked (j1, j2, k) triples; p: arb split-data / 3-stage Ky Fan
         tail), 'chain' C p (C: child chains j..k; p: arb Ky Fan chain tail) (twins_survivor.certify_survivor_bounds_arb,
         lean_parts=True)
  caps   declaring caps (stage, cap): Markov terms Sv_k / cap_k
  per_stage_rates, fixed_b   a_k = price of one evaluated stage-k template (planner unit model, the certificate's
         price table), b_k = 0 (children are priced at the next stage), c0 = pass + spectra.

All decimal strings are rounded up. Lean recomputes E_k, Sv_k, the size sum and the cost bound C from these numbers.
"""
import math
from decimal import Decimal

VERSION = 1


def _dec_up(v):
    from . import cert as _cert
    return _cert.dec_up(v)


def _count(v):
    """Integer string >= a count whose upper bound is v (float or arb ball): floor(upper bound)."""
    from . import cert as _cert
    hi = _cert.arb_hi(v) if hasattr(v, "mid") else float(v)
    if not (math.isfinite(hi) and hi >= 0):
        raise ValueError(f"count bound {hi}")
    # A float upper bound can sit ~1e-15 below the exact rational bound (NB_1); round up with a
    # relative slack so an exact integer bound is never floored below itself
    return str(int(math.floor(math.nextafter(hi * (1.0 + 1e-12), math.inf))))


def planner_record(plan_doc, table, est=None, dedup=None):
    """meta.lean_inputs for a planner certificate of `plan_doc` priced with `table`. Raises ValueError /
    NotImplementedError when the plan has no Lean record (the certificate then says why)."""
    from . import cert as _cert
    from . import planner_shapes as _s
    from . import prices as _prices
    from . import twins_survivor as _tsurv

    stages = plan_doc["stages"]
    if any(sp.get("term_weight") for sp in plan_doc.get("spectra", [])):
        raise NotImplementedError("weighted plan (term_weight): no Lean record (weighted-chi2 tails are certified in arb, "
                                  "vernier.weighted_chi2; the Lean instance knows chi2 tails only)")
    for st in stages:
        if (st.get("combine") or {}).get("kind") == "MAXPLUS_TRACK":
            raise NotImplementedError("MAXPLUS_TRACK stage (delta tracks): no Lean record for planner certificates")
        if "x" not in st["select"]:
            raise ValueError(f"stage {st['k']}: no threshold x")
    for st in stages[1:]:
        if not st["bank"].get("m_max"):
            raise ValueError(f"stage {st['k']}: no bank.m_max (child bound)")
    if not _s.effective_global_surv_dedup(dedup):
        raise ValueError("executor without global survivor de-duplication: survivors are instances, not distinct "
                         "lattice points (no Lean record)")
    K, _, _ = _s.stage_instance_counts(plan_doc, dedup=True, global_distinct=True)
    for k, v in enumerate(K):
        if not (math.isfinite(v) and v < 1e290):
            raise ValueError(f"stage {k}: no finite bank bound")
    m_maxs = [1.0] + [float(st["bank"]["m_max"]) for st in stages[1:]]
    dofs = [int(st["select"]["dof"]) if "dof" in st["select"] else 4 * int(st["N"]) for st in stages]
    x_effs = [_cert.x_eff(float(st["select"]["x"]), dofs[k]) for k, st in enumerate(stages)]
    q_arbs = [_cert.arb_chi2_sf(x_effs[k], dofs[k]) for k in range(len(stages))]
    desc_fn, triple_fn = _s._make_distinct_count_helpers(plan_doc, K, m_maxs)
    bnds = _tsurv.certify_survivor_bounds_arb(plan_doc, K, m_maxs, x_effs, dofs, q_arbs=q_arbs,
                                              desc_pair_fn=desc_fn, triple_count_fn=triple_fn, lean_parts=True)
    surv = []
    for k, b in enumerate(bnds):
        lp = b["lean"]
        e = {"k": k, "basis": lp["basis"], "Sv_hi": _dec_up(lp["Sv"])}
        if lp["basis"] == "pair":
            if float(lp["K"].mid()) != float(K[lp["j"]]):
                raise RuntimeError("pair bound: ancestor bank differs from the recorded bank bound")
            e.update(j=int(lp["j"]), desc=_count(lp["desc"]), p=_dec_up(lp["p"]))
        elif lp["basis"] == "triple":
            e.update(j1=int(lp["j1"]), j2=int(lp["j2"]), T=_count(lp["T"]), p=_dec_up(lp["p"]))
        elif lp["basis"] == "chain":
            e.update(j=int(lp["j"]), C=_count(lp["K"] * lp["desc"]), p=_dec_up(lp["p"]))
        surv.append(e)

    caps = []
    for st in stages:
        cap = st["select"].get("cap") or {}
        per = cap.get("per_tile") or cap.get("per_cluster")
        if per and cap.get("overflow", "declare") == "declare":
            caps.append({"stage": int(st["k"]), "cap": int(per)})

    # prices: a_k per evaluated template (planner unit model), c0 = everything not charged per template
    est = est or _s.estimate_plan_units(plan_doc)
    units_fixed = dict(est["units"])
    fft_fixed = {int(c): float(v) for c, v in est["fft_calls"].items()}
    rates = []
    for ps in est["per_stage"]:
        n = float(ps["evaluated"])
        if not n > 0:
            raise ValueError(f"stage {ps['k']}: no evaluated templates")
        per_u = {u: float(v) / n for u, v in ps["units"].items()}
        per_f = {int(c): float(v) / n for c, v in (ps.get("fft_calls") or {}).items()}
        for u, v in ps["units"].items():
            units_fixed[u] = units_fixed.get(u, 0.0) - float(v)
        for c, v in (ps.get("fft_calls") or {}).items():
            fft_fixed[int(c)] = fft_fixed.get(int(c), 0.0) - float(v)
        pr = _prices.cost({"units": per_u, "fft_calls": {str(c): v for c, v in per_f.items()}}, table)
        if pr["missing"]:
            raise ValueError(f"stage {ps['k']}: unpriced units {pr['missing']} in {table['name']}")
        rates.append({"a": _dec_up(pr["incl"] * (1 + 1e-12)), "b": "0"})
    # fixed part: what remains after the per-template parts (pass, spectra); clamp float cancellation at 0
    units_fixed = {u: max(0.0, v) * (1 + 1e-12) for u, v in units_fixed.items() if v > 1e-9 * max(1.0, abs(v))}
    fft_fixed = {c: max(0.0, v) * (1 + 1e-12) for c, v in fft_fixed.items() if v > 1e-9 * max(1.0, abs(v))}
    c0 = _prices.cost({"units": units_fixed, "fft_calls": {str(c): v for c, v in fft_fixed.items()}}, table)
    if c0["missing"]:
        raise ValueError(f"unpriced fixed units {c0['missing']} in {table['name']}")

    return {
        "version": VERSION,
        "model": "distinct lattice points (executor with global survivor de-duplication), every shift",
        "bank": [_count(v) for v in K],
        "tails": [_dec_up(q) for q in q_arbs],
        "child": [str(int(m)) for m in m_maxs[1:]],
        "thresholds": [float(st["select"]["x"]) for st in stages],
        "dof": dofs,
        "surv": surv,
        "caps": caps,
        "per_stage_rates": rates,
        "fixed_b": _dec_up(c0["incl"] * (1 + 1e-12)),
        "price_set": table["name"],
    }


def size_terms_exact(rec, alpha):
    """Exact (Fraction) recomputation of the Lean size bound from a record (no Lean needed): returns dict with Sv,
    final ('union' or 'markov'), base, caps, total. Used by lean_emit and the tests."""
    from fractions import Fraction
    fr = lambda s: Fraction(Decimal(str(s)))  # noqa: E731
    NB = [fr(v) for v in rec["bank"]]
    q = [fr(v) for v in rec["tails"]]
    m = [int(v) for v in rec["child"]]
    Sv = []
    for e in rec["surv"]:
        k = e["k"]
        if e["basis"] == "tail":
            Sv.append(NB[k] * q[k])
        elif e["basis"] == "eval":
            Sv.append(m[k - 1] * Sv[k - 1])
        elif e["basis"] == "pair":
            Sv.append(NB[e["j"]] * fr(e["desc"]) * fr(e["p"]))
        elif e["basis"] == "triple":
            Sv.append(fr(e["T"]) * fr(e["p"]))
        elif e["basis"] == "chain":
            Sv.append(fr(e["C"]) * fr(e["p"]))
        else:
            raise ValueError(f"unknown survivor basis {e['basis']!r}")
    K = len(NB) - 1
    union = NB[K] * q[K]
    final = "union" if union <= Sv[K] else "markov"
    base = min(union, Sv[K])
    caps = [(c["stage"], c["cap"], Sv[c["stage"]] / c["cap"]) for c in rec["caps"]]
    total = base + sum((t for _, _, t in caps), Fraction(0))
    return {"Sv": Sv, "final": final, "base": base, "caps": caps, "total": total,
            "ok": total <= Fraction(Decimal(repr(alpha)))}


def atlas_row_certificate(row, ram_gb=59.0, price_set="paper-V2", alpha=0.01, p_det=0.9):
    """The planner certificate of an atlas row at the reference box (the certificate stored in the row's field
    `cert`): AtlasShapeAdapter.evaluate on planner_shapes.ATLAS_BOX / REF_DATA_LAYOUT with tile fitting to `ram_gb`,
    then AtlasShapeAdapter.certify, as `vernier plan` does for an atlas seed. Raises ValueError when the planner
    refuses to certify the row."""
    from . import planner_adapters as _pa
    from . import planner_shapes as _s
    from . import prices as _prices
    row = {k: v for k, v in row.items() if k != "cert"}
    tab = _prices.resolve_table(price_set)
    ad = _pa.AtlasShapeAdapter(row["shape"])
    ev = ad.evaluate({"atlas_row": row}, 1e40, _s.ATLAS_BOX, _s.REF_DATA_LAYOUT, tab, objective="b_incl", alpha=alpha,
                     p_det=p_det, max_ram_bytes=int(ram_gb * (1 << 30)))
    if not ev or not ev.get("feas"):
        raise ValueError("planner evaluate: not feasible at the reference box")
    _, _, cd = ad.certify({"atlas_row": row}, ev["plan"], _s.ATLAS_BOX, _s.REF_DATA_LAYOUT, tab, objective="b_incl",
                          alpha=alpha, p_det=p_det)
    return cd
