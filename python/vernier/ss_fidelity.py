# SPDX-License-Identifier: GPL-3.0-or-later
"""Certificates of SS-chain plans (shape ss_chain, family SS-chain, certified by the R8 SChain family certifier
certify_ss_chain with the psi-cell AM law and the off-bin shift law) with every stage as EXECUTED.

Audit: the family law models another executor.
  B1 child stages (children / rect_window / uniform_cell) run plan.c derive's stage-0 drift lattice (INCOH_DIRECT,
     N > 1, Js = 1: f step f_bin = 1/(2h), fd step f_bin/((N-1)h); Js > 1: provider columns), not the family's finer
     d/gam_k and FDMAX/J_k (final-stage f half-offset 1.5-4x the family's);
  B2 stage 0: f step 1/(2h) vs the family's d/gam_0 (gam_0 = 3: 1.5x coarser), fd step vs FDMAX/J_0;
  B3 intermediate thresholds: the plan's x_k (conformed) differ from the family's chi2 quantiles of the pass probs;
  B4 segment sets of stages with M_k < M_last differ from the family's central set;
  B5 kernel: sc_a R-tap chirp filters (bins + half-bins) vs the family's dechirped FFT + interbinning tables.
Row entries (data/ss_exec_rows.jsonl) hold the combined executed-geometry certificate of a row (executed lattices,
times, thresholds and sc_a tables, the off-bin shift law S1 in the same pass), keyed by row and EXECUTED key (exec_key).
certificate_adjust (planner_adapters, after the N2 / R15 steps):
  - equal key: min(D, D_cap_base x min(1, d_start / D_base_row) x window x transfer factors) - proven;
  - other key of a row with entries: best effort min(D, caps), 'transfer unproven' (enforce: refused);
  - no entry: D kept, 'unproven: SS-chain stages not certified as executed' (enforce: refused).
Mode: VERNIER_MTF_FIDELITY (report default / enforce / off), as for the mtf, N2 and R15 / R9 plans."""
import functools as _ft
import hashlib as _hl
import json as _json
import os as _os

ROW_FILE = "ss_exec_rows.jsonl"
SHAPES = ("ss_chain",)
UNPROVEN_VERDICT = ("unproven: SS-chain stages not certified as executed (executed lattices / thresholds / segment sets / "
                    "sc_a kernel differ from the SS-chain family law, SS-chain audit 2026-12-26); best-effort value")


def applies(plan_doc):
    m = plan_doc.get("meta") or {}
    return m.get("shape") in SHAPES and bool(plan_doc.get("stages"))


def geometry(plan):
    """Executed geometry of every stage (plan.c derive via twins_bank.plan_bank_geom; executed segment times via
    coh_segcomb_law.executed_block_times = gap_law.stage_segments minus refTime)."""
    from . import coh_segcomb_law as _csl
    from . import twins_bank as tb
    lo, hi = tb.box_bounds(plan["box"])
    sp = {x["id"]: x for x in plan["spectra"]}
    stages = []
    for k, st in enumerate(plan["stages"]):
        c = st["combine"]
        if c["kind"] != "INCOH_DIRECT":
            raise ValueError(f"ss exec law: stage {k} is {c['kind']}, not INCOH_DIRECT")
        spec = sp[st["spectra"]]
        if spec["kind"] != "sc_a" or spec.get("emit", "power") != "power":
            raise ValueError(f"ss exec law: stage {k} reads {spec['kind']}, not sc_a power")
        g = tb.plan_bank_geom(plan, k)
        f_step = float(g["step"][0]) if g["step"][0] > 0 else float(g["f_bin_hz"])
        cols = spec.get("cols") or {}
        sel = st["select"]
        t_mid = [float(x) for x in _csl.executed_block_times(plan, k)]
        stages.append(dict(k=k, N=int(st["N"]), h=float(spec["T_seg"]), f_bin=float(g["f_bin_hz"]), f_step=f_step,
                           fd_step=float(g["step"][1]), fdd_step=float(g["step"][2]), anchored=bool(g["anchored"]),
                           sc_R=int(spec.get("sc_R", 0) or 0), antenna=str(spec.get("antenna") or "pd"),
                           cols_fd=int(cols.get("fd", 1) or 1), cols_fdd=int(cols.get("fdd", 1) or 1),
                           shift=st["bank"].get("shift"), win=list(st["bank"].get("win") or []),
                           x=float(sel.get("x") or 0.0), dof=int(sel["dof"]), t_mid=t_mid))
    # box shape: a per-tile box (rect_at_fmax "per_tile") has the steps of the box at fmax (plan.c derive takes the
    # plan box bounds) and per-tile fd / fdd spans <= the fmax spans, so every half-offset (step / 2, or span / 2 for a
    # one-node dimension) and the column's residual chirp (<= span_tile / 2) are bounded by the fmax-box values the law
    # uses: both shapes share the key class "R"
    rb = plan["box"].get("rect_at_fmax")
    rect = "R" if rb in (True, "per_tile", "true", "True") else str(rb)
    return dict(span_fd=float(hi[1] - lo[1]), span_fdd=float(hi[2] - lo[2]), rect=rect,
                dechirp=(plan.get("prep") or {}).get("dechirp"), stages=stages)


def exec_key(plan_or_geom):
    """Identity of every executed input of the SS-chain executed law: box spans / shape, de-chirp, and per stage N, h,
    lattice steps, sc_a R / antenna / columns, child window, threshold, dof and a hash of the executed segment times."""
    g = plan_or_geom if "stages" in plan_or_geom and "span_fd" in plan_or_geom else geometry(plan_or_geom)

    def th(s):
        return _hl.sha1(",".join("%.3f" % t for t in s["t_mid"]).encode()).hexdigest()[:10]
    st = ",".join("%d/%.6g/%.6e/%.6e/%.6e/R%d%s/c%dx%d/w%s/%.6g/%d/%s" % (
        s["N"], s["h"], s["f_step"], s["fd_step"], s["fdd_step"], s["sc_R"], s["antenna"], s["cols_fd"], s["cols_fdd"],
        "".join(str(w) for w in s["win"]) or "-", s["x"], s["dof"], th(s)) for s in g["stages"])
    return "ss:fd%.6e:fdd%.6e:%s:%s:st[%s]" % (g["span_fd"], g["span_fdd"], g["rect"], g["dechirp"], st)


def _data_dir():
    return _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "data")


@_ft.lru_cache(maxsize=1)
def _rows():
    out = {}
    p = _os.path.join(_data_dir(), ROW_FILE)
    if _os.path.exists(p):
        with open(p) as fh:
            for line in fh:
                if line.strip():
                    r = _json.loads(line)
                    out[(r["row"], r["exec_key"])] = r
    return out


@_ft.lru_cache(maxsize=1)
def _rows_by_row():
    out = {}
    for (rid, _k), e in _rows().items():
        out.setdefault(rid, []).append(e)
    return out


def cap_value(entry, d_start=None, scale=1.0, win=1.0):
    """pre-window cap x min(1, d_start / D_base_row) x the plan's partial-window antenna factor x transfer factors."""
    base = float(entry["D_cap_base"])
    if d_start is not None and entry.get("D_base_row"):
        base *= min(1.0, float(d_start) / float(entry["D_base_row"]))
    return base * float(win) * float(scale)


def certificate_adjust(plan_doc, D_cert, d_start=None, scale=1.0, win=1.0):
    """(D, record) for an SS-chain plan (see the module doc)."""
    from . import mtf_fidelity as _mf
    mode = _mf.fidelity_mode()
    if mode == "off" or not applies(plan_doc):
        return float(D_cert), None
    rid = (plan_doc.get("meta") or {}).get("atlas_id")
    try:
        key = exec_key(plan_doc)
        err = None
    except Exception as e:  # noqa: BLE001
        key, err = None, repr(e)[:200]
    rec = {"row": rid, "mode": mode, "key": key, "d_start": d_start, "scale": float(scale), "win": float(win),
           "law": "SS-chain executed lattices / thresholds / segment times / sc_a tables + off-bin shift law S1 (one pass)"}
    e0 = _rows().get((rid, key)) if key else None
    if e0 is not None:
        D_cap = cap_value(e0, d_start, scale, win)
        D_out = min(float(D_cert), D_cap)
        rec.update({"verdict": "covered: equal executed key", "transfer": "proven", "D_in": float(D_cert),
                    "D_out": D_out, "D_cap": D_cap, "D_cap_base": e0["D_cap_base"]})
        return D_out, rec
    others = _rows_by_row().get(rid) or []
    if others:
        rec["verdict"] = "executed key differs from the row's certified plan: transfer unproven"
        rec["transfer"] = "unproven (direct certification of this plan needed)"
        if mode == "enforce":
            raise ValueError(f"SS-chain fidelity: row {rid} entries certify another executed key ({key})")
        caps = []
        for e in others:
            caps.append(float(e["D_cap"]) * float(scale))
            if d_start is not None and e.get("cap_rel") is not None:
                caps.append(float(d_start) * float(e["cap_rel"]) * float(win) * float(scale))
        D_out = min([float(D_cert)] + caps)
        rec.update({"D_in": float(D_cert), "D_out": D_out, "D_cap": min(caps)})
        return D_out, rec
    rec["verdict"] = UNPROVEN_VERDICT
    if err:
        rec["error"] = err
    if mode == "enforce":
        raise ValueError(f"SS-chain fidelity: no executed-geometry certificate for row {rid} (key {key})")
    return float(D_cert), rec
