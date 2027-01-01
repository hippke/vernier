# SPDX-License-Identifier: GPL-3.0-or-later
"""Certificates of N2-family plans (fdmt_subcoh_zoom, N2 family certifier) with stage 0 as EXECUTED.

The N2 family law models stage 0 with its own fdd layers (params.L_fdd), deterministic per-layer parabola rounding,
a leaf-collapse pad, the template's own demodulation column and its own spectral-chirp banks; the executor's
INCOH_TREE (plan.c derive, incoh_tree.c) runs the drift lattice 16 f_bin / dt^2 (or one fdd node), rounds the node's
parabola together with the strip-base track and the random sub-bin shift, adds Brady paths per leaf group, and reads
each segment from the sc_a column nearest the STRIP MIDDLE (offline certification tool, checked against the exact C
path). The atlas row D therefore does not certify the executed stage 0. Row-level caps
(data/n2_s0fdd_rows.jsonl, keyed by row and executed stage-0 lattice key) hold, per certified N2 row, the D certified
with the executed stage-0 law alone (D_s0) and together with the off-bin shift law in ONE certificate
(D_both); the certificate takes min(D, D_cap). A plan whose stage-0 lattice key has no cap is a gap: 'report'
(default, VERNIER_MTF_FIDELITY as for mtf plans) records it, 'enforce' refuses it, 'off' skips the check."""
import functools as _ft
import json as _json
import os as _os

ROW_FILE = "n2_s0fdd_rows.jsonl"
N2_SHAPES = ("fdmt_subcoh_zoom",)


def fidelity_mode():
    from . import mtf_fidelity as _mf
    return _mf.fidelity_mode()


def geometry(plan):
    """Executed stage-0 geometry of an N2 plan (stage 0 = INCOH_TREE on the coarse power spectrum)."""
    from . import twins_bank as tb
    st = plan["stages"][0]
    c = st["combine"]
    if c["kind"] != "INCOH_TREE":
        raise ValueError(f"stage 0 is {c['kind']}, not INCOH_TREE")
    tr = c.get("tree", {})
    Ms = int(tr.get("Ms", 0)) if c.get("variant") in ("cs_fdmt", "auto", None) else 0
    g = tb.plan_bank_geom(plan, 0)
    lo, hi = tb.box_bounds(plan["box"])
    span_fdd, span_fd = float(hi[2] - lo[2]), float(hi[1] - lo[1])
    s = float(g["step"][2])
    active = s > 0.0
    spec = {x["id"]: x for x in plan["spectra"]}[st["spectra"]]
    cols = spec.get("cols") or {}
    n_col = int(cols.get("fd", 1)) if spec["kind"] in ("sc_a", "fstat_seg") else 1
    L_tree = int(tr.get("L", 0))
    G_inc = int(tr.get("G_inc", 1)) or 1
    M_tree = 1 << L_tree
    h = float(spec["T_seg"])
    dt_span = (M_tree - 1) * G_inc * h
    box = plan.get("box") or {}
    children = []                       # StackSlide child stages reading the coarse spectrum (law v2 inputs)
    for k in range(1, len(plan["stages"])):
        sk = plan["stages"][k]
        if sk["spectra"] != st["spectra"]:
            continue
        gk = tb.plan_bank_geom(plan, k)
        children.append((int(sk["N"]), sk["combine"]["kind"], float(gk["step"][1]), float(gk["step"][2])))
    return dict(children=children, seg_select=(spec.get("segments") or {}).get("select"),L_tree=L_tree, G_inc=G_inc, M_tree=M_tree, Ms=Ms, h=h, f_bin=float(g["f_bin_hz"]),
                step=[float(x) for x in g["step"]], step_fdd=s, active=active, span_fdd=span_fdd, span_fd=span_fd,
                s_eff=(s if active else span_fdd), Dfd=(float(g["f_bin_hz"]) / dt_span if dt_span > 0 else 0.0),
                n_col_fd=n_col, n_col_fdd=int(cols.get("fdd", 1) or 1), spec_kind=spec["kind"],
                P=int(spec.get("P", 2)), n_seg_spec=int((spec.get("segments") or {}).get("count") or st["N"]),
                N0=int(st["N"]), variant=c.get("variant"), shift=st["bank"].get("shift"),
                rect=bool(box.get("rect_at_fmax")), dechirp=(plan.get("prep") or {}).get("dechirp"),
                x0=float((st.get("select") or {}).get("x") or 0.0), stages_ge1=_stages_ge1_desc(plan))


def _stages_ge1_desc(plan):
    """Executed descriptors of every stage >= 1 (law v5 inputs): combiner, N, G, child steps (plan.c derive), window,
    threshold, dof, T, L; COH_SEGCOMB: a hash of the executed block times."""
    import hashlib as _hl
    from . import twins_bank as tb
    out = []
    for k in range(1, len(plan["stages"])):
        st = plan["stages"][k]
        g = tb.plan_bank_geom(plan, k)
        sel = st.get("select") or {}
        d = "%s/%d/%d/%s/%s/%.10g/%d/%.6g/%.6g" % (
            st["combine"]["kind"], int(st["N"]), int(st["combine"].get("G") or 1),
            ",".join("%.6e" % float(x) for x in g["step"]), ",".join(str(int(x)) for x in (st["bank"].get("win") or [])),
            float(sel.get("x") or 0.0), int(sel.get("dof") or 0), float(st["T"]), float(st["L"]))
        if st["combine"]["kind"] == "COH_SEGCOMB":
            try:
                from . import coh_segcomb_law as _csl
                tbk = _csl.executed_block_times(plan, k)
                d += "/tb" + _hl.sha1(",".join("%.6f" % x for x in tbk).encode()).hexdigest()[:12]
            except Exception:  # noqa: BLE001
                d += "/tb?"
        out.append(d)
    return out


def lattice_key(plan_or_geom, full=True):
    """Identity of ALL executed-geometry inputs of the executed stage-0 law (stage-0 tree, fdd lattice, sc_a columns, segment
    length, box shape and spans, stage-0 segment count, coarse-spectrum segments (column widening ext), the StackSlide
    child stages on the coarse spectrum with their steps). Equal keys = the row cap certifies this executed geometry;
    window placement is not part of it (it enters through the per-plan partial-window antenna factor only)."""
    g = plan_or_geom if "L_tree" in plan_or_geom else geometry(plan_or_geom)
    ch = ",".join("%d/%s/%.6e/%.6e" % c for c in g.get("children", []))
    key = ("n2s0:L%d:G%d:Ms%d:fdd%s:cols%d:h%.6g:box%s%s:fd%.6e:fdd%.6e:N%d:seg%s%d:ch[%s]" % (
        g["L_tree"], g["G_inc"], g["Ms"], ("%.6e" % g["step_fdd"]) if g["active"] else "one", g["n_col_fd"], g["h"],
        "R" if g["rect"] else "W", "c" if g["dechirp"] == "tile_centre" else "n", g["span_fd"], g["span_fdd"],
        g["N0"], g.get("seg_select") or "-", g["n_seg_spec"], ch))
    if full and g.get("stages_ge1") is not None:
        # law v5: the whole executed plan - stage-0 threshold and every stage >= 1 - is in the key.
        # full=False: the stage-0 / spectra key of the law-v2 entries (stage 0 proven, stages >= 1 flagged)
        key += ":x0%.10g:st[%s]" % (g.get("x0") or 0.0, ";".join(g["stages_ge1"]))
    return key


def split_final_x(key):
    """(key without the final threshold, final threshold, final dof) of a full lattice key, or None."""
    i = key.find(":st[")
    if i < 0 or not key.endswith("]"):
        return None
    head, last = key[:-1].rsplit(";", 1) if ";" in key[i:] else (key[:i + 3], key[i + 4:-1])
    d = last.split("/")
    x, d[5] = float(d[5]), "*"
    return head + ";" + "/".join(d), x, int(d[6])


_GEOM = [None, {}]


def _rows_by_geometry():
    rows = _rows()
    if _GEOM[0] is not rows:
        out = {}
        for (rid, key), e in rows.items():
            s = split_final_x(key)
            if s is not None:
                out.setdefault((rid, s[0]), []).append((s[1], e))
        _GEOM[:] = [rows, out]
    return _GEOM[1]


def _transfer_entry(rid, key):
    """(entry, factor, note): an entry of the same executed geometry up to the final threshold (mtf_fidelity.
    threshold_transfer), best factor first, smallest covering threshold."""
    from .mtf_fidelity import threshold_transfer
    s = split_final_x(key)
    if s is None:
        return None, 1.0, None
    c = [(f, -x, e) for x, e in _rows_by_geometry().get((rid, s[0]), [])
         for f in (threshold_transfer(s[1], x, s[2]),) if f is not None]
    if not c:
        return None, 1.0, None
    f, mx, e = max(c, key=lambda t: t[:2])
    return e, f, {"x_cert": -mx, "x_plan": s[1], "factor_D": f}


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
                    out[(r["row"], r["lattice_key"])] = r
    return out


@_ft.lru_cache(maxsize=1)
def _rows_by_row():
    out = {}
    for (rid, key), e in _rows().items():
        out.setdefault(rid, []).append(e)
    return out


def applies(plan_doc):
    m = plan_doc.get("meta") or {}
    return (m.get("shape") in N2_SHAPES and plan_doc.get("stages")
            and plan_doc["stages"][0].get("combine", {}).get("kind") == "INCOH_TREE")


def cap_value(entry, d_start=None, scale=1.0, win=1.0):
    """Effective cap of a row entry for a plan with the SAME executed geometry (equal lattice key): the pre-window cap
    D_cap_base (min of the pre-window D_raw of the combined certificates) times the plan's own partial-window antenna factor `win`
    (unfloored sqrt(r_min)) and the layout transfer factors `scale` (blocktab, gap law / gapseg, weightfix):
    min(D, cap) x factors (cap before the transfer factors). The ratio form d_start x cap_rel lowers it further for scaled-down starts
    (d_start < the row's family depth): D_cap_base x min(1, d_start / D_base_row) x win x scale. Entries without
    D_cap_base (older data): D_cap x scale (D_cap carries the row's window factor: conservative)."""
    if entry.get("D_cap_base") is None:
        return float(entry["D_cap"]) * float(scale)
    base = float(entry["D_cap_base"])
    if d_start is not None and entry.get("D_base_row"):
        base *= min(1.0, float(d_start) / float(entry["D_base_row"]))
    return base * float(win) * float(scale)


def complete_entry(entry):
    """True when the entry is a COMPLETE certificate of its executed plan: executed stage 0 and every executed stage >= 1
    in one certificate (law v6, offset mixtures) AND the per-segment off-bin law (offbin_seg/3) on the same plan. Its
    D_cap_base certifies the plan without reference to the design family's depth. An entry without the per-segment pass is
    not complete (S1 alone is not per-segment sound) and stays a cap."""
    return (entry.get("stages_ge1") == "proven" and int(entry.get("law_version") or 0) >= 6
            and entry.get("D_raw_seg") is not None and str(entry.get("per_segment") or "").startswith("proven")
            and float(entry["D_cap_base"]) <= float(entry["D_raw_seg"]) * (1.0 + 1e-12))


def family_cap_dropped():
    """VERNIER_N2_FAMILY_CAP = "complete" (default: a complete entry stands alone) | "always" (min with the family value)."""
    v = _os.environ.get("VERNIER_N2_FAMILY_CAP", "complete")
    if v not in ("complete", "always"):
        raise ValueError(f"VERNIER_N2_FAMILY_CAP={v!r}: want 'complete' or 'always'")
    return v == "complete"


def _certificate_adjust_s0(plan_doc, D_cert, d_start=None, scale=1.0, win=1.0):
    """(D, record) for an N2-family plan: the stage-0 / spectra cap step.
    - equal executed geometry and a complete entry (complete_entry): cap_value itself; the family value adds no soundness
      (cap_value keeps the plan's window / layout factors and the scaled-down-start ratio);
    - equal executed geometry (lattice key of the row's certified plan): min(D, cap_value) - proven: the cap certifies
      this executed geometry with the family law; window placement enters only through the per-plan partial-window factor
      (every stage lambda scaled by r_min), applied to the cap exactly as to the family depth;
    - other executed geometry of the same row (moved T, other box / segments / child steps): the loss fraction is not
      proven to transfer; best effort min(D, D_cap x scale, d_start x cap_rel x win x scale) (row's windowed absolute
      cap and the ratio), flagged 'transfer unproven'; 'enforce' refuses (direct certification of the plan needed);
    - no entry for the row: gap (report: recorded; enforce: ValueError)."""
    from . import pr_fidelity as _prf
    if _prf.applies(plan_doc):
        # R15 / R9_FDMT rows (psi-cell family certifiers) carry executed-geometry entries of their own
        return _prf.certificate_adjust(plan_doc, D_cert, d_start=d_start, scale=scale, win=win)
    mode = fidelity_mode()
    if mode == "off" or not applies(plan_doc):
        return float(D_cert), None
    rid = (plan_doc.get("meta") or {}).get("atlas_id")
    try:
        key = lattice_key(plan_doc)
    except Exception as e:  # noqa: BLE001
        key = None
        err = repr(e)[:200]
    rec = {"row": rid, "mode": mode, "key": key, "d_start": d_start, "scale": float(scale), "win": float(win)}
    e0 = _rows().get((rid, key)) if key else None
    f_x = 1.0
    if e0 is None and key:
        e0, f_x, tr = _transfer_entry(rid, key)
        if tr is not None:
            rec["threshold_transfer"] = tr
    if e0 is None and key:
        # law-v2 entry (stage-0 / spectra key): stage 0 proven for this executed stage 0, stages >= 1 stay flagged
        e0 = _rows().get((rid, lattice_key(plan_doc, full=False)))
        if e0 is not None and e0.get("stages_ge1") == "proven":
            e0 = None                     # a full-plan entry never transfers through the short key
    if e0 is not None:
        D_cap = cap_value(e0, d_start, scale, win) * f_x
        alone = family_cap_dropped() and complete_entry(e0) and d_start is not None
        D_out = D_cap if alone else min(float(D_cert), D_cap)
        rec["entry_stages_ge1"] = e0.get("stages_ge1")
        rec["entry_law_version"] = e0.get("law_version")
        rec.update({"verdict": "covered: equal executed geometry", "transfer": "proven", "D_in": float(D_cert),
                    "D_out": D_out, "D_cap": D_cap, "D_cap_base": e0.get("D_cap_base"), "D_s0": e0.get("D_s0"),
                    "D_both": e0.get("D_both"),
                    "rule": "min(D, D_cap_base x min(1, d_start / D_base_row) x window x transfer factors): cap = row D "
                            "certified with executed spectra tables, executed stage-0 law and the off-bin shift law in "
                            "one certificate (offline certification tool)"})
        if alone:
            rec["family_cap"] = "dropped: complete executed-geometry certificate (executed stages + per-segment off-bin law)"
        return D_out, rec
    others = _rows_by_row().get(rid) or []
    if others:
        rec["verdict"] = "executed geometry differs from the row's certified plan: transfer unproven"
        rec["transfer"] = "unproven (direct certification of this plan needed)"
        if mode == "enforce":
            raise ValueError(f"N2 stage-0 fidelity: row {rid} cap certifies another executed geometry (key {key})")
        caps = []
        for e in others:
            caps.append(float(e["D_cap"]) * float(scale))
            if d_start is not None and e.get("cap_rel") is not None:
                caps.append(float(d_start) * float(e["cap_rel"]) * float(win) * float(scale))
        D_out = min([float(D_cert)] + caps)
        rec.update({"D_in": float(D_cert), "D_out": D_out, "D_cap": min(caps)})
        return D_out, rec
    rec["verdict"] = "gap: stage 0 not certified as executed (no executed stage-0 row cap for this row)"
    if key is None:
        rec["error"] = err
    if mode == "enforce":
        raise ValueError(f"N2 stage-0 fidelity: no executed-stage-0 certificate for row {rid} (key {key})")
    return float(D_cert), rec


# ---------------------------------------------------------------------------------------------------------------------
# Stages >= 1 of N2-family plans run child lattices COARSER than the N2 family law
# assumes (COH_SEGCOMB on plan.c's coherent default cell, f step 1/(2 G h); fd / fdd steps 4-50x the family's or
# unresolved; zoom on the default cell). The family stage law fed the executed lattices certifies nothing (a2 ~ 0 in an
# offline audit), so no N2 certificate is proven at stages >= 1 until a sound executed-capture law exists.
STAGES_GE1_VERDICT = ("unproven at stages >= 1: executed child lattices coarser than the N2 family law assumes "
                      "(executed stage-0 audit 2026-12-26); best-effort value, direct certification law pending")


def child_lattice_evidence(plan_doc, params=None, B=1480.0):
    """Per stage >= 1: executed child steps (plan.c derive) vs the N2 family's step bounds (from the design params where
    available: StackSlide f 1 / (gam h); SC f 1 / (P_f G h) or 1 / (N_x h) with xFFT, fd <= 1 / (P_f h_blk T),
    fdd <= 4 / (P_f h_blk T^2); zoom fd <= 0.35 / T^2, fdd <= 0.35 / T^3). ratio > 1: coarser than any family choice;
    'unresolved': the executed child keeps the parent's coordinate where the family refines it."""
    import math as _m
    from . import twins_bank as tb
    out = []
    params = params or {}
    sc_p = list(params.get("subcoh_stages") or [])
    ss_p = list(params.get("ss_stages") or [])
    st0 = plan_doc["stages"][0]
    i_sc = i_ss = 0
    for k in range(1, len(plan_doc["stages"])):
        st = plan_doc["stages"][k]
        g = tb.plan_bank_geom(plan_doc, k)
        spk = {x["id"]: x for x in plan_doc["spectra"]}[st["spectra"]]
        stp = [float(x) for x in g["step"]]
        if not stp[0] > 0:
            stp[0] = float(g["f_bin_hz"])
        h = float(spk.get("T_seg") or st["T"])
        fam = [None, None, None]
        kind = st["combine"]["kind"]
        if kind == "INCOH_DIRECT" and st["spectra"] == st0["spectra"]:
            lab = "ss"
            if i_ss < len(ss_p):
                fam[0] = 1.0 / (float(ss_p[i_ss].get("gam", 1.0)) * h)
            i_ss += 1
        elif kind == "COH_SEGCOMB":
            lab = "sc"
            if i_sc < len(sc_p):
                q = sc_p[i_sc]
                G = int(q.get("G", st["combine"].get("G") or 1)); P_f = float(q.get("P_f", 4.0))
                hb = G * h; T = float(st["L"])
                xf = q.get("use_xfft", True) and P_f * G > 4
                fam[0] = 1.0 / ((1 << int(_m.ceil(_m.log2(max(8.0, P_f * G))))) * h) if xf else 1.0 / (P_f * hb)
                fam[1] = 1.0 / (P_f * hb * T)
                fam[2] = 4.0 / (P_f * hb * T * T)
            i_sc += 1
        elif spk["kind"] == "zoom":
            lab = "zoom"
            T = float(st["T"])
            fam = [1.0 / (4.0 * T), 0.35 / T ** 2, 0.35 / T ** 3]
        else:
            lab = kind
        ratio = []
        for d in range(3):
            if fam[d] is None:
                ratio.append(None)
            elif d > 0 and not stp[d] > 0:
                ratio.append("unresolved")
            else:
                ratio.append(stp[d] / fam[d])
        out.append({"k": k, "stage": lab, "exec_step": stp, "family_bound": fam, "ratio": ratio})
    return out


def certificate_adjust(plan_doc, D_cert, d_start=None, scale=1.0, win=1.0):
    """(D, record) for an N2-family plan: the stage-0 / spectra cap (_certificate_adjust_s0), then the stages >= 1
    verdict: every N2-family plan with child stages is UNPROVEN at stages >= 1: report mode keeps the
    best-effort value and flags the certificate (record 'stages_ge1'); enforce mode refuses (ValueError)."""
    D, rec = _certificate_adjust_s0(plan_doc, D_cert, d_start=d_start, scale=scale, win=win)
    if rec is None or len(plan_doc.get("stages") or []) < 2:
        return D, rec
    from . import pr_fidelity as _prf
    if _prf.applies(plan_doc):
        # R15 / R9_FDMT plans: pr_fidelity's entries are combined certificates of the executed stage 0 AND the executed
        # child stages (offline certification tool); plans without an entry for their own key are already flagged and
        # refused in enforce mode there. The N2-family stages >= 1 verdict does not apply.
        return D, rec
    if rec.get("transfer") == "proven" and rec.get("entry_stages_ge1") == "proven":
        # law v5: the row entry for THIS executed plan (full key incl. every stage >= 1) is one combined certificate of
        # executed stage 0, executed spectra tables, the off-bin shift law (S1) and the executed child stages
        # law v6: + offset mixtures over the executor's per-box lattice shifts (same executed key)
        rec["stages_ge1"] = {"verdict": "proven: combined executed-geometry certificate incl. stages >= 1 (law v%d)"
                                        % int(rec.get("entry_law_version") or 5)}
        return D, rec
    try:
        ev = child_lattice_evidence(plan_doc, (plan_doc.get("meta") or {}).get("params") or _row_params(rec.get("row")))
    except Exception as e:  # noqa: BLE001
        ev = [{"error": repr(e)[:160]}]
    rec["stages_ge1"] = {"verdict": STAGES_GE1_VERDICT, "evidence": ev}
    if rec.get("mode") == "enforce":
        raise ValueError(f"N2 fidelity: certificate of row {rec.get('row')} unproven at stages >= 1 (executed child lattices coarser than the N2 family law)")
    return D, rec


@_ft.lru_cache(maxsize=1)
def _atlas_params():
    out = {}
    for f in ("frontier.jsonl", "frontier_scafix.jsonl", "frontier_twodof.jsonl", "frontier_keep.jsonl"):
        p = _os.path.join(_data_dir(), f)
        if _os.path.exists(p):
            with open(p) as fh:
                for line in fh:
                    r = _json.loads(line)
                    if isinstance(r.get("params"), dict):
                        out.setdefault(r["id"], r["params"])
    return out


def _row_params(rid):
    return _atlas_params().get(rid)
