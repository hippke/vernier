# SPDX-License-Identifier: GPL-3.0-or-later
"""Certificates of the N5 atlas rows of families R15 / R9_FDMT (fdmt_subcoh_zoom plans certified by the psi-cell
family certifiers certify_r15 / certify_r9_fdmt) with stage 0 AND the coherent child stages as EXECUTED.

The family laws model another executor (audit items: P2 statistic, deterministic offsets, L0
straight sums, fdd layers, bin/interbin coin, finer child lattices). An offline certification tool certifies each row once with
the executed stage-0 law (tree / data leaves / one fdd node / random sub-bin rounding / rect kernel / plan threshold),
the off-bin shift law S1 and the executed child stages (vernier.coh_segcomb_law: per-block Lemma C2 on the plan's child
lattices). Row entries (data/pr_s0fdd3_rows.jsonl) are keyed by row and EXECUTED key (exec_key: stage-0 tree, data
segments, fd / fdd lattice, box spans, stage-0 threshold, every child stage's G / N / steps / threshold / dof).
certificate_adjust (called through n2_fidelity for fdmt_subcoh_zoom plans of these families):
  - equal key: min(D, D_cap_base x min(1, d_start / D_base_row) x window x transfer factors) - proven;
  - other key of a row with entries: best effort min(D, D_cap x scale, d_start x cap_rel x win x scale), 'transfer
    unproven' (enforce: refused);
  - no entry: D kept, 'unproven: stage 0 / child stages not certified as executed' (enforce: refused).
Mode: VERNIER_MTF_FIDELITY (report default / enforce / off), as for mtf and N2 plans."""
import functools as _ft
import json as _json
import os as _os

from . import coh_segcomb_law as _csl

ROW_FILE = "pr_s0fdd3_rows.jsonl"
FAMS = ("R15:", "R9:")


def geometry(plan):
    from . import twins_bank as tb
    st = plan["stages"]
    s0 = st[0]
    c = s0["combine"]
    if c["kind"] != "INCOH_TREE" or c.get("variant") not in ("fdmt",):
        raise ValueError(f"stage 0 is {c['kind']}/{c.get('variant')}, not INCOH_TREE fdmt")
    tr = c.get("tree") or {}
    if int(tr.get("G_inc", 1) or 1) != 1 or int(tr.get("Ms", 0) or 0) != 0:
        raise ValueError("pr exec law: G_inc 1 and Ms 0 only")
    sp = {x["id"]: x for x in plan["spectra"]}
    spec = sp[s0["spectra"]]
    if spec["kind"] != "fft_seg" or int(spec.get("P", 2)) != 2 or spec.get("subbin_shift") != "per_segment":
        raise ValueError("pr exec law: stage 0 must read fft_seg P=2 with the per-segment sub-bin shift")
    N = int(s0["N"])
    L = int(tr.get("L", 0))
    if L == 0:
        while (1 << L) < N:
            L += 1
    M = 1 << L
    if N > M:
        raise ValueError("N > 2^L")
    h = float(spec["T_seg"])
    g = tb.plan_bank_geom(plan, 0)
    fb = float(g["f_bin_hz"])
    if abs(fb * 2.0 * h - 1.0) > 1e-9:
        raise ValueError("stage-0 bin is not 1/(2h)")
    lo, hi = tb.box_bounds(plan["box"])
    span_fd, span_fdd = float(hi[1] - lo[1]), float(hi[2] - lo[2])
    step = [float(x) for x in g["step"]]
    if step[2] > 0.0:
        raise ValueError("pr exec law: active stage-0 fdd lattice not modelled")
    if step[1] > 0.0 and abs(step[1] * (M - 1) * h / fb - 1.0) > 1e-9:
        raise ValueError("stage-0 fd step is not f_bin / ((M-1) h)")
    sel = s0["select"]
    if int(sel["dof"]) != 4 * N:
        raise ValueError("stage-0 dof != 4 N")
    children = []
    for k in range(1, len(st)):
        sk = st[k]
        ck = sk["combine"]
        if ck["kind"] != "COH_SEGCOMB":
            raise ValueError(f"stage {k} is {ck['kind']}")
        sk_spec = sp[sk["spectra"]]
        if sk_spec["kind"] != "fstat_seg" or int(sk_spec.get("P", 2)) != 2 or abs(float(sk_spec["T_seg"]) - h) > 1e-9 * h:
            raise ValueError(f"stage {k}: fine spectrum must be fstat_seg P=2 on the stage-0 segments")
        if (sk_spec.get("cols") or {}).get("fd", 1) not in (1, None) or (sk_spec.get("cols") or {}).get("fdd", 1) not in (1, None):
            raise ValueError(f"stage {k}: fine spectrum with columns not modelled")
        G = int(ck["G"])
        Nk = int(sk["N"])
        gk = tb.plan_bank_geom(plan, k)
        stp = [float(x) for x in gk["step"]]
        if not stp[0] > 0:
            raise ValueError(f"stage {k}: no f step")
        selk = sk["select"]
        children.append(dict(k=k, G=G, N=Nk, T=Nk * G * h, t_b=[float(x) for x in _csl.executed_block_times(plan, k)], step_f=stp[0], step_fd=stp[1], step_fdd=stp[2],
                             x=float(selk.get("x") or 0.0), dof=int(selk["dof"]), sel=selk.get("kind")))
    return dict(L_tree=L, M_tree=M, N=N, h=h, f_bin=fb, step_fd=step[1], fd_active=step[1] > 0.0, span_fd=span_fd,
                span_fdd=span_fdd, s_eff=span_fdd, t_centre=float(g.get("t_centre", 0.0)), x0=float(sel["x"]),
                dof0=int(sel["dof"]), children=children, n_stages=len(st))


def exec_key(plan_or_geom):
    """Identity of every executed input of this law (stage-0 tree, data segments, fd / fdd lattice, box spans,
    stage-0 threshold and time centre, every child stage's G / N / steps / threshold / dof / executed block-centre
    times). Equal keys = an entry certifies the plan (window placement enters only through the C-5 factor)."""
    import hashlib
    g = plan_or_geom if "L_tree" in plan_or_geom else geometry(plan_or_geom)

    def tbh(c):
        return hashlib.sha1(",".join("%.3f" % t for t in c["t_b"]).encode()).hexdigest()[:10]
    ch = ",".join("%d/%d/%.6e/%.6e/%.6e/%.6g/%d/%s" % (c["G"], c["N"], c["step_f"], c["step_fd"], c["step_fdd"], c["x"],
                                                       c["dof"], tbh(c)) for c in g["children"])
    return "prs0:L%d:N%d:h%.6g:fd%s:fdd%.6e:sfd%.6e:x%.6g:tc%.6g:ch[%s]" % (
        g["L_tree"], g["N"], g["h"], ("%.6e" % g["step_fd"]) if g["fd_active"] else "one", g["span_fdd"], g["span_fd"],
        g["x0"], g["t_centre"], ch)


def applies(plan_doc):
    m = plan_doc.get("meta") or {}
    return (m.get("shape") == "fdmt_subcoh_zoom" and str(m.get("family") or "").startswith(FAMS)
            and bool(plan_doc.get("stages")) and plan_doc["stages"][0].get("combine", {}).get("kind") == "INCOH_TREE")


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
    """(D, record) for an R15 / R9_FDMT plan (see the module doc)."""
    from . import n2_fidelity as _n2f
    mode = _n2f.fidelity_mode()
    if mode == "off" or not applies(plan_doc):
        return float(D_cert), None
    rid = (plan_doc.get("meta") or {}).get("atlas_id")
    try:
        key = exec_key(plan_doc)
        err = None
    except Exception as e:  # noqa: BLE001
        key, err = None, repr(e)[:200]
    rec = {"row": rid, "mode": mode, "key": key, "d_start": d_start, "scale": float(scale), "win": float(win),
           "law": "executed stage-0 law (PR family) + off-bin shift law S1 + executed child stages (per-block Lemma C2)"}
    e0 = _rows().get((rid, key)) if key else None
    if e0 is not None:
        D_cap = cap_value(e0, d_start, scale, win)
        D_out = min(float(D_cert), D_cap)
        rec.update({"verdict": "covered: equal executed key", "transfer": "proven", "D_in": float(D_cert),
                    "D_out": D_out, "D_cap": D_cap, "D_cap_base": e0["D_cap_base"], "D_s0": e0.get("D_s0"),
                    "D_both": e0.get("D_both")})
        return D_out, rec
    others = _rows_by_row().get(rid) or []
    if others:
        rec["verdict"] = "executed key differs from the row's certified plan: transfer unproven"
        rec["transfer"] = "unproven (direct certification of this plan needed)"
        if mode == "enforce":
            raise ValueError(f"R15/R9 fidelity: row {rid} entries certify another executed key ({key})")
        caps = []
        for e in others:
            caps.append(float(e["D_cap"]) * float(scale))
            if d_start is not None and e.get("cap_rel") is not None:
                caps.append(float(d_start) * float(e["cap_rel"]) * float(win) * float(scale))
        D_out = min([float(D_cert)] + caps)
        rec.update({"D_in": float(D_cert), "D_out": D_out, "D_cap": min(caps)})
        return D_out, rec
    rec["verdict"] = "unproven: stage 0 / child stages not certified as executed (no executed stage-0 entry for this row and key)"
    if err:
        rec["error"] = err
    if mode == "enforce":
        raise ValueError(f"R15/R9 fidelity: no executed-geometry certificate for row {rid} (key {key})")
    return float(D_cert), rec
