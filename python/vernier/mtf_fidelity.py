# SPDX-License-Identifier: GPL-3.0-or-later
"""Translation fidelity of mtf plans (N3 MTF family) against the certified family design.

The certificate of an mtf plan is the family certificate of its atlas row (the joint N3 family certifier, offline, on the
design opt_mtf.build_mtf(params) builds). That certificate covers the EXECUTED plan only if every executed stage is at
least as fine as the certified stage. This module compares them stage by stage, as plan_law C-1 does for SC-BCC:

  family_geometry(params)   the certified design's stages (port of opt_mtf.build_mtf + MCFDMTStage / FFTStageN3 /
                            semiops.SCStage geometry; no certifier code): stage 0 (MC-FDMT), the fex FFT stages and the
                            progressive-span SC stages, with block length, block count, span, steps (f, fd, fdd),
                            thresholds, child counts (mcfdmt_core.nchild_general), fine segment h_F and P_s.
  plan_geometry(plan_doc)   the executed stages (twins_bank.plan_bank_geom: the steps the C plan decoder derives).
  check(plan_doc, params)   per-stage verdict. "covered" only if the stage maps 1:1 and, per stage: same block length,
                            block count and span; steps <= the family's on every axis; threshold <= the family's
                            (final stage: <= the certified x_fin); SC stages: fine segment == h_F and P >= P_s.
                            Anything else is a GAP: the family D does not certify the plan; its sound D is the family
                            certifier run on the executed geometry (offline certification tool, exec_stage_spec below).
  exec_stage_spec(plan_doc) the executed geometry in the certifier's terms (fex: M, steps, x; SC: G, T_g, steps, x,
                            sigma of the executed fine provider per C-4), consumed by the offline certification tool.

Stage 0 note: the executor's INCOH_TREE fdd lattice is fixed by the tree (src/exec/plan.c derive: 16 f_bin / dt_span^2,
CS sub-layers m = c2 - mid), not by the design's L0; check() reports it as its own class ('s0_fdd_lattice') because
the family certifier models stage 0 with the design's L0 layers.
"""
import copy
import math

from . import twins_bank as _tb

DAY = 86400.0
YEAR = 365.0 * DAY
B_REF = 1480.0                       # reference box bandwidth (20-1500 Hz)
F0, F1 = 20.0, 1500.0
TAU = 10414008000.0                  # age 330 yr
FDMAX = F1 / TAU
FDDMAX = 5.0 * F1 / TAU ** 2         # k_hi 5
REL = 1e-6


def _chi2_isf(p, dof):
    from scipy import stats
    return float(stats.chi2.isf(p, dof))


def _nchild_general(da, Dfd_a, La, db, Dfd_b, Lb):
    """mcfdmt_core.nchild_general (Lemma H4 child count)."""
    nf = math.floor((da + db) / db + 1e-12) + 1
    r = Dfd_a / Dfd_b
    if abs(r - round(r)) < 1e-9 and round(r) >= 1:
        nfd = int(round(r))
    else:
        nfd = math.floor((Dfd_a + Dfd_b) / Dfd_b + 1e-12) + 1
    nl = Lb // La if La and Lb % La == 0 else math.floor((FDDMAX / La + FDDMAX / Lb) / (FDDMAX / Lb) + 1e-12) + 1
    return nf * nfd * nl


def _cs_m_ints(h0, L_tree, G_inc, M_s, L0, M_last):
    """The family's CS half-tree slope shifts m_int(m_s), m_s = -M_s..M_s (mcfdmt_core.MCFDMTStage: round(m_s d_unit / 2),
    d_unit = Dfdd |t_L| (M_half - 1) h_grp / delta on the stage-0 segment times centred in M_last segments)."""
    if M_s <= 0:
        return [0]
    M_tree = 1 << L_tree
    M = G_inc * M_tree
    o = (M_last - M) // 2
    ts = [(i - (M_last - 1) / 2.0) * h0 for i in range(o, o + M)]
    tb = [sum(ts[b * G_inc:(b + 1) * G_inc]) / G_inc for b in range(M_tree)]
    M_half = M_tree // 2
    t_L = sum(tb[:M_half]) / M_half
    delta = 1.0 / (2.0 * h0)
    d_unit = (FDDMAX / L0) * abs(t_L) * (M_half - 1) * (G_inc * h0) / delta
    return [int(round(ms * d_unit / 2.0)) for ms in range(-M_s, M_s + 1)]


def s0_lattice_verdict(plan_stage0_geom, fam_s0):
    """Stage-0 coverage. The executor runs the INCOH_TREE fdd lattice of the plan (step s, tree Ms, CS shifts
    m_int = m); the family certifies L0 layers with its own CS table. Covered only where the two laws are IDENTICAL
    (offline stage-0 law tool; same cases, same pads):
      R2  plan Ms == family M_s, plan fdd step == FDDMAX / L0, family m_int(m) == m for every m;
      R1  family m_int == 0 for every m (fine layers relabel the coarse tree), plan Ms == 0 and plan fdd step == the
          family's coarse step FDDMAX / L_sub (the family law is then the exec law with case split R_cs).
    Both also need the executor's strips to be the family's: G_inc == 1 (no leaf collapse: the executor computes leaf
    offsets once per strip at its base fd, the family pads a centred strip of M_tree / S_sub) and S_sub == 1 (column
    choice at the middle of an M_tree - 1 strip vs the family's M_tree / S_sub strip).
    Anything else (coarser OR finer steps, other CS tables, one fdd node) needs the executed stage-0 law."""
    if int(fam_s0.get("G_inc", 1)) != 1 or int(fam_s0.get("S_sub", 1)) != 1:
        return False, f"executor strips differ (G_inc {fam_s0.get('G_inc')}, S_sub {fam_s0.get('S_sub')})"
    s = float(plan_stage0_geom["step"][2])
    ms_plan = int((plan_stage0_geom.get("tree") or {}).get("Ms", 0)) if plan_stage0_geom.get("variant") != "fdmt" else 0
    if not s > 0:
        return False, "one fdd node"
    M_s, mi = int(fam_s0["M_s"]), list(fam_s0.get("m_int") or [0])
    if ms_plan == M_s and abs(s / fam_s0["step"][2] - 1.0) <= 1e-9 and mi == list(range(-M_s, M_s + 1)):
        return True, "R2"
    if M_s > 0 and not any(mi) and ms_plan == 0 and abs(s / fam_s0["step_sub"] - 1.0) <= 1e-9:
        return True, "R1"
    return False, f"plan step {s:.4g} Ms {ms_plan} vs family L0 {fam_s0['L']} M_s {M_s} m_int {mi}"


def family_geometry(p):
    """Stages of opt_mtf.build_mtf(p) (pset independent). Returns None where build_mtf returns None.

    Each stage: kind ('s0' | 'fex' | 'sc'), h (segment / block length, s), nblk, span (s), step [f, fd, fdd],
    L (fdd layer count), J (fd count), x (threshold; the final SC stage has x None: Theorem F / x_fin, see check),
    p, nchild (from the previous stage), and for SC stages xf, hF, Ps, n_k."""
    m0, r0 = int(p["m0"]), int(p["r0"])
    h0 = r0 * (2 ** m0) / B_REF
    L_tree, G_inc, S_sub = int(p["L_tree"]), int(p["G_inc"]), int(p["S_sub"])
    M_tree = 1 << L_tree
    if S_sub > M_tree or M_tree % S_sub != 0:
        return None
    M0 = G_inc * M_tree
    T0 = M0 * h0
    if T0 > YEAR * (1.0 + 1e-9) or M0 < 8:
        return None
    T = min(365.0, max(T0 / DAY, float(p["T_d"]))) * DAY
    L0 = max(1, int(math.ceil(FDDMAX / (p["e_fdd0"] * 4.0 / (h0 * T0 * T0)))))
    M_s = int(p.get("M_s", 0))
    if M_s > 0:
        if L_tree < 4:
            M_s = 0
        else:
            R_cs = 2 * M_s + 1
            L0 = R_cs * max(1, int(math.ceil(L0 / float(R_cs))))
    Lz0 = int(p["Lz0"])
    if Lz0 > 1 and L0 < Lz0:
        L0 = Lz0 * int(math.ceil(L0 / Lz0))
        if M_s > 0:
            R_cs = 2 * M_s + 1
            L0 = R_cs * int(math.ceil(L0 / float(R_cs)))
    if M_s > 0:                                            # MCFDMTStage re-rounds L0 to R_cs
        L0 = (2 * M_s + 1) * max(1, int(math.ceil(L0 / float(2 * M_s + 1))))
    d0 = 1.0 / (2.0 * h0)                                  # half-bin grid
    Dfd0 = d0 / ((M_tree - 1) * G_inc * h0)
    J0 = int(math.ceil(FDMAX / Dfd0))
    p0 = float(p["p0"]) if p.get("p0") is not None else None
    stages = [dict(kind="s0", h=h0, nblk=M0, span=T0, step=[d0, Dfd0, FDDMAX / L0], L=L0, J=J0, p=p0,
                   x=None, nchild=None, M_s=M_s, L_tree=L_tree, G_inc=G_inc, S_sub=S_sub, R_cs=2 * M_s + 1,
                   L_sub=L0 // (2 * M_s + 1), step_sub=FDDMAX / (L0 // (2 * M_s + 1)))]
    # fex
    Jp, Lp = J0, L0
    M_max_fft = int(math.floor(T / h0 + 1e-9))
    prev_M = M0
    fex = []
    for fx in sorted(p.get("fex", []), key=lambda q: q["Mf"]):
        Mi = int(round(M0 + fx["Mf"] * max(0, M_max_fft - M0)))
        if Mi <= prev_M or Mi > M_max_fft:
            continue
        Ti = Mi * h0
        Ji = max(Jp, int(math.ceil(FDMAX / (fx["e_fd"] / (h0 * Ti)))))
        if fex:
            Ji = Jp * max(1, int(math.ceil(Ji / Jp)))
        Li = Lp * max(1, int(math.ceil(FDDMAX / (fx["e_fdd"] * 4.0 / (h0 * Ti * Ti)) / Lp)))
        fex.append(dict(M=Mi, gam=int(fx["g"]), J=Ji, L=Li, p=float(fx["p"])))
        Jp, Lp, prev_M = Ji, Li, Mi
    stages[0]["m_int"] = _cs_m_ints(h0, L_tree, G_inc, M_s, L0, max([M0] + [x["M"] for x in fex]))
    for x in fex:
        stages.append(dict(kind="fex", h=h0, nblk=x["M"], span=x["M"] * h0,
                           step=[1.0 / (x["gam"] * h0), F1 / (TAU * x["J"]), FDDMAX / x["L"]],
                           L=x["L"], J=x["J"], p=x["p"], x=None, nchild=None, gam=x["gam"]))
    if p.get("pure_ss", False):
        return dict(stages=stages, h0=h0, T=T, pure_ss=True)
    nseg = int(p["nseg"])
    hF = T / nseg
    Ps = int(p["Ps"])
    st_list = p["st"]
    if not st_list:
        return None
    sfs = sorted([min(1.0, max(0.15, float(x.get("sf", 1.0)))) for x in st_list[:-1]]) + [1.0]
    Gfs = sorted([min(1.0, max(1e-4, float(x["Gf"]))) for x in st_list[:-1]], reverse=True) + [0.0]
    prev_nk, prev_Tg = 0, 0.0
    sc = []
    for idx, (st, sf, Gf) in enumerate(zip(st_list, sfs, Gfs)):
        is_last = idx == len(st_list) - 1
        if is_last:
            nk, G = nseg, 1
        else:
            step = max(2, nseg // 16)
            nk = max(step, min(nseg, int(round(sf * nseg / step)) * step))
            if (nseg - nk) % 2 != 0:
                nk = min(nseg, nk + 1)
            nk = max(nk, prev_nk)
            divs = [d for d in range(1, nk + 1) if nk % d == 0]
            Gr = max(2, min(nk, int(round(nk * Gf))))
            G = min(divs, key=lambda d: abs(math.log(max(1, d) / float(Gr))))
            if G == 1:
                G = 2 if 2 in divs else divs[min(1, len(divs) - 1)]
        Tk = nk * hF
        Tg = Tk / float(G)
        if not is_last and Tg <= prev_Tg * 0.99 and nk == prev_nk:
            return None
        J_req = max(1, int(math.ceil(FDMAX / (st["e_fd"] / (Tk * Tg)))))
        if idx == 0 and not fex:
            J = max(1, J_req)
        else:
            J = Jp * max(1, int(math.ceil(J_req / float(Jp))))
        L = Lp * max(1, int(math.ceil(FDDMAX / (st["e_fdd"] * 16.0 / (Tk * Tk * Tg)) / float(Lp))))
        xf = bool(st.get("xf", False))
        if xf:
            gseg = nk // G
            Nfft = 2 ** max(0, math.ceil(math.log2(max(float(st["g"]), 1.0) * gseg - 1e-9)))
            delta = 1.0 / (Nfft * hF)
        else:
            Nfft = None
            delta = 1.0 / (float(st["g"]) * Tg)
        sc.append(dict(kind="sc", h=Tg, nblk=G, span=Tk, step=[delta, F1 / (TAU * J), FDDMAX / L], L=L, J=J,
                       p=None if is_last else float(st["p"]), x=None, nchild=None, xf=xf, Nfft=Nfft, hF=hF, Ps=Ps,
                       n_k=nk, gam=float(st["g"])))
        Jp, Lp, prev_nk, prev_Tg = J, L, nk, Tg
    for k in range(1, len(sc)):
        if sc[k]["n_k"] == sc[k - 1]["n_k"] and sc[k]["nblk"] == sc[k - 1]["nblk"]:
            return None
    stages += sc
    # thresholds (cert_n3 MTFDesign: chi2 isf of the stage pass probability at 4 x blocks dof; final SC: x_fin)
    for s in stages:
        if s["p"] is not None:
            s["x"] = _chi2_isf(s["p"], 4 * s["nblk"])
    # child counts (MTFDesign._nchild_pair: parent delta_eff for stage 0)
    for a, b in zip(stages[:-1], stages[1:]):
        da = a["step"][0]
        if a["kind"] == "s0":
            # MCFDMTStage.delta_eff = delta + Dfdd/2 <t^2> (t: segment centres within the longest FFT span)
            Ml = max([a["nblk"]] + [s["nblk"] for s in stages if s["kind"] == "fex"])
            o = (Ml - a["nblk"]) // 2
            ts = [((o + i) - (Ml - 1) / 2.0) * h0 for i in range(a["nblk"])]
            da = da + 0.5 * a["step"][2] * sum(t * t for t in ts) / len(ts)
        b["nchild"] = _nchild_general(da, a["step"][1], a["L"], b["step"][0], b["step"][1], b["L"])
    return dict(stages=stages, h0=h0, T=T, hF=hF, nseg=nseg, Ps=Ps, pure_ss=False)


_KIND = {"INCOH_TREE": "s0", "INCOH_DIRECT": "fex", "COH_SEGCOMB": "sc", "COH_DIRECT": "sc"}


def plan_geometry(plan_doc):
    """Executed stage geometry (plan_bank_geom steps; f step 0 -> the provider bin)."""
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    out = []
    for k, st in enumerate(plan_doc["stages"]):
        g = _tb.plan_bank_geom(plan_doc, k)
        sp = specs[st["spectra"]]
        step = [float(x) for x in g["step"]]
        if not step[0] > 0:
            step[0] = float(g["f_bin_hz"])
        kind = st["combine"]["kind"]
        win = st["bank"].get("win")
        nch = None if win is None else (2 * win[0] + 1) * (2 * win[1] + 1) * (2 * win[2] + 1)
        incoh = kind.startswith("INCOH")
        out.append(dict(k=k, combine=kind, variant=st["combine"].get("variant"), kind=_KIND.get(kind, kind),
                        h=float(sp["T_seg"]) if incoh else float(st["T"]), nblk=int(st["N"]), span=float(st["L"]),
                        step=step, x=float(st["select"]["x"]), win=win, nchild=nch, t_centre=float(g.get("t_centre", 0.0)),
                        seg_T=float(sp["T_seg"]), seg_P=sp.get("P"), spec=sp["id"], spec_kind=sp["kind"],
                        G_fine=int(st["combine"].get("G", 1)) if not incoh else None, tree=st["combine"].get("tree")))
    return out


def _rel_gt(a, b, tol=REL):
    return a > b * (1.0 + tol)


def check(plan_doc, params, x_fin=None):
    """Stage-wise fidelity of an mtf plan against its family design. x_fin: the certified final threshold (the atlas
    row's raised x_fin; default the family's final x is unknown here, so the final threshold check needs it).

    Returns {"covered": bool, "gaps": [str], "stages": [per-stage dict], "family": family geometry}."""
    fam = family_geometry(params)
    if fam is None:
        return {"covered": False, "gaps": ["family design does not build"], "stages": [], "family": None}
    fs = fam["stages"]
    ps = plan_geometry(plan_doc)
    gaps, rows = [], []
    if len(fs) != len(ps):
        gaps.append(f"stage count: plan {len(ps)} vs family {len(fs)}")
    for k, (a, b) in enumerate(zip(ps, fs)):
        bad = []
        if a["kind"] != b["kind"]:
            bad.append(f"kind {a['combine']}/{b['kind']}")
        if abs(a["h"] / b["h"] - 1.0) > REL:
            bad.append("block_length")
        if a["nblk"] != b["nblk"]:
            bad.append("block_count")
        if abs(a["span"] / b["span"] - 1.0) > REL:
            bad.append("span")
        ratio = [a["step"][i] / b["step"][i] if b["step"][i] > 0 else None for i in range(3)]
        for i, nm in enumerate(("f", "fd", "fdd")):
            if b["kind"] == "s0" and i == 2:
                continue                                   # stage-0 fdd lattice: s0_lattice_verdict below
            if ratio[i] is not None and ratio[i] > 1.0 + 1e-9:
                bad.append("coarser_" + nm)
        if b["kind"] == "s0":
            ok, why = s0_lattice_verdict(a, b)
            if not ok:
                bad.append("s0_fdd_lattice")
        xb = b["x"] if b["x"] is not None else x_fin
        if xb is None:
            bad.append("final_threshold_unknown")
        elif _rel_gt(a["x"], xb, 1e-9):
            bad.append("threshold_higher")
        if b["kind"] == "sc":
            if abs(a["seg_T"] / b["hF"] - 1.0) > REL:
                bad.append("fine_segment")
            if a["seg_P"] is None or int(a["seg_P"]) < int(b["Ps"]):
                bad.append("fine_P")
        rows.append(dict(k=k, plan=a, family=b, step_ratio=ratio, bad=bad))
        if bad:
            gaps.append(f"k{k}:" + ",".join(bad))
    return {"covered": not gaps, "gaps": gaps, "stages": rows, "family": fam}


def exec_stage_spec(plan_doc, fwide_xfft=1.5):
    """Executed geometry for the family certifier (offline certification tool).

    fex stages (INCOH_DIRECT after stage 0): M = N, steps, x. SC stages (COH_SEGCOMB): G = N blocks of T_g = T,
    contiguous and symmetric about the bank's t_centre (src/exec/plan.c stage_centre), steps, x, and sigma of the
    executed fine provider (plan_law C-4 exec_provider_geom: P, y, z; the sd term x fwide_xfft for the xfft variant,
    as the family does for xf stages)."""
    from . import plan_law as _pl
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    out = {"s0": None, "fex": [], "sc": []}
    for g in plan_geometry(plan_doc):
        if g["kind"] == "s0":
            out["s0"] = dict(k=g["k"], M=g["nblk"], step=g["step"], x=g["x"], tree=g["tree"])
        elif g["kind"] == "fex":
            out["fex"].append(dict(k=g["k"], M=g["nblk"], h=g["h"], step=g["step"], x=g["x"]))
        else:
            sp = specs[g["spec"]]
            geo = _pl.exec_provider_geom(plan_doc, sp)
            fw = fwide_xfft if g["variant"] == "xfft" else 1.0
            sd = fw * math.pi / (float(geo["P"]) * math.sqrt(12.0))
            se = math.pi * geo["y"] / (2.0 * math.sqrt(180.0))
            sz = math.pi * geo["z"] / (6.0 * math.sqrt(448.0))
            sig = math.sqrt((sd + sz) ** 2 + se ** 2)
            out["sc"].append(dict(k=g["k"], G=g["nblk"], Tg=g["h"], step=g["step"], x=g["x"], sig=sig,
                                  variant=g["variant"], fine_T=g["seg_T"], fine_P=g["seg_P"], G_fine=g["G_fine"]))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Stage-0 lattice of the translation (knob mtf_s0, planner_shapes.mtf_s0_mode)
# ---------------------------------------------------------------------------------------------------------------------
S0_MODES = ("native", "family")


def conform_stage0(plan_doc, params, mode="family"):
    """Stage-0 INCOH_TREE lattice (in place). mode "native": unchanged (plan.c derive: 16 f_bin / dt^2, CS sub-layers;
    certified by the executed stage-0 law, row caps data/mtf_s0fdd_rows.jsonl). mode "family": where the family's CS
    table is all zero (its fine layers relabel the coarse tree), stage 0 runs the family's L_sub plain coarse trees:
    tree Ms = 0, explicit bank.step = [0, executor fd step, FDDMAX / L_sub] (plan.c I7a). Its executed law equals the
    family law (s0_lattice_verdict R1), so the family certificate covers stage 0. Only designs whose executor strips are
    the family's (G_inc 1, S_sub 1); all others (and designs with m_int != 0) stay native.
    Returns a record (or None when nothing changed)."""
    if mode == "native":
        return None
    fam = family_geometry(params)
    if fam is None:
        return None
    f0 = fam["stages"][0]
    st = plan_doc["stages"][0]
    if st["combine"]["kind"] != "INCOH_TREE" or f0["M_s"] <= 0 or any(f0["m_int"]):
        return None
    if int(f0.get("G_inc", 1)) != 1 or int(f0.get("S_sub", 1)) != 1:
        return None                                        # executor strips differ: R1 would not cover stage 0
    g = _tb.plan_bank_geom(plan_doc, 0)
    s_fd = float(g["step"][1])
    if not s_fd > 0:
        return None
    native = {"step_fdd": float(g["step"][2]), "Ms": int(st["combine"].get("tree", {}).get("Ms", 0))}
    st["combine"].setdefault("tree", {})["Ms"] = 0
    st["bank"]["step"] = [0.0, s_fd, float(f0["step_sub"])]
    rec = {"mode": mode, "L_sub": int(f0["L_sub"]), "step_fdd": float(f0["step_sub"]), "step_fd": s_fd, "native": native}
    plan_doc.setdefault("meta", {})["s0fdd"] = rec
    return rec


# ---------------------------------------------------------------------------------------------------------------------
# Conformant translation: the executed stages follow the family design stage by stage
# ---------------------------------------------------------------------------------------------------------------------
GEOM_MODES = ("plan", "family")


def conform_family_geometry(plan_doc, params, fex_steps=True):
    """Rewrite an n3_to_plan plan so every SC stage follows the family's SC stage (and the fex stage its fd / fdd steps):

      SC stage k (family G blocks of T_g over the centred progressive span n_k h_F, steps delta / Dfd / Dfdd, pass
      probability p_k):  N = G blocks of G_fine = round(T_g / T_fine) fine segments (T_fine = the plan's fine provider,
      an I10-compatible h0 / 2^m), explicit children step [delta, Dfd, Dfdd], chi2_tail q = p_k at dof 4 G (the
      family's threshold), final stage union_final (sized by conform_plan); windows from the decoded steps
      (conform_windows), so the executed work is the family's (k2: 20-350x fewer children than the old full-span plans).
      fex (INCOH_DIRECT child_batch): explicit step [provider bin, family Dfd, family Dfdd] when fex_steps (the f step stays
      the half-bin provider grid: sc_a spectra are read at their bins).

    Exact fidelity is impossible where the executor fixes a grid (T_fine = h0 / 2^m != h_F, fex f = 1 / (2 h0), stage-0
    lattice), so the plan's depth is the executed-geometry certificate (offline certification tool), never the row D by
    assumption. Returns a dict of what changed; meta.mtffid records the mode."""
    from . import planner_shapes as _ps
    fam = family_geometry(params)
    if fam is None or fam.get("pure_ss"):
        return None
    fs = fam["stages"]
    st_all = plan_doc["stages"]
    n_fex = sum(1 for s in fs if s["kind"] == "fex")
    fam_sc = [s for s in fs if s["kind"] == "sc"]
    plan_kinds = [_KIND.get(st["combine"]["kind"]) for st in st_all]
    if plan_kinds != [s["kind"] for s in fs]:
        return {"applied": False, "reason": f"stage structure {plan_kinds} vs family {[s['kind'] for s in fs]}"}
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    fine = specs.get("fine")
    if fine is None:
        return {"applied": False, "reason": "no fine provider"}
    T_fine = float(fine["T_seg"])
    n_fine = int(fine["segments"]["count"])
    changes = {"applied": True, "T_fine": T_fine, "stages": {}}
    if fex_steps:
        for i in range(n_fex):
            k = 1 + i
            st, fx = st_all[k], fs[k]
            g = _tb.plan_bank_geom(plan_doc, k)
            f_step = float(g["step"][0]) if g["step"][0] > 0 else float(g["f_bin_hz"])
            new = [f_step, float(fx["step"][1]), float(fx["step"][2])]
            st["bank"]["step"] = new
            changes["stages"][k] = {"fex_step": new}
    for j, fsc in enumerate(fam_sc):
        k = 1 + n_fex + j
        st = st_all[k]
        is_final = k == len(st_all) - 1
        G_fine = max(1, int(round(fsc["h"] / T_fine)))
        N = int(fsc["nblk"])
        if N * G_fine > n_fine:                    # the read window holds n_fine fine segments
            G_fine = max(1, n_fine // N)
        T = G_fine * T_fine
        st["T"], st["N"], st["L"] = float(T), int(N), float(N * T)
        st["spectra"] = "fine"
        st["combine"] = {"kind": "COH_SEGCOMB", "variant": "rec", "G": int(G_fine)}
        b = st["bank"]
        b.update({"kind": "children", "lattice": "fftgrid", "shift": "uniform_cell", "enclosure": "rect_window",
                  "step": [float(x) for x in fsc["step"]], "win": [1, 1, 1], "m_max": 27})
        for key in ("metric", "mu"):
            b.pop(key, None)
        dof = 4 * N
        if is_final:
            st["select"] = {"kind": "union_final", "dof": int(dof), "alpha": float(st["select"].get("alpha", 0.01)),
                            "x": float(dof)}
        else:
            q = float(fsc["p"])
            sel = st["select"]
            sel.update({"kind": "chi2_tail", "dof": int(dof), "q": q, "x": float(_ps._chi2_threshold(dof, q))})
        changes["stages"][k] = {"N": N, "G_fine": G_fine, "T": T, "T_g_family": fsc["h"], "step": fsc["step"]}
    _ps.conform_windows(plan_doc)
    for j, fsc in enumerate(fam_sc):                # xfft / rec on the final windows (FIX-PLAN B3 rule)
        k = 1 + n_fex + j
        st = st_all[k]
        st["combine"]["variant"] = _ps.choose_segcomb_variant(
            "mtf", int(st["combine"]["G"]), int(st["N"]), is_final=(k == len(st_all) - 1),
            m_max=int(st["bank"].get("m_max", 1)), xf_flag=bool(fsc.get("xf")), lattice="fftgrid",
            objective=(plan_doc.get("cost") or {}).get("objective", "b_incl"))
    meta = plan_doc.setdefault("meta", {})
    meta["mtffid"] = {"geom": "family", "fex_steps": bool(fex_steps), "T_fine": T_fine}
    return changes


# ---------------------------------------------------------------------------------------------------------------------
# Certificate hook: family D only where the executed geometry is covered, else the stored executed-geometry certificate
# ---------------------------------------------------------------------------------------------------------------------
import functools as _ft
import hashlib as _hl
import json as _json
import os as _os

FIDELITY_MODES = ("off", "report", "enforce")
EXEC_CERT_FILE = "mtf_exec_cert.jsonl"


def fidelity_mode():
    """VERNIER_MTF_FIDELITY: "report" (default: the certificate records the verdict; a stored executed-geometry
    certificate of this exact plan geometry caps D) | "enforce" (a gap without such a certificate is not certifiable) |
    "off" (no check)."""
    m = _os.environ.get("VERNIER_MTF_FIDELITY", "report")
    return m if m in FIDELITY_MODES else "report"


def _data_dir():
    return _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "data")


@_ft.lru_cache(maxsize=1)
def _atlas_mtf_rows():
    rows = {}
    for f in ("frontier.jsonl", "frontier_scafix.jsonl"):
        p = _os.path.join(_data_dir(), f)
        if not _os.path.exists(p):
            continue
        with open(p) as fh:
            for line in fh:
                r = _json.loads(line)
                if r.get("shape") == "mtf" and isinstance(r.get("params"), dict):
                    rc = r.get("recert") or {}
                    ca = r.get("cert_audit") or {}
                    rows[r["id"]] = {"params": r["params"], "D": r.get("D"),
                                     "x_fin": rc.get("x_fin") or ca.get("x_fin_new"),
                                     # the stored plan (signature of the plan a row-level
                                     # certificate certified) and the row's window record (family depth)
                                     "plan": r.get("plan"), "window_antenna": r.get("window_antenna")}
    return rows


@_ft.lru_cache(maxsize=1)
def _exec_certs():
    out = {}
    p = _os.path.join(_data_dir(), EXEC_CERT_FILE)
    if _os.path.exists(p):
        with open(p) as fh:
            for line in fh:
                if line.strip():
                    r = _json.loads(line)
                    out[(r["row"], r["sig"])] = r
    return out


S0_ROW_FILE = "mtf_s0fdd_rows.jsonl"


@_ft.lru_cache(maxsize=1)
def _s0_rows():
    """Row-level stage-0 caps: {(row, stage-0 lattice key): entry}. Entry D_s0 = the row's D with stage 0 certified
    on the executed lattice of the row's stored plan (offline stage-0 law tool, split k; stages >= 1 = family design):
    D_row x D_joint(exec stage 0) / D_joint(recert)."""
    out = {}
    p = _os.path.join(_data_dir(), S0_ROW_FILE)
    if _os.path.exists(p):
        with open(p) as fh:
            for line in fh:
                if line.strip():
                    r = _json.loads(line)
                    out[(r["row"], r["lattice_key"])] = r
    return out


def s0_lattice_key(plan_doc):
    """Stage-0 lattice identity for the row-level caps: tree L / G_inc / Ms, fdd step (10 digits) or 'one node'."""
    from . import twins_bank as _tbk
    st = plan_doc["stages"][0]
    g = _tbk.plan_bank_geom(plan_doc, 0)
    tr = st["combine"].get("tree", {})
    ms = int(tr.get("Ms", 0)) if st["combine"].get("variant") != "fdmt" else 0
    s = float(g["step"][2])
    return f"L{int(tr.get('L', 0))}G{int(tr.get('G_inc', 1))}Ms{ms if s > 0 else 0}:" + (f"{s:.10g}" if s > 0 else "one_node")


def _round_sig(v, n=10):
    if isinstance(v, float):
        return float(f"{v:.{n}g}")
    if isinstance(v, (list, tuple)):
        return [_round_sig(x, n) for x in v]
    if isinstance(v, dict):
        return {k: _round_sig(x, n) for k, x in sorted(v.items())}
    return v


def exec_signature(plan_doc):
    """sha256 over the executed-geometry certifier inputs (exec_stage_spec: stage-0 M / x, fex M / h / steps / x, SC
    G / T_g / steps / x / sigma, 10 significant digits). Equal signatures = the same executed-geometry certificate."""
    spec = exec_stage_spec(plan_doc)
    core = {"s0": {"M": spec["s0"]["M"], "x": spec["s0"]["x"], "step": spec["s0"]["step"],
                   "Ms": int((spec["s0"].get("tree") or {}).get("Ms", 0))},
            "fex": [{k: e[k] for k in ("M", "h", "step", "x")} for e in spec["fex"]],
            "sc": [{k: e[k] for k in ("G", "Tg", "step", "x", "sig")} for e in spec["sc"]]}
    return _hl.sha256(_json.dumps(_round_sig(core), sort_keys=True).encode()).hexdigest()[:20]


# Final-threshold transfer. The last digits of a plan's final threshold depend on the survivor bounds of its sizing, not on
# what is executed otherwise, so a certificate of the same executed geometry at a slightly different final threshold is
# used as follows (both monotone facts of the 4-dof final statistic, tests/unit/test_threshold_transfer.py):
#   plan x <= certified x:                    the certificate holds (P(2F < x) grows with x);
#   plan x <= certified x (1 + X_UP_REL):     depth x X_UP_D: P(chi'^2_4(lam / X_UP_D^2) < x (1 + X_UP_REL)) <=
#                                             P(chi'^2_4(lam) < x) for every lam, for thresholds of 60 to 200.
X_UP_REL, X_UP_D = 1.6e-5, 1.0 - 5.0e-5


def threshold_transfer(x_plan, x_cert, dof=4):
    """Depth factor (1.0 or X_UP_D) with which a certificate at final threshold x_cert covers x_plan, else None."""
    if x_plan <= x_cert * (1.0 + 1e-12):
        return 1.0
    if int(dof) == 4 and 60.0 <= x_cert <= 200.0 and x_plan <= x_cert * (1.0 + X_UP_REL):
        return X_UP_D
    return None


def geometry_signature(plan_doc):
    """(exec_signature without the final threshold, final threshold, final dof)."""
    p = copy.deepcopy(plan_doc)
    sel = p["stages"][-1]["select"]
    x, sel["x"] = float(sel["x"]), 0.0
    return exec_signature(p), x, int(sel.get("dof") or 4 * int(p["stages"][-1]["N"]))


_GEOM = [None, {}]


def _exec_certs_geom():
    """{(row, sig_geom): [entries]} of the plan-level certificates that record their final threshold."""
    certs = _exec_certs()
    if _GEOM[0] is not certs:
        out = {}
        for e in certs.values():
            if e.get("sig_geom") and e.get("x_fin"):
                out.setdefault((e["row"], e["sig_geom"]), []).append(e)
        _GEOM[:] = [certs, out]
    return _GEOM[1]


def _transfer_entry(rid, plan_doc):
    """(entry with its depths scaled, note) of the best certificate that covers the plan up to the final threshold."""
    if not any(k[0] == rid for k in _exec_certs_geom()):
        return None, None
    sg, x, dof = geometry_signature(plan_doc)
    best = None
    for e in _exec_certs_geom().get((rid, sg), []):
        f = threshold_transfer(x, float(e["x_fin"]), dof)
        if f is not None and (best is None or f * _cap_base(e) > best[0]):
            best = (f * _cap_base(e), f, e)
    if best is None:
        return None, None
    _, f, e = best
    e2 = {**e, "D_exec": math.floor(float(e["D_exec"]) * f * 1e4) / 1e4}
    if e.get("D_exec_full") is not None:
        e2["D_exec_full"] = float(e["D_exec_full"]) * f
    return e2, {"x_cert": float(e["x_fin"]), "x_plan": x, "factor_D": f}


@_ft.lru_cache(maxsize=512)
def _row_cert_signature(rid, geom):
    """exec_signature of the plan a row-level certificate certified: the row's stored plan (geom 'plan') or its
    family-geometry retranslation (geom 'family'); None if it cannot be rebuilt."""
    row = _atlas_mtf_rows().get(rid)
    if row is None or not isinstance(row.get("plan"), dict):
        return None
    try:
        p = row["plan"] if geom == "plan" else retranslate(row["plan"], row["params"])
        return exec_signature(p)
    except Exception:  # noqa: BLE001
        return None


def _cap_base(ec):
    """Pre-window value of a stored executed-geometry certificate: D_exec_full / sqrt(r_min_plan) (unfloored)."""
    full = ec.get("D_exec_full")
    full = float(full) if full is not None else float(ec["D_exec"])
    r = float(ec.get("r_min_plan") or 1.0)
    return full / math.sqrt(r) if r > 0 else full


def certificate_adjust(plan_doc, D_cert, win=None, d_start=None):
    """(D, record) for an mtf plan's certificate. Covered plans keep D. A gap takes min(D, D_exec) from a stored
    executed-geometry certificate of this plan geometry (data/mtf_exec_cert.jsonl, offline certification tool; exact plan
    signature first, else the row-level certificate of the row's stored plan in the same geometry mode); without one,
    'report' keeps D and records the gap, 'enforce' raises ValueError (fail closed)."""
    mode = fidelity_mode()
    if mode == "off":
        return float(D_cert), None
    rid = (plan_doc.get("meta") or {}).get("atlas_id")
    row = _atlas_mtf_rows().get(rid)
    if row is None:
        rec = {"verdict": "no family params", "row": rid, "mode": mode}
        if mode == "enforce":
            raise ValueError(f"mtf fidelity: no family design for atlas row {rid}")
        return float(D_cert), rec
    chk = check(plan_doc, row["params"], x_fin=row["x_fin"])
    if chk["covered"]:
        return float(D_cert), {"verdict": "covered", "row": rid, "mode": mode}
    sig = exec_signature(plan_doc)
    ec = _exec_certs().get((rid, sig))
    rec = {"verdict": "gap", "row": rid, "mode": mode, "gaps": chk["gaps"], "sig": sig}
    if ec is None:
        ec, tr = _transfer_entry(rid, plan_doc)
        if tr is not None:
            rec["threshold_transfer"] = tr
    if ec is None:
        # row level: the executed-geometry certificate of the row's stored plan on the reference box in this plan's
        # geometry mode (old generic translation or family geometry); it transfers to other boxes exactly as the row D
        # does (same stages, per-tile boxes evaluate a subset of the templates, thresholds are not lowered)
        geom = ((plan_doc.get("meta") or {}).get("mtffid") or {}).get("geom") or "plan"
        ec = _exec_certs().get((rid, "row:" + geom))
        if ec is not None:
            rec["exec_cert_level"] = "row:" + geom
    if ec is not None and any(g.startswith("k0:") and "s0_fdd_lattice" in g for g in chk["gaps"]) \
            and not str(ec.get("stage0", "")).startswith("exec law"):
        # A certificate that models stage 0 with the family's L0 layers does not cover a plan whose stage-0
        # lattice differs (s0_lattice_verdict); only executed-stage-0 certificates (offline stage-0 law tool) count
        rec["ignored_exec_cert"] = {"D_exec": ec.get("D_exec"), "stage0": ec.get("stage0", "family model")}
        ec = None
    s0_gap = any(g.startswith("k0:") and "s0_fdd_lattice" in g for g in chk["gaps"])
    if ec is None and s0_gap:
        # No executed-geometry certificate of this plan; cap with the row-level stage-0 certificate of the same
        # stage-0 lattice (stage 0 on the executed lattice, stages >= 1 = family design). Stages >= 1 keep the gap
        # handling below (report: recorded; enforce: refused).
        e0 = _s0_rows().get((rid, s0_lattice_key(plan_doc)))
        if e0 is not None:
            D0 = min(float(D_cert), float(e0["D_s0"]))
            rec["s0_cert"] = {"D_s0": float(e0["D_s0"]), "split": e0.get("split"), "D_in": float(D_cert), "D_out": D0,
                              "rule": "min(D, row D with stage 0 on the executed lattice) (offline certification tool)"}
            D_cert = D0
            if all(g == "k0:s0_fdd_lattice" for g in chk["gaps"]):
                return D0, rec                             # stage 0 was the only gap: covered by the stage-0 certificate
        elif mode == "enforce":
            raise ValueError(f"mtf fidelity: stage-0 lattice not covered and no stage-0 certificate (row {rid})")
        else:
            rec["s0_cert"] = None
    if ec is not None:
        # A stored certificate certifies ONE executed geometry (exec_signature). Equal
        # signature -> proven: cap = pre-window value (unfloored) x this plan's partial-window antenna factor `win` (window
        # placement enters only through that factor, every stage lambda scaled by r_min), lowered by d_start / D_family_row on scaled-down
        # starts. Row-level certificate of ANOTHER executed geometry -> transfer unproven: best effort
        # min(D, D_exec, D x D_exec / D_row), flagged; 'enforce' refuses (direct certification of the plan needed).
        level = rec.get("exec_cert_level")
        same = (level is None) or (_row_cert_signature(rid, level.split(":", 1)[1]) == sig)
        if same and win is not None:
            cap = _cap_base(ec) * float(win)
            if level and d_start is not None:
                wa = row.get("window_antenna") if isinstance(row.get("window_antenna"), dict) else None
                d_fam = float(wa["D_family"]) if (wa and wa.get("D_family")) else float(row.get("D") or 0.0)
                if d_fam > 0:
                    cap *= min(1.0, float(d_start) / d_fam)
            D_new = min(float(D_cert), cap)
            rec["transfer"] = "proven (equal executed signature)"
            rec["cap"] = cap
        else:
            D_new = min(float(D_cert), float(ec["D_exec"]))
            if level and row.get("D"):
                rho = float(ec["D_exec"]) / float(row["D"])
                if rho < 1.0:
                    D_new = min(D_new, float(D_cert) * rho)
                rec["cap_rel"] = rho
            if not same:
                rec["transfer"] = "unproven: the row-level certificate certifies another executed geometry"
                if mode == "enforce":
                    raise ValueError(f"mtf fidelity: row {rid} certificate certifies another executed geometry (sig {sig})")
        rec.update({"exec_cert": {"D_exec": float(ec["D_exec"]), "D_joint_exec": ec.get("D_joint_exec"),
                                  "kappa_min": ec.get("kappa_min"), "r_min_plan": ec.get("r_min_plan"),
                                  "stage0": ec.get("stage0", "family model"), "law": ec.get("law"),
                                  "per_segment": ec.get("per_segment"), "pass": ec.get("pass")},
                    "D_in": float(D_cert), "D_out": D_new,
                    "rule": "min(D, family certifier on the executed geometry) (offline certification tool)"})
        return D_new, rec
    if mode == "enforce":
        raise ValueError(f"mtf fidelity gap without an executed-geometry certificate (row {rid}, sig {sig}): "
                         + "; ".join(chk["gaps"][:4]))
    rec["exec_cert"] = None
    rec["note"] = "the family D does not cover the executed geometry and no executed-geometry certificate is stored"
    return float(D_cert), rec


def retranslate(plan_doc, params, alpha=0.01, rank_only=False, fex_steps=True):
    """A copy of an existing mtf plan (atlas template, figure plan) with the family geometry (conform_family_geometry),
    re-conformed (windows, children, final threshold, caps, de-chirp guard). Returns the input unchanged if the
    stage structure does not map."""
    import copy as _copy
    from . import planner_shapes as _ps
    p = _copy.deepcopy(plan_doc)
    ch = conform_family_geometry(p, params, fex_steps=fex_steps)
    if not ch or not ch.get("applied"):
        return plan_doc
    _ps.conform_plan(p, alpha=alpha, size_final=True, rank_only=rank_only)
    return p
