# SPDX-License-Identifier: GPL-3.0-or-later
"""Cost-model counts: the per-stage template / child / survivor counts that `price_rows.plan_cost`
prices, kept apart from `planner_shapes.estimate_plan_units`.

Why a separate path: estimate_plan_units' survivor expectations also feed the certificate document (B5 E0_surv_box) and
survivor_bounds / cap_markov_terms. Those must not change in a cost-model package, so the corrections below live here
and are read only by the pricing.

Corrections against the basic de-dup count path:
  (a) list-stage survivors.
      - The correlation-aware survivor model (twins_survivor.conditional_stage_survival) is already a count of distinct templates
        (nearest-parent Voronoi de-duplication, capped at K_k q_k); plan_cost multiplied it by the de-dup row a second
        time.
      - On FFT-grid / rect_fmean banks the cap K_k q_k used the continuum count n_f n_fd n_fdd, which is ~0.5x the
        executor's stage-k drift lattice (plan.c derive). The grid M_k of stagedesc.grid_cells (twins_bank geometry,
        the same one the shared-stage mask covers) replaces it.
      - Children of stage k+1 follow the corrected survivors (m_k per parent unchanged).
      - The same joint-tail law for every list stage (also 'new data' stages, which share L_{k-1} with the parent).
  (b) stage-0 templates: stage0_exact_count (twins_bank = plan.c derive; equal to the executor's count on every
      profiled plan) for every fftgrid / rect_fmean stage 0 with a drift lattice, also with provider columns (ss_chain:
      the continuum count was 0.37-0.50x). Pass samples: the executor reads 2 T_read read_bw per tile (tile band + drift
      halo, _tile_band_components); see pass_samples().
  (c) gapped data (layout given): a stage on a power provider (fft_seg / sc_a) without adapt_dof keeps the plan's x
      while the executor sums only the (segment, detector) terms that hold data, so its null law is chi2(d_act)
      (gap_law.stage_gap_factors dof_miss) and the survivor fraction is Q_{d_act}(x), not q (ss_chain stage 0:
      0.14-0.22 q measured, Q_{d_act}(x) within 3 %). effective_plan() puts d_act into the stage's select for the
      count model only.
"""
import copy
import json
import threading


def _m_per_parent(est, k):
    """Children per stage-(k-1) survivor of the planner's enclosure (estimate_plan_units: child = E_{k-1} m_k)."""
    ps, pp = est["per_stage"][k], est["per_stage"][k - 1]
    ch = float(ps["units"].get("child", 0.0))
    return ch / max(1e-300, float(pp["expected_survivors"])) if ch > 0 else 0.0


def grid_total(plan, k, est, n_tiles):
    """Stage-k grid cells over the whole plan (all tiles): executor geometry on FFT-grid banks, K_full otherwise.

    On per_tile boxes (including age boxes like REF_BOX and braking wedges), sum the executor-step cell count over
    each f-tile's true (w, fd_span, fdd_span) spans instead of multiplying the f_max bounding-rectangle tile count
    by n_tiles (which over-counted by 1.3-4.4x on REF_BOX and 67-325x on braking wedges)."""
    from . import stagedesc as SD
    box = plan.get("box") or {}
    if box.get("rect_at_fmax") == "per_tile":
        st = plan["stages"][k]
        b = st["bank"]
        lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
        if lk in ("fftgrid", "rect_fmean"):
            try:
                import numpy as _np
                from . import planner_shapes as _ps
                from . import twins_bank as _tb
                tc = _ps._tile_band_components(plan)
                w, a, c = _ps.box_tile_spans_np(box, tc["tile_df"])
                g = _tb.plan_bank_geom(plan, k)
                step = list(g["step"])
                if not step[0] > 0:
                    step[0] = g["f_bin_hz"]
                arr = _np.ones_like(w)
                for d, sp in enumerate((w, a, c)):
                    if step[d] > 0:
                        arr = arr * _np.maximum(1.0, sp / step[d])
                return float(arr.sum()), "geom_per_tile"
            except Exception:  # noqa: BLE001
                return float(est["per_stage"][k]["K_full"]), "K_full"
    try:
        M, how = SD.grid_cells(plan, k, est=est, n_tiles=n_tiles)
    except Exception:  # noqa: BLE001
        return float(est["per_stage"][k]["K_full"]), "K_full"
    return float(M) * float(n_tiles), how


# Survivor-count calibration: per transition class (twins_survivor.transition_class) a scale s on the
# per-offset squared correlation (RHO2_SCALE convention), fitted on executor survivor counts stage by stage
# (leave-one-design-out checked). Passed explicitly to
# twins_survivor.conditional_stage_survival(..., rho2_scale=...) without mutating global twins_survivor.RHO2_SCALE
# (thread-safe): estimate_plan_units, the certificate document and survivor_bounds never see it.
RHO2_COUNT = {}
A3STAR_DEDUP = {"a": 1.0710, "b": 2.9028, "c_mu": 0.6}
_RHO2_LOADED = [False]
_RHO2_LOCK = threading.Lock()


def load_rho2(path=None):
    """Load the calibration JSON ({"scales": {class: s}, "a3star_dedup": {...}}) into RHO2_COUNT / A3STAR_DEDUP;
    default data/prices/rho2-countfix.json."""
    from pathlib import Path
    p = Path(path) if path else Path(__file__).parent / "data" / "prices" / "rho2-countfix.json"
    with _RHO2_LOCK:
        if p.exists():
            doc = json.loads(p.read_text())
            scales = doc.get("scales", {})
            RHO2_COUNT.clear()
            RHO2_COUNT.update(scales)
            a3d = doc.get("a3star_dedup")
            if isinstance(a3d, dict) and "a" in a3d and "b" in a3d:
                A3STAR_DEDUP.update({
                    "a": float(a3d["a"]),
                    "b": float(a3d["b"]),
                    "c_mu": float(a3d.get("c_mu", 0.6)),
                })
        _RHO2_LOADED[0] = True
        return dict(RHO2_COUNT)


def dedup_a3star(plan, k):
    """Evaluated (distinct) templates per enumerated child for a3star -> a3star transitions (FIX-PLAN B5).

    Adjacent A3* parents have squared metric distance (3/5) * mu_p -> rho^2 = 1 - c_mu * mu_p.
    Neighbour survival probability p_nbr = P(S_nbr >= a | S_p >= a) = pair_joint_tail(a, a, d_p, d_p, rho^2) / q_p.
    At small mu_p (e.g. 0.05 on high-budget sc_bcc), parents cluster strongly and Minkowski child windows overlap,
    reducing distinct evaluated templates per child as 1 / (a + b * p_nbr^3). Returns None if parent is not a3star.
    """
    from scipy import special
    from . import twins_survivor as TS
    from . import twins_select as TSel
    pr = plan["stages"][k - 1]
    bp = pr["bank"]
    if bp.get("lattice", bp["kind"]) != "a3star":
        return None
    if not _RHO2_LOADED[0]:
        load_rho2()
    with _RHO2_LOCK:
        a_val = float(A3STAR_DEDUP["a"])
        b_val = float(A3STAR_DEDUP["b"])
        c_mu = float(A3STAR_DEDUP["c_mu"])
    mu_p = float(bp.get("mu", 0.25) or 0.25)
    sel = pr["select"]
    d_p = int(sel.get("dof", 4 * int(pr["N"])))
    a = TSel.guarded(float(sel["x"])) if "x" in sel else float(special.chdtri(d_p, float(sel.get("q", 1e-4))))
    qp = float(special.chdtrc(d_p, a))
    if qp <= 0.0:
        return None
    rho2 = max(0.0, min(0.999, 1.0 - c_mu * mu_p))
    p_nbr = min(1.0, TS.pair_joint_tail(a, a, d_p, d_p, rho2) / qp)
    return 1.0 / (a_val + b_val * (p_nbr ** 3))


def _lat(plan, k):
    b = plan["stages"][k]["bank"]
    return b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]


def _cond(plan, k, K_cur, prev_surv, rho2_scale=None):
    """Conditional stage survival with the count-model rho^2 scale of this stage's class. RHO2_COUNT keys:
    '<transition_class>@<lattice of stage k>' (preferred) or '<transition_class>'; rho2_scale (tests / fitting) is
    passed explicitly to twins_survivor.conditional_stage_survival without mutating twins_survivor.RHO2_SCALE."""
    from . import twins_survivor as TS
    if rho2_scale is None:
        if not _RHO2_LOADED[0]:
            load_rho2()
        cls = TS.transition_class(plan, k) if k > 0 else None
        with _RHO2_LOCK:
            v = RHO2_COUNT.get(f"{cls}@{_lat(plan, k)}", RHO2_COUNT.get(cls)) if cls else None
        sc = {cls: float(v)} if v is not None else {}
    else:
        sc = rho2_scale
    return TS.conditional_stage_survival(plan, k, K_cur=K_cur, prev_surv=prev_surv, rho2_scale=sc)


def unique_survivors(plan, k, prev_surv, K_prev, K_cur, rho2_scale=None):
    """Expected number of DISTINCT stage-k templates above the stage-k threshold whose enclosure reaches a stage-(k-1)
    survivor (the executor's de-duplicated survivor count), from the per-offset joint tails.

    With f = prev_surv / K_prev (fraction of stage-(k-1) cells that survived) and q_c the stage-k tail:
      p_near = f p_cond_vor / q_c       P(nearest parent survived | child above threshold)
      p_win  = f mult p_cond_win / q_c  (union over the mult = m_win K_prev / K_cur parents whose window holds the child)
      p_eff  = p_near + (1 - p_near)^2 max(0, p_win - p_near)   (positive-correlation merge), <= 1
      E      = K_cur q_c p_eff
    Same law as conditional_stage_survival's E_surv, but every count comes from one grid (K_prev, K_cur of the
    executor geometry), so p_near is a probability (mixing the box-decoded m_vor with K_full saturates
    at 1); and it is used for every list stage, also 'new data' stages (L_k >= 2 L_{k-1}), which still share
    L_{k-1} of their span with the parent (independence was 9x low on e1600_jagged)."""
    if prev_surv <= 0.0 or K_cur <= 0.0 or K_prev <= 0.0:
        return 0.0
    cs = _cond(plan, k, K_cur, prev_surv, rho2_scale)
    qc = float(cs["q_k"])
    if qc <= 0.0:
        return 0.0
    f = min(1.0, prev_surv / K_prev)
    st = plan["stages"][k]
    m_cap = float(st["bank"].get("m_max", cs["m_win"]) or cs["m_win"])
    m_w = min(m_cap, float(cs["m_win"]))
    mult = max(1.0, m_w * K_prev / K_cur)
    p_near = min(1.0, f * float(cs["p_cond_vor"]) / qc)
    p_win = f * mult * float(cs["p_cond_win"]) / qc
    p_eff = min(1.0, p_near + (1.0 - p_near) ** 2 * max(0.0, p_win - p_near))
    return K_cur * qc * p_eff


POWER_KINDS = ("fft_seg", "sc_a")


_DOF_CACHE = {}
_LAY_IVS = {}


def _layout_intervals(layout, dets):
    """Merged covered intervals per detector, cached per layout object (gap_law._intervals)."""
    from . import gap_law as GL
    key = id(layout)
    hit = _LAY_IVS.get(key)
    if hit is None or hit[0] is not layout:
        if len(_LAY_IVS) > 64:
            _LAY_IVS.clear()
        hit = (layout, {X: GL._intervals(layout, X) for X in layout["detectors"]})
        _LAY_IVS[key] = hit
    return {X: hit[1][X] for X in dets if X in hit[1]}


def stage_dof_act(plan, k, layout, guard=None):
    """gap_law.stage_gap_factors(...)['dof_miss'] without the mismatch / coverage parts (the count model needs only the
    active dof): power providers 2 per (provider segment, detector) term with data, otherwise min(dof per segment,
    2 x detectors with data) per stage segment. Cached per (layout, stage geometry)."""
    from . import gap_law as GL
    guard = GL.EDGE_GUARD_S if guard is None else guard
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    key = (id(layout), json.dumps([plan["data"].get("window_gps"), plan["data"].get("T_read"),
                                   plan["data"].get("detectors"), plan["box"].get("ref_time_gps"),
                                   {x: sp.get(x) for x in ("T_seg", "segments", "read_factor", "emit")},
                                   st["T"], st["N"], st["select"].get("dof")], sort_keys=True, default=str), guard)
    hit = _DOF_CACHE.get(key)
    if hit is not None and hit[0] is layout:
        return hit[1]
    dets = list(plan["data"]["detectors"])
    ivs = _layout_intervals(layout, dets)
    N = int(st["N"])
    dof_seg_full = int(st["select"].get("dof", 4 * N)) / max(1, N)
    power = sp.get("emit", "power") == "power"
    dof = 0
    for (lo, hi, grp) in GL.stage_segments(plan, k):
        if power and len(grp) > 1:
            for (a, b) in grp:
                for X in dets:
                    if X in ivs and GL._covered(ivs[X], a, b, guard)[0] > 0:
                        dof += 2
            continue
        ndet = sum(1 for X in dets if X in ivs and GL._covered(ivs[X], lo, hi, guard)[0] > 0)
        dof += int(min(dof_seg_full, 2 * ndet))
    if len(_DOF_CACHE) > 4096:
        _DOF_CACHE.clear()
    _DOF_CACHE[key] = (layout, int(dof))
    return int(dof)


def effective_plan(plan, layout):
    """Copy of the plan whose stage selects carry the executor's null law on the data layout (count model only):
    power-provider stages without adapt_dof get dof = d_act (gap_law dof_miss) and q = Q_{d_act}(x). None or a
    gap-free layout: the plan itself."""
    if not layout:
        return plan
    from scipy import special
    specs = {s["id"]: s for s in plan["spectra"]}
    out = None
    for k, st in enumerate(plan["stages"]):
        sel = st["select"]
        sp = specs[st["spectra"]]
        if sel.get("adapt_dof") or sp["kind"] not in POWER_KINDS or sp.get("emit", "power") != "power" or "x" not in sel:
            continue
        d_act = stage_dof_act(plan, k, layout)
        d_pl = int(sel.get("dof", 4 * int(st["N"])))
        if d_act <= 0 or d_act >= d_pl:
            continue
        if out is None:
            out = copy.deepcopy(plan)
        s2 = out["stages"][k]["select"]
        s2["dof"] = d_act
        s2["q"] = float(special.chdtrc(d_act, float(sel["x"])))
        s2.pop("q_t", None)
    return out if out is not None else plan


def pass_samples(plan, est=None):
    """Executor pass samples of the whole plan: 2 T_read read_bw per tile (exec counters, all profiled plans within 2 %)."""
    from . import planner_shapes as S
    tc = S._tile_band_components(plan)
    return 2.0 * float(plan["data"]["T_read"]) * float(tc["read_bw"]) * float(tc["n_tiles"])


def stage0_templates(plan, est):
    """Stage-0 templates: the exact bank count where the bank is an fftgrid / rect_fmean drift lattice."""
    from . import planner_shapes as S
    from . import twins_bank as TB
    st = plan["stages"][0]
    b = st["bank"]
    if b["kind"] in ("fftgrid", "rect_fmean") and st["combine"]["kind"] != "MAXPLUS_TRACK":
        try:
            g = TB.plan_bank_geom(plan, 0)
            if g["step"][1] > 0.0 or g["step"][2] > 0.0:
                return float(max(1, S.stage0_exact_count(plan))), "exact"
        except Exception:  # noqa: BLE001
            pass
    return float(est["per_stage"][0]["evaluated"]), "planner"


def plan_counts(plan, est=None, rows=None, mode="countfix", model_surv="unique", layout=None, dedup="row"):
    """Per-stage counts for pricing: list of dicts {k, templates, children, survivors, K_grid, how}.

    mode "pricewm": legacy count path (children from estimate_plan_units, templates = children x dedup, survivors =
    q x templates). mode "countfix": calibrated distinct-template counts (see module doc)."""
    from . import planner_shapes as S
    from . import price_rows as PR
    from . import twins_survivor as TS
    est = est or S.estimate_plan_units(plan)
    if mode != "pricewm":
        plan = effective_plan(plan, layout)
    stages = plan["stages"]
    n_tiles = float(S._tile_band_components(plan)["n_tiles"])
    out = []
    for k, st in enumerate(stages):
        ps = est["per_stage"][k]
        merge = "coherent" if st["combine"]["kind"].startswith("COH") else "incoherent"
        if mode == "pricewm":
            ch = float(ps["units"].get("child", 0.0)) if k > 0 else 0.0
            if k == 0:
                n = float(ps["evaluated"])
            else:
                n = ch * (PR.dedup(rows, merge, ch / max(1.0, out[k - 1]["templates"])) if rows else 1.0)
            q = float(ps["expected_survivors"]) / max(1.0, float(ps["evaluated"]))
            out.append({"k": k, "templates": n, "children": ch, "survivors": q * n, "K_grid": None, "how": "pricewm"})
            continue
        if k == 0:
            n, how0 = stage0_templates(plan, est)
            sel = st["select"]
            q0 = float(sel.get("q", float(ps["expected_survivors"]) / max(1.0, float(ps["evaluated"]))))
            sv0 = n * q0 if st["combine"]["kind"] != "MAXPLUS_TRACK" else float(ps["expected_survivors"])
            out.append({"k": 0, "templates": n, "children": 0.0, "survivors": max(0.0, min(n, sv0)),
                        "K_grid": n, "how": how0})
            continue
        prev = out[k - 1]
        m_k = _m_per_parent(est, k)
        ch = prev["survivors"] * m_k
        dd = dedup_cluster(plan, k) if dedup == "cluster" else None
        if dd is None and _lat(plan, k) == "a3star":
            dd = dedup_a3star(plan, k)
        if dd is None:
            dd = PR.dedup(rows, merge, ch / max(1.0, prev["templates"])) if rows else 1.0
        elif rows and _lat(plan, k) == "a3star":
            # price rows r77: measured / modelled distinct A3* children per stage-(k-1) survivor on reference-host
            # production slices (time-weighted 0.89-0.91 at stage 1 over 28 SC-BCC designs); older rows: none
            rc = PR._match(rows, "count", "a3star_children", "list", "*")
            if rc is not None:
                dd *= float(rc["model"].get("a_ns", 1.0))
        n = ch * dd
        Kg, how = grid_total(plan, k, est, n_tiles)
        if model_surv == "survtwin":
            if TS.stage_is_refinement(plan, k):
                cs = TS.conditional_stage_survival(plan, k, K_prev=float(est["per_stage"][k - 1]["K_full"]), K_cur=Kg,
                                                   prev_surv=prev["survivors"])
                sv, how = float(cs["E_surv"]), "survtwin@" + how
            else:
                sv, how = n * float(ps["expected_survivors"]) / max(1.0, float(ps["evaluated"])), "newdata"
        else:
            sv, how = unique_survivors(plan, k, prev["survivors"], prev["K_grid"], Kg), "unique@" + how
        if rows and k == 1 and st["combine"]["kind"] == "COH_SEGCOMB":
            # price rows r77: executor / modelled stage-1 survivors of the first coherent recombination behind an
            # incoherent stage 0 fall with its G (1.15-1.44 at G = 2, 0.43-0.56 at G = 10-17; 22 SC-BCC designs)
            rc = PR._match(rows, "count", "coh_survivors_k1", "list", "*")
            if rc is not None:
                G = max(1.0, float(st["combine"].get("G", 1)))
                sv *= float(rc["model"].get("a_ns", 1.0)) * G ** float(rc["model"].get("b_ns", 0.0))
        sv = max(0.0, min(sv, n))
        out.append({"k": k, "templates": n, "children": ch, "survivors": sv, "K_grid": Kg, "how": how})
    return out


def dedup_cluster(plan, k):
    """Evaluated (distinct) templates per enumerated child of list stage k, without fitted parameters: stage-(k-1)
    survivors come in clusters along each lattice axis (a neighbour parent one parent step away survives with
    p_d = P(S_n >= a | S_p >= a), the joint tail at the squared overlap of that step); a survivor whose
    neighbour along d also survived adds only min(W_d, r_d) new child cells instead of W_d (W_d window width, r_d
    parent step in child cells). Product over the axes (neighbours along different axes treated as independent):
        dedup = prod_d [(1 - p_d) + p_d min(W_d, r_d) / W_d].
    None when the stage has no rect_window enclosure (the de-dup row is used then)."""
    from scipy import special
    from . import planner_shapes as S
    from . import twins_survivor as TS
    from . import twins_select as TSel
    import numpy as np
    st, pr = plan["stages"][k], plan["stages"][k - 1]
    bk = st["bank"]
    if bk.get("enclosure", "rect_window") != "rect_window" or not bk.get("win"):
        return None
    bx = plan["box"]
    spans = [S.box_bandwidth(bx), S.box_fd_span(bx), S.box_fdd_span(bx)]
    cstep = TS._fast_stage_step(plan, k)
    pstep = TS._fast_stage_step(plan, k - 1)
    sel = pr["select"]
    d_p = int(sel.get("dof", 4 * int(pr["N"])))
    a = TSel.guarded(float(sel["x"])) if "x" in sel else float(special.chdtri(d_p, float(sel.get("q", 1e-2))))
    qp = float(special.chdtrc(d_p, a))
    if qp <= 0.0:
        return None
    specs = {s["id"]: s for s in plan["spectra"]}
    sp_p = specs[pr["spectra"]]
    T_p, L_p, N_p = float(pr["T"]), float(pr["L"]), int(pr["N"])
    n_samp = min(max(1, N_p), 6)
    t_sub = np.array([0.0]) if n_samp == 1 else np.linspace(-0.5 * L_p * (1 - 1 / N_p), 0.5 * L_p * (1 - 1 / N_p), n_samp)
    jitter = 0.5 / (float(sp_p["P"]) * float(sp_p["T_seg"])) if pr["combine"]["kind"] == "INCOH_TREE" else 0.0
    fac = 1.0
    for d, w in enumerate(bk["win"][:3]):
        lo, hi = (int(w[0]), int(w[1])) if isinstance(w, (list, tuple)) else (-int(w), int(w))
        if cstep[d] <= 0 or spans[d] <= 0 or pstep[d] <= 0:
            continue
        W = float(min(hi - lo + 1, max(1.0, spans[d] / cstep[d])))
        if spans[d] / pstep[d] < 2.0 or W <= 1.0:
            continue
        r = pstep[d] / cstep[d]
        dl = [np.zeros(1), np.zeros(1), np.zeros(1)]
        dl[d] = np.array([pstep[d]])
        rho2 = float(np.mean(TS.seg_overlap_sq(*dl, t_sub, T_p, jitter)))
        p = min(1.0, TS.pair_joint_tail(a, a, d_p, d_p, rho2) / qp)
        fac *= (1.0 - p) + p * min(W, r) / W
    return fac
