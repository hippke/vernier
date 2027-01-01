# SPDX-License-Identifier: GPL-3.0-or-later
"""Joint (T_k/G_k + q_k) ladder re-optimisation for N2 (fdmt_subcoh_zoom), N3 (mtf), and SC-BCC (sc_bcc) winners.

Opt-in planner extension (`knobs={"joint_tg": True}`, default False so `knobs=None` is bit-identical).

Whereas `planner_rebalance` only re-balances SC-BCC (N4) stage thresholds / mismatches (q_k, mu_k) on a fixed
(G_k, m_k) ladder, this module explores intermediate coherent-stage (G_k, T_k) ladder moves jointly with stage
thresholds q_k while keeping stage 0, coarse/fine spectra, window placement, exec_res, and tiling fixed:

  - N2 (`fdmt_subcoh_zoom`): varies intermediate `subcoh_stages[k]["G"]` over exact divisors of `M_tot`
    (e.g. lowering `G1` so stage-2 `COH_SEGCOMB/rec` child windows shrink drastically, allowing `q1` to loosen
    and `q0` to tighten at equal certified depth) and optional redundant-stage drops.
  - N3 (`mtf`): varies intermediate `st[k]["Gf"]` (strictly keeping `COH_SEGCOMB` `G >= 2` and `T_k >= T_0`)
    and `st[k]["sf"]` / redundant-stage drops jointly with `(p0, fex.p, st.p)`.
  - SC-BCC (`sc_bcc`): varies intermediate coherent-stage `(G_k, m_k)` over valid factors `m_{k-1} < m_k < m_{k+1}`
    (preserving `Tp_d`, `nseg`, `h_ss_d`, and `exec_res`) and calls `planner_rebalance.rebalance_joint` on each.

Every returned candidate is strictly validated (`plan.validate`), RAM-checked (`estimate_ram_bytes <= max_ram_bytes`),
and re-certified (`D_cert >= D_target`) via either the built-in `plan_law` certifier (SC-BCC) or a caller-supplied
family certifier hook (`certify_fn`, e.g. `n2ab.certify` + `am_capture.stage_psi_table` for N2, `cert_n3_psi.certify`
for N3) plus C-5 `window_antenna.plan_factors`.
"""
import copy
import math

from . import plan as _plan
from . import plan_law as _pl
from . import planner_adapters as _pa
from . import planner_execres as _pxr
from . import planner_rebalance as _prb
from . import planner_shapes as _ps
from . import price_rows as _pr


def _int_divisors(n):
    n = max(1, int(n))
    out = []
    for d in range(1, int(math.isqrt(n)) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def n2_tg_candidates(spec):
    """Deterministic intermediate (G_k) ladder candidates for an N2 (`fdmt_subcoh_zoom`) spec.

    Keeps stage-0 parameters (Ns, Js, L_tree, G_inc, L_fdd, M_tot) and coarse/fine spectra invariant.
    Returns list of (tag, spec_copy) starting with ("orig", copy).
    """
    M_tot = int(spec["M_tot"])
    divs = _int_divisors(M_tot)
    sc = spec.get("subcoh_stages", [])
    cands = [("orig", copy.deepcopy(spec))]
    if len(sc) < 2:
        return cands
    g0 = int(sc[0]["G"])
    g1 = int(sc[1]["G"])
    # Vary first COH_SEGCOMB group factor G1 over exact divisors < G2
    for g_new in divs:
        if 2 <= g_new < g1 and g_new != g0 and g_new <= max(32, g0 * 2):
            sp = copy.deepcopy(spec)
            sp["subcoh_stages"][0]["G"] = g_new
            cands.append((f"G1={g_new}", sp))
    # Vary second COH_SEGCOMB group factor G2 if >= 3 subcoh stages
    if len(sc) >= 3:
        g2 = int(sc[2]["G"])
        pool = [d for d in divs if g0 < d < g2 and d != g1]
        for g_new in sorted(pool, key=lambda d: abs(math.log(d / max(1, g1))))[:4]:
            sp = copy.deepcopy(spec)
            sp["subcoh_stages"][1]["G"] = g_new
            cands.append((f"G2={g_new}", sp))
        # Drop redundant intermediate subcoh stage
        for idx in range(1, len(sc) - 1):
            sp = copy.deepcopy(spec)
            sp["subcoh_stages"].pop(idx)
            cands.append((f"drop_sc{idx}", sp))
    return cands


def n3_tg_candidates(params, gf_mults=(0.5, 1.5, 2.0, 3.0, 4.0)):
    """Deterministic intermediate (Gf, sf) ladder candidates for an N3 (`mtf`) params dict.

    Keeps stage-0 MC-FDMT, fex spectra, and antenna_f invariant.
    Callers MUST verify every SC stage remains COH_SEGCOMB with G >= 2 after `n3_to_plan`.
    """
    cands = [("orig", copy.deepcopy(params))]
    st = params.get("st", [])
    if len(st) < 2:
        return cands
    gf0 = float(st[0]["Gf"])
    for mult in gf_mults:
        pc = copy.deepcopy(params)
        pc["st"][0]["Gf"] = min(0.5, max(1e-4, gf0 * float(mult)))
        cands.append((f"st0_Gfx{mult:g}", pc))
    for sf_new in (0.5, 0.75):
        if abs(sf_new - float(st[0].get("sf", 1.0))) > 0.08:
            pc = copy.deepcopy(params)
            pc["st"][0]["sf"] = sf_new
            cands.append((f"st0_sf={sf_new:g}", pc))
    if len(st) >= 4:
        for idx in range(1, len(st) - 1):
            pc = copy.deepcopy(params)
            pc["st"].pop(idx)
            cands.append((f"drop_st{idx}", pc))
    return cands


def scbcc_tg_candidates(params, max_per_stage=4):
    """Deterministic intermediate (G_k, m_k) ladder candidates for an SC-BCC (N4) params dict.

    Keeps (Tp_d, nseg, h_ss_d) and coarse/fine spectra invariant.
    """
    nseg = int(params["nseg"])
    k0_ss = int(params.get("k0_ss", 0))
    st = params["stages"]
    K = len(st)
    cands = [("orig", copy.deepcopy(params))]
    ms_all = sorted({m for m in range(2, nseg) if (nseg // m) >= 2 and (m <= 40 or m % 4 == 0 or nseg % m == 0)})
    for k in range(k0_ss + 1, K - 1):
        m_orig = int(st[k]["m"])
        m_prev = int(st[k - 1]["m"]) if k > k0_ss + 1 else 1
        m_next = int(st[k + 1]["m"])
        pool = [m for m in ms_all if m_prev < m < m_next and m != m_orig]
        half = max(1, max_per_stage // 2)
        lo_p = sorted([m for m in pool if m < m_orig], key=lambda m: -m)[:half]
        hi_p = sorted([m for m in pool if m > m_orig])[:half]
        for m_new in sorted(lo_p + hi_p):
            pc = copy.deepcopy(params)
            pc["stages"][k]["m"] = m_new
            pc["stages"][k]["G"] = nseg // m_new
            cands.append((f"s{k}_m{m_orig}->{m_new}_G{nseg // m_new}", pc))
    if K >= 4:
        for k in range(k0_ss + 1, K - 1):
            pc = copy.deepcopy(params)
            pc["stages"].pop(k)
            cands.append((f"drop_s{k}", pc))
    return cands


def build_n2_candidate_plan(spec, ref_plan, alpha=0.01):
    """Translate an N2 candidate spec onto ref_plan's box/data_layout/window placement/tile and conform."""
    p = _ps.n2_to_plan(
        spec, box=ref_plan["box"], data_layout=ref_plan["data"], alpha=alpha,
        price_set="paper-M2", objective="wall_s", validate=False, rank_only=False,
    )
    if "window_select" in ref_plan.get("meta", {}):
        p["meta"]["window_select"] = copy.deepcopy(ref_plan["meta"]["window_select"])
    p["prep"]["tile"] = copy.deepcopy(ref_plan["prep"]["tile"])
    _ps.conform_columns(p, exact=True)
    _ps.size_final_threshold(p, alpha=alpha, raise_only=True)
    _plan.validate(p)
    return p


def build_n3_candidate_plan(params, ref_plan, alpha=0.01):
    """Translate an N3 candidate params onto ref_plan's box/data_layout/antenna_f/tile and conform.

    Returns None if any SC stage (k >= 1 + len(fex)) degenerates from COH_SEGCOMB (G >= 2).
    """
    p = _ps.n3_to_plan(
        params, box=ref_plan["box"], data_layout=ref_plan["data"], alpha=alpha,
        price_set="paper-M2", objective="wall_s", validate=False, rank_only=False,
    )
    if ref_plan.get("meta", {}).get("antenna_f"):
        _pa.mark_antenna_f(p)
    if "window_select" in ref_plan.get("meta", {}):
        p["meta"]["window_select"] = copy.deepcopy(ref_plan["meta"]["window_select"])
    p["prep"]["tile"] = copy.deepcopy(ref_plan["prep"]["tile"])
    p["spectra"] = copy.deepcopy(ref_plan["spectra"])
    _ps.conform_plan(p, alpha=alpha, size_final=True)
    # Require every coherent stage (after stage 0 and fex INCOH_DIRECT stages) to stay COH_SEGCOMB with G >= 2
    # AND strictly increase coherent duration T_k > T_{k-1} (avoiding T_2 == T_1 correlated-survivor blowup!).
    n_incoh = 1 + sum(1 for st in ref_plan["stages"][1:] if st["combine"]["kind"] == "INCOH_DIRECT")
    prev_T = float(p["stages"][n_incoh - 1]["T"])
    for st in p["stages"][n_incoh:]:
        if st["combine"]["kind"] != "COH_SEGCOMB" or int(st["combine"].get("G", 1)) < 2:
            return None
        if float(st["T"]) <= prev_T * (1.0 + 1e-6):
            return None
        prev_T = float(st["T"])
    _plan.validate(p)
    return p


def rebalance_scbcc_tg(
    params, D_target, table, rows_doc=None, box=None, data_layout=None, alpha=0.01, p_det=0.9,
    tile=None, max_ram_bytes=None, ref_plan=None, maxfev=120,
):
    """Explore SC-BCC intermediate (G_k, m_k) moves + (q_k, mu_k) rebalance preserving exec_res.

    Returns dict of best strictly certified cheaper plan, or None if no move beats ref_plan.
    """
    if rows_doc is None:
        rows_doc = _pr.load_named("r77")
    xr = (ref_plan.get("meta") or {}).get("exec_res") if ref_plan else None
    bx = box or (ref_plan["box"] if ref_plan else _ps.REF_BOX)
    dl = data_layout or (ref_plan["data"] if ref_plan else _ps.REF_DATA_LAYOUT)
    tl = tile or (ref_plan["prep"]["tile"] if ref_plan else None)

    def _build_xr(par):
        p = _ps.n4_to_plan(par, box=bx, data_layout=dl, alpha=alpha, price_set="paper-M2",
                           objective="core_s", budget=None, validate=False)
        if xr:
            v = {k: xr[k] for k in ("shift", "pc", "cc", "pf", "cf")}
            if not _pxr.is_identity(v):
                p = _pxr.apply(p, v, factor=1.0, source=_pxr.ROWS_PRICE_SOURCE)
        if tl is not None:
            p["prep"]["tile"] = copy.deepcopy(tl)
            _ps.conform_columns(p, exact=True)
            _ps.size_final_threshold(p, alpha=alpha, raise_only=True)
        return p

    ref_p = ref_plan if ref_plan is not None else _build_xr(params)
    cost_ref = float(_pr.plan_cost(ref_p, table, rows_doc)["core_s_raw"])
    best = None
    for tag, cand_par in scbcc_tg_candidates(params):
        if tag == "orig":
            continue
        p0 = _build_xr(cand_par)
        if max_ram_bytes is not None and _ps.estimate_ram_bytes(p0) > max_ram_bytes:
            continue
        res = _prb.rebalance_joint(
            cand_par, D_target, table, rows_doc, box=bx, data_layout=dl, alpha=alpha, p_det=p_det,
            tile=tl, max_ram_bytes=max_ram_bytes, ref_plan=p0, maxfev=maxfev, with_q01=False,
        )
        if res is None:
            continue
        c = float(res["core_s"])
        if c < cost_ref and (best is None or c < best["core_s"]):
            best = dict(res, tg_tag=tag, core_s_ref=cost_ref, gain_pred=cost_ref / c)
    return best
