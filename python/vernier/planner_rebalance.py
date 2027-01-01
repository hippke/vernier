# SPDX-License-Identifier: GPL-3.0-or-later
"""Stage-threshold re-balancing of SC-BCC (N4) designs at fixed certified depth (planner knob `rebalance`).

An N4 design fixes the ladder (G_k, m_k), the stage-k false-alarm rates q_k (select.x = Q^-1_dof(q_k)) and the bank
mismatches mu_k. The atlas designs were optimised under an operation-count price; under wall-clock prices the stage-0
/ stage-1 balance moves: a tighter q0 (fewer stage-0 survivors, less stage-1 work) paid for by a looser q1 (stage 1
misses less) and, optionally, a finer stage-0 bank (mu0 down: more stage-0 templates, less mismatch loss) keeps the
certified depth and costs less wall-clock time when stage 1 dominates. This module searches (q0, q1, mu0) on the
design's own ladder:

  - depth: the closed-form N4 stage law on the PLAN's ladder (plan_law: C-1 ladder, C-2 executed fine-column sigma),
    float law with coarse grids for the search, certification mode (400-point grids, conservative CDF, floor to 0.01)
    for the result; the certificate is built by the planner's own path (_build_certificate: min(D_row, D_plan)) with
    D_row = the same law at the design's own sigma (no C-2), i.e. the planner's closed-form-law basis;
  - cost: price_rows.plan_cost (single-core wall clock) under a price-rows table (default: the newest shipped rows);
  - the plan is rebuilt by n4_to_plan from the edited parameters, so children windows, caps and the final threshold
    are conformed exactly as for any N4 design; tiling (prep.tile) is taken from the reference plan when given.

`rebalance` (mode "q01") never touches q_k for k >= 2, the final stage, (G_k, m_k) or the spectra.
`rebalance_joint` (mode "joint") moves ALL intermediate thresholds q_k and ALL bank mismatches
mu_k (final bank included) under the same constraints: every evaluation rebuilds the plan with n4_to_plan (final
threshold re-sized to the same certified false-alarm bound, children windows / caps conformed), depth on the plan
ladder, cost = price_rows.plan_cost, optional RAM limit. Search: Nelder-Mead on (log q_k, log mu_k), first on the
local frontier exchange log C - 12 log D, then with a hard D >= D_ref penalty; an exact uniform-mu repair restores the
reference depth; the result is certified like `rebalance` (q01 candidate kept when it is cheaper). (G_k, m_k), the
spectra and the tiling are never changed. Both return None when no candidate certifies at D >= D_target and costs
less than the reference.
"""
import copy
import math
import time

from . import cert as _cert
from . import plan as _plan
from . import plan_law as _pl
from . import planner_execres as _xr
from . import planner_shapes as _ps
from . import price_rows as _pr
from . import twins_bank as _tb

Q0_MULTS = (0.03, 0.06, 0.1, 0.15, 0.22, 0.3, 0.4, 0.5, 0.65, 0.8, 1.0)
MU0_MULTS = (0.86, 0.91, 0.95, 1.0, 1.05)
Q_MAX = 0.05          # loosest intermediate false-alarm rate tried
MU_MIN, MU_MAX = 0.005, 0.40
SEARCH_GRID = 120     # law grid points during the search (certification uses 400)
TOP_CERTIFY = 4


def _ladder(plan, params):
    return _pl.plan_ladder_stages(plan, params=params, c2=True)


def _edit_ladder(base_st, plan, q, mu0):
    st = [dict(s) for s in base_st]
    for k, qk in enumerate(q):
        if qk is not None and k < len(st) - 1:
            st[k]["x"] = float(_cert.stage_threshold(float(qk), int(st[k]["dof"])))
    if mu0 is not None:
        st[0]["mu"] = float(mu0)
    return st


def _d_fast(stages, p_det):
    return _pl.ladder_d90(stages, p_det=p_det, nc=SEARCH_GRID, nq=SEARCH_GRID, conservative=False, tol=2e-3)


def edit_params(params, q0=None, q1=None, mu0=None):
    p = copy.deepcopy(params)
    if q0 is not None:
        p["stages"][0]["p"] = float(q0)
    if q1 is not None:
        p["stages"][1]["p"] = float(q1)
    if mu0 is not None:
        p["stages"][0]["mu"] = float(mu0)
    return p


def _plan_exec_res(plan_doc):
    """Return the non-identity exec_res dict stored in plan_doc['meta']['exec_res'], or None."""
    if not isinstance(plan_doc, dict):
        return None
    xr = (plan_doc.get("meta") or {}).get("exec_res")
    if isinstance(xr, dict) and not _xr.is_identity(xr):
        return dict(xr)
    return None


def params_from_plan(params, plan_doc):
    """Copy of N4 `params` whose stage (q_k, mu_k) match `plan_doc` (exact no-op when they already agree)."""
    from scipy import special
    p = copy.deepcopy(params)
    stages = plan_doc.get("stages") or []
    if len(stages) != len(p.get("stages", [])):
        return p
    for k, (st_p, st_pl) in enumerate(zip(p["stages"], stages)):
        mu_pl = float(st_pl["bank"]["mu"])
        mu_par = float(st_p["mu"])
        if abs(mu_pl - mu_par) > 1e-9 * max(mu_par, 1e-12):
            st_p["mu"] = mu_pl
        if k < len(stages) - 1 and st_p.get("p") is not None and "x" in st_pl.get("select", {}):
            dof = int(st_pl["select"].get("dof", 4 * int(st_pl["N"])))
            q_pl = float(special.chdtrc(dof, float(st_pl["select"]["x"])))
            q_par = float(st_p["p"])
            if q_pl > 0.0 and abs(q_pl - q_par) > 1e-6 * max(q_par, 1e-300):
                st_p["p"] = q_pl
    return p


def _conform_for_cert(pl, alpha, check_reach=True, reconform_caps=False):
    """Ensure transplanted plan `pl` satisfies final-stage FA bound, caps, and (when requested) executor reach for
    its own tile. Only raises x_fin when needed; refreshes caps on transplanted plans for their actual tile."""
    if any((st.get("bank") or {}).get("enclosure") == "exact_cell" for st in pl["stages"][1:]):
        # exact_cell children stages take m_max from the exact-cell bound of THIS plan's mu
        # ladder and tile; the transplanted n4_to_plan m_max is a minkowski-path value and can be exceeded at run time
        # (VN_ECONFORM: cl_hp85 rebalanced, stage 2 m_max 297). Minkowski-only plans are untouched (default path).
        _ps.conform_children(pl)
    if _plan.uncertifiable_reasons(pl) or (check_reach and not _tb.children_reach_ok(pl)):
        return False
    fin = pl["stages"][-1]
    if (fin.get("select") or {}).get("kind") == "union_final":
        target = (1.0 - _ps.CAP_SIZE_SHARE) * float(alpha)
        if _ps.final_size_bound(pl)[0] > target * (1.0 + 1e-9):
            _ps.size_final_threshold(pl, alpha=alpha, raise_only=True)
    est = _ps.estimate_plan_units(pl)
    cap_lim = float(alpha) * _ps.CAP_SIZE_SHARE * 1.0001
    cap_sum = sum(min(1.0, max(1e-12, e_box) / float(per)) for _, e_box, per, _, _ in _ps.cap_markov_terms(pl, est))
    if reconform_caps or cap_sum > cap_lim or ((pl.get("meta") or {}).get("planfix") or {}).get("uncertified"):
        _ps.conform_caps(pl, alpha=alpha)
        if ((pl.get("meta") or {}).get("planfix") or {}).get("uncertified"):
            return False
        est = _ps.estimate_plan_units(pl)
        cap_sum = sum(min(1.0, max(1e-12, e_box) / float(per)) for _, e_box, per, _, _ in _ps.cap_markov_terms(pl, est))
        if cap_sum > cap_lim:
            return False
    try:
        _plan.validate(pl)
    except Exception:  # noqa: BLE001
        return False
    return True


def build_plan(params, box=None, data_layout=None, alpha=0.01, tile=None, objective="core_s", exec_res=None):
    pl = _ps.n4_to_plan(params, box=box, data_layout=data_layout, alpha=alpha, price_set="paper-M2",
                        objective=objective, budget=None, validate=False)
    if tile is not None:
        pl["prep"]["tile"] = copy.deepcopy(tile)
    if exec_res is not None and not _xr.is_identity(exec_res):
        pl = _xr.apply(pl, exec_res, factor=exec_res.get("price_factor"), source=exec_res.get("price_source"))
        if any(int(sp.get("P", 1)) > 64 for sp in pl.get("spectra", [])):
            raise ValueError("exec_res P exceeds executor maximum (64)")
    return pl


def _diff_paths(a, b, path=(), out=None):
    out = [] if out is None else out
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                out.append((path + (k,), b.get(k, _MISSING)))
            else:
                _diff_paths(a[k], b[k], path + (k,), out)
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, (x, y) in enumerate(zip(a, b)):
            _diff_paths(x, y, path + (i,), out)
    elif a != b:
        out.append((path, b))
    return out


_MISSING = object()
_TILE_DEPENDENT = ("cols", "cap")   # spectra cols and stage caps are per tile (RAM fit): never transplanted


def transplant(ref_plan, built_ref, built_new):
    """ref_plan with exactly the fields n4_to_plan changes between the reference and the edited design (stages,
    children_expected, spectra resolution); tiling-dependent fields (prep.tile, spectra cols, select cap) stay
    ref_plan's (caps are re-sized for ref_plan's tile on certification)."""
    out = copy.deepcopy(ref_plan)
    for path, val in _diff_paths(built_ref, built_new):
        if path[0] not in ("stages", "spectra", "meta") or any(p in _TILE_DEPENDENT for p in path):
            continue
        if path[0] == "meta" and path[1] != "children_expected":
            continue
        node = out
        src = built_new
        done = False
        for p in path[:-1]:
            if isinstance(node, dict) and p not in node:
                if val is not _MISSING:
                    node[p] = copy.deepcopy(src[p])
                done = True
                break
            node = node[p]
            src = src[p]
        if done:
            continue
        if val is _MISSING:
            if isinstance(node, dict):
                node.pop(path[-1], None)
        else:
            node[path[-1]] = copy.deepcopy(val)
    return out


def plan_core_s(plan, table, rows_doc):
    return float(_pr.plan_cost(plan, table, rows_doc)["core_s_raw"])


def certified_depth(plan, params, p_det=0.9):
    """(D_cert, D_row, D_plan): D_row = N4 law at the design sigma on the plan ladder, D_cert = min(D_row, D_plan)."""
    st_row = _pl.plan_ladder_stages(plan, params=params, c2=False, sigma_mode="design")
    D_row, _ = _pl.certify_ladder(st_row, p_det=p_det)
    c1 = _pl.c1_c2_depth(plan, D_row, params=params, p_det=p_det)
    return float(c1["D_cert"]), float(D_row), float(c1["D_plan"])


def rebalance(params, D_target, table, rows_doc=None, box=None, data_layout=None, alpha=0.01, p_det=0.9, tile=None,
              q0_mults=Q0_MULTS, mu0_mults=MU0_MULTS, log=None, ref_plan=None, exec_res=None):
    """Search (q0, q1, mu0) for the cheapest plan with certified depth >= D_target. Returns dict or None.
    ref_plan: a stored plan of the same design (its tiling, columns and exec_res fields are kept; candidates are
    transplanted onto it)."""
    if rows_doc is None:
        rows_doc = _pr.default_rows()
    if len(params.get("stages", [])) < 3 or params["stages"][1].get("p") is None:
        return None
    xr = exec_res if exec_res is not None else _plan_exec_res(ref_plan)
    par_ref = params_from_plan(params, ref_plan) if ref_plan is not None else params
    built0 = build_plan(par_ref, box, data_layout, alpha, tile, exec_res=xr)
    mk = (lambda par: transplant(ref_plan, built0, build_plan(par, box, data_layout, alpha, tile, exec_res=xr))) if ref_plan is not None \
        else (lambda par: build_plan(par, box, data_layout, alpha, tile, exec_res=xr))
    base = copy.deepcopy(ref_plan) if ref_plan is not None else built0
    if not _pl.plan_has_closed_form_law(base):
        return None
    check_reach = _tb.children_reach_ok(base)
    cost0 = plan_core_s(base, table, rows_doc)
    base_st = _ladder(base, par_ref)
    D_ref_fast = _d_fast(base_st, p_det)
    q0_o = float(par_ref["stages"][0]["p"])
    q1_o = float(par_ref["stages"][1]["p"])
    mu0_o = float(par_ref["stages"][0]["mu"])
    cands = []
    with _search_sizing():
        for mm in mu0_mults:
            mu0 = mu0_o * mm
            if not (MU_MIN <= mu0 <= MU_MAX):
                continue
            for qm in q0_mults:
                q0 = q0_o * qm
                if not (1e-9 < q0 < Q_MAX):
                    continue
                # q1: smallest (cheapest downstream) value with D_fast >= the reference's D_fast; D grows with q1
                lo, hi = math.log(q1_o * 0.02), math.log(Q_MAX)
                st_hi = _edit_ladder(base_st, base, [q0, Q_MAX], mu0)
                if _d_fast(st_hi, p_det) < D_ref_fast:
                    continue
                for _ in range(10):
                    mid = 0.5 * (lo + hi)
                    if _d_fast(_edit_ladder(base_st, base, [q0, math.exp(mid)], mu0), p_det) >= D_ref_fast:
                        hi = mid
                    else:
                        lo = mid
                q1 = math.exp(hi)
                par = edit_params(par_ref, q0, q1, None if mm == 1.0 else mu0)
                try:
                    pl = mk(par)
                    c = plan_core_s(pl, table, rows_doc)
                except (ValueError, KeyError, RuntimeError):
                    continue
                cands.append((c, q0, q1, mu0, mm, par))
                if log:
                    log(f"  mu0 x{mm:.2f} q0 x{qm:.2f}: q1 {q1:.3g} ({q1 / q1_o:.2f}x)  pred {cost0 / c:.3f}x")
    cands.sort(key=lambda t: t[0])
    best = None
    for c, q0, q1, mu0, mm, par in cands[:TOP_CERTIFY]:
        if c >= cost0:
            break
        for _ in range(4):
            try:
                pl = mk(par)
            except (ValueError, KeyError, RuntimeError):
                pl = None
                break
            if not _conform_for_cert(pl, alpha, check_reach=check_reach, reconform_caps=ref_plan is not None):
                pl = None
                break
            D_cert, D_row, D_plan = certified_depth(pl, par, p_det)
            if D_cert >= D_target - 1e-9:
                break
            q1 = min(Q_MAX, q1 * 1.15)
            par = edit_params(par, q1=q1)
        else:
            continue
        if pl is None or D_cert < D_target - 1e-9:
            continue
        c = plan_core_s(pl, table, rows_doc)
        if best is None or c < best["core_s"]:
            best = {"params": par, "plan": pl, "core_s": c, "core_s_ref": cost0, "gain_pred": cost0 / c,
                    "D_cert": D_cert, "D_row": D_row, "D_plan": D_plan, "D_target": float(D_target),
                    "q": [q0, q1], "q_ref": [q0_o, q1_o], "mu0": mu0 if mm != 1.0 else mu0_o, "mu0_ref": mu0_o,
                    "rows_fingerprint": rows_doc.get("fingerprint")}
    return best


# ---------------------------------------------------------------------------------------------------------------
# Joint re-balancing of all stage thresholds q_k and bank mismatches mu_k (mode "joint")

JOINT_MU_MIN, JOINT_MU_MAX = 0.015, 0.45   # mismatch range of the A3* law tables used by the atlas
JOINT_Q_MIN = 1e-13
# stage-0 mismatch range relative to the design (same as the q01 grid, MU0_MULTS): the stage-0 price rows are per
# template, but a coarser stage-0 bank keeps a per-column cost the rows do not see (A/B on smb-b2300: mu0 x1.31
# halved the stage-0 templates, stage-0 time fell 6 %, model 23 %); outside this range the rows are not validated
JOINT_MU0_RANGE = (0.86, 1.05)
JOINT_EXCHANGE = 12.0      # local frontier slope C ~ D^12 (phase-1 objective only)
JOINT_MAXFEV = 400         # Nelder-Mead evaluations per phase (one evaluation ~0.1 s: rebuild + law + price)
REBALANCE_MODES = ("joint", "q01")
DEFAULT_MODE = "joint"


def edit_params_all(params, q=None, mu=None):
    """params with stage thresholds q[k] (k < K-1; None keeps) and mismatches mu[k] (None keeps) replaced."""
    p = copy.deepcopy(params)
    for k, st in enumerate(p["stages"]):
        if q is not None and k < len(q) and q[k] is not None and k < len(p["stages"]) - 1:
            st["p"] = float(q[k])
        if mu is not None and k < len(mu) and mu[k] is not None:
            st["mu"] = float(mu[k])
    return p


def _d_near(stages, p_det, D_guess, tol=2e-3):
    """_d_fast's float law depth, found by Brent's method in a bracket around D_guess (same grids, ~6 law
    evaluations instead of ~20); falls back to _d_fast when the bracket does not contain the root."""
    from scipy.optimize import brentq
    f = lambda D: _pl.ladder_pdet(stages, D, nc=SEARCH_GRID, nq=SEARCH_GRID, conservative=False) - p_det
    lo, hi = 0.85 * D_guess, 1.15 * D_guess
    try:
        flo, fhi = f(lo), f(hi)
        if flo >= 0.0 > fhi:
            return float(brentq(f, lo, hi, xtol=tol))
    except (ValueError, ZeroDivisionError, FloatingPointError):
        pass
    return _d_fast(stages, p_det)


class _search_sizing:
    """Search-mode final-threshold sizing (planner_shapes._SIZE_FINAL_SEARCH): coarser tolerance, bracket around the
    previous point's x_fin. Every sized x_fin still satisfies the FA bound; the returned plan is rebuilt exactly."""

    def __init__(self, rel_tol=1e-6, h=0.01):
        self.state = {"rel_tol": rel_tol, "hint": None, "h": h}

    def __enter__(self):
        self.prev = _ps._SIZE_FINAL_SEARCH
        _ps._SIZE_FINAL_SEARCH = self.state
        return self

    def __exit__(self, *exc):
        _ps._SIZE_FINAL_SEARCH = self.prev
        return False


def rebalance_joint(params, D_target, table, rows_doc=None, box=None, data_layout=None, alpha=0.01, p_det=0.9,
                    tile=None, ref_plan=None, max_ram_bytes=None, maxfev=JOINT_MAXFEV, with_q01=True, law_phase=False,
                    mu0_range=JOINT_MU0_RANGE, log=None, exec_res=None, rect_search=False):
    """Joint (q_0..q_{K-2}, mu_0..mu_{K-1}) search for the cheapest plan with certified depth >= D_target.
    Returns the same dict as `rebalance` (plus "mu", "mu_ref", "mode", "nfev") or None. with_q01: also run the
    (q0, q1, mu0) grid of `rebalance`, use its optimum as a second start and keep whichever certified plan is cheaper
    (the joint search is local). law_phase: also start from the L59 frontier-exchange optimum (slow: far moves).
    mu0_range: allowed stage-0 mismatch multipliers (None = free; the repair scale may still move mu0 by <= its
    factor, the result is clipped back into the range before certification). Preserves exec_res provider fields
    (subbin_shift, P, pad_bins, f_stride_q0, cols, meta.exec_res) from `ref_plan` or `exec_res`.
    rect_search: on per-tile boxes, run the Nelder-Mead search on the rectangle box (4-5x faster), then rebuild,
    re-size and certify the final plan on the actual per-tile box."""
    import numpy as np
    from scipy.optimize import minimize
    if rows_doc is None:
        rows_doc = _pr.default_rows()
    xr = exec_res if exec_res is not None else _plan_exec_res(ref_plan)
    par_ref = params_from_plan(params, ref_plan) if ref_plan is not None else params
    st_par = par_ref.get("stages", [])
    K = len(st_par)
    if K < 3 or st_par[1].get("p") is None:
        return None
    per_tile_rect = bool(rect_search and isinstance(box, dict) and box.get("rect_at_fmax") == "per_tile")
    search_box = dict(box, rect_at_fmax=True) if per_tile_rect else box
    search_ref = copy.deepcopy(ref_plan) if (per_tile_rect and ref_plan is not None) else ref_plan
    if per_tile_rect and search_ref is not None:
        search_ref["box"]["rect_at_fmax"] = True
    built0 = build_plan(par_ref, search_box, data_layout, alpha, tile, exec_res=xr)
    mk = (lambda par: transplant(search_ref, built0, build_plan(par, search_box, data_layout, alpha, tile, exec_res=xr))) \
        if search_ref is not None else (lambda par: build_plan(par, search_box, data_layout, alpha, tile, exec_res=xr))
    base = copy.deepcopy(search_ref) if search_ref is not None else built0
    if not _pl.plan_has_closed_form_law(base):
        return None
    check_reach = _tb.children_reach_ok(base)
    cost0 = plan_core_s(base, table, rows_doc)
    base_real = copy.deepcopy(ref_plan) if ref_plan is not None else build_plan(par_ref, box, data_layout, alpha, tile, exec_res=xr)
    cost0_real = plan_core_s(base_real, table, rows_doc) if per_tile_rect else cost0
    D0 = _d_fast(_ladder(base, par_ref), p_det)
    q_o = [float(s["p"]) if (k < K - 1 and s.get("p") is not None) else None for k, s in enumerate(st_par)]
    mu_o = [float(s["mu"]) for s in st_par]
    mu0_anchor = float(params["stages"][0]["mu"])
    qi = [k for k, q in enumerate(q_o) if q is not None]
    nq = len(qi)
    lq_lo, lq_hi = math.log(JOINT_Q_MIN), math.log(Q_MAX)
    lm_lo, lm_hi = math.log(JOINT_MU_MIN), math.log(JOINT_MU_MAX)
    cache = {}
    nfev = [0]

    def unpack(x):
        q = list(q_o)
        mu = list(mu_o)
        for j, k in enumerate(qi):
            q[k] = math.exp(min(lq_hi, max(lq_lo, float(x[j]))))
        for k in range(K):
            lo_k, hi_k = lm_lo, lm_hi
            if k == 0 and mu0_range is not None:
                lo_k = max(lo_k, math.log(min(mu0_anchor * mu0_range[0], mu_o[0])))
                hi_k = min(hi_k, math.log(max(mu0_anchor * mu0_range[1], mu_o[0])))
            mu[k] = math.exp(min(hi_k, max(lo_k, float(x[nq + k]))))
        return q, mu

    def evaluate(q, mu):
        key = tuple(round(math.log(v), 9) for v in [q[k] for k in qi] + mu)
        if key in cache:
            return cache[key]
        nfev[0] += 1
        par = edit_params_all(par_ref, q, mu)
        try:
            pl = mk(par)
            D = _d_near(_ladder(pl, par), p_det, D0)
            C = plan_core_s(pl, table, rows_doc)
            if max_ram_bytes is not None and _ps.estimate_ram_bytes(pl) > max_ram_bytes:
                C = float("inf")
        except (ValueError, KeyError, RuntimeError, ZeroDivisionError, OverflowError):
            D, C, par = 0.0, float("inf"), None
        cache[key] = (D, C, par)
        return cache[key]

    mode = {"strict": False}

    def f(x):
        D, C, _ = evaluate(*unpack(x))
        if not (D > 0.0 and math.isfinite(C)):
            return 1e3
        if mode["strict"]:
            # hard constraint: the plan cost has discrete steps in mu (stage grid quantisation, up to ~2x), so a soft
            # penalty lets the simplex sit just past a step below D0, which the repair then undoes
            short = math.log(D0 * 1.0004 / D)
            return math.log(C / cost0) + (1.0 + 1e3 * short if short > 0.0 else 0.0)
        return math.log(C / cost0) - JOINT_EXCHANGE * math.log(D / D0)

    k_sc = 1 if mu0_range is not None else 0     # bounded mu0 stays out of the uniform repair scale

    def scaled(mu, s_):
        return mu[:k_sc] + [min(JOINT_MU_MAX, max(JOINT_MU_MIN, m * s_)) for m in mu[k_sc:]]

    def repair(q, mu, target):
        """largest uniform scale s <= 1.6 of mu_k (k >= k_sc) with D >= target (D falls with mu); None if 0.6 fails"""
        lo, hi = 0.6, 1.6
        if evaluate(q, scaled(mu, lo))[0] < target:
            return None
        if evaluate(q, scaled(mu, hi))[0] >= target:
            return hi
        for _ in range(18):
            mid = math.sqrt(lo * hi)
            if evaluate(q, scaled(mu, mid))[0] >= target:
                lo = mid
            else:
                hi = mid
        return lo

    def nm(x0, step, fev, fatol):
        sim = np.vstack([x0] + [x0 + step * np.eye(len(x0))[i] for i in range(len(x0))])
        return minimize(f, x0, method="Nelder-Mead",
                        options={"maxfev": fev, "xatol": 1e-3, "fatol": fatol, "initial_simplex": sim})

    x0 = np.array([math.log(q_o[k]) for k in qi] + [math.log(m) for m in mu_o])
    r01 = None
    extra = []
    if par_ref is not params and xr is not None:
        # the row's own (q, mu) as a second start for exec_res plans (whose ladder moved off the row's);
        # only there, since on plain plans the start doubles the default joint search for no purpose
        q_row = [float(params["stages"][k]["p"]) for k in qi]
        mu_row = [float(params["stages"][k]["mu"]) for k in range(K)]
        if any(abs(a - b) > 1e-6 * max(a, 1e-12) for a, b in zip(q_row + mu_row, [q_o[k] for k in qi] + mu_o)):
            extra.append([math.log(v) for v in q_row + mu_row])
    if with_q01:
        r01 = rebalance(par_ref, D_target, table, rows_doc, box=search_box, data_layout=data_layout, alpha=alpha,
                        p_det=p_det, tile=tile, ref_plan=search_ref, exec_res=xr)
        if r01 is not None:
            q_s, mu_s = list(q_o), list(mu_o)
            q_s[0], q_s[1], mu_s[0] = r01["q"][0], r01["q"][1], float(r01["mu0"])
            extra.append([math.log(q_s[k]) for k in qi] + [math.log(m) for m in mu_s])
    t0 = time.monotonic()
    with _search_sizing():
        q, mu, s2, r1, best = _joint_search(x0, nm, f, unpack, repair, scaled, qi, D0, maxfev, mode, starts=extra,
                                            law_phase=law_phase)
    if log:
        log(f"  joint: law phase {math.exp(-r1.fun) if r1 is not None else float('nan'):.3f}, strict "
            f"{math.exp(-best.fun):.3f}, repair x{s2}, nfev {nfev[0]}, {time.monotonic() - t0:.0f} s")

    def _to_real_box(pl_s):
        if not per_tile_rect:
            return pl_s
        pl_r = copy.deepcopy(pl_s)
        pl_r["box"]["rect_at_fmax"] = "per_tile"
        if _ps.per_tile_has_cells(pl_r):
            _ps.size_final_threshold(pl_r, alpha=alpha, raise_only=True)
        return pl_r

    out = None
    if s2 is not None:
        mu = scaled(mu, s2)
        par = edit_params_all(par_ref, q, mu)
        pl = None
        # certification on the exactly sized plan: shrink the final bank's mu by 3 % steps (small cost share, no
        # stage-grid steps upstream), then all mu by 0.5 % steps, until the certificate reaches D_target
        for it in range(16):
            try:
                pl = _to_real_box(mk(par))
            except (ValueError, KeyError, RuntimeError):
                pl = None
                break
            if not _conform_for_cert(pl, alpha, check_reach=check_reach, reconform_caps=ref_plan is not None):
                pl = None
                break
            D_cert, D_row, D_plan = certified_depth(pl, par, p_det)
            if log:
                log(f"  joint cert: D_cert {D_cert:.2f} (row {D_row:.2f}, plan {D_plan:.2f}) target {D_target:.2f}, "
                    f"pred {cost0_real / plan_core_s(pl, table, rows_doc):.3f}x")
            if D_cert >= D_target - 1e-9:
                break
            if it < 8:
                mu = mu[:-1] + [max(JOINT_MU_MIN, mu[-1] * 0.97)]
            else:
                mu = scaled(mu, 0.995)
            par = edit_params_all(par_ref, q, mu)
        else:
            pl = None
        if pl is not None and (max_ram_bytes is None or _ps.estimate_ram_bytes(pl) <= max_ram_bytes):
            c = plan_core_s(pl, table, rows_doc)
            if c < cost0_real:
                out = {"params": par, "plan": pl, "core_s": c, "core_s_ref": cost0_real, "gain_pred": cost0_real / c,
                       "D_cert": D_cert, "D_row": D_row, "D_plan": D_plan, "D_target": float(D_target),
                       "q": [q[k] for k in qi], "q_ref": [q_o[k] for k in qi], "mu": mu, "mu_ref": mu_o,
                       "mu0": mu[0], "mu0_ref": mu_o[0], "rows_fingerprint": rows_doc.get("fingerprint"),
                       "mode": "joint", "nfev": nfev[0]}
    if out is not None:
        out["gain_q01"] = r01["gain_pred"] if r01 is not None else None
    if r01 is not None:
        if per_tile_rect:
            pl01 = _to_real_box(r01["plan"])
            D01, D01_row, D01_plan = certified_depth(pl01, r01["params"], p_det)
            c01 = plan_core_s(pl01, table, rows_doc)
            if D01 >= D_target - 1e-9 and c01 < cost0_real:
                r01 = dict(r01, plan=pl01, core_s=c01, core_s_ref=cost0_real, gain_pred=cost0_real / c01,
                           D_cert=D01, D_row=D01_row, D_plan=D01_plan)
            else:
                r01 = None
    if r01 is not None:
        if (max_ram_bytes is None or _ps.estimate_ram_bytes(r01["plan"]) <= max_ram_bytes) \
                and (out is None or r01["core_s"] < out["core_s"]):
            r01 = dict(r01)
            mu01 = list(mu_o)
            mu01[0] = float(r01["mu0"])
            q01 = [q_o[k] for k in qi]
            q01[0], q01[1] = r01["q"][0], r01["q"][1]
            r01.update(q=q01, q_ref=[q_o[k] for k in qi], mu=mu01, mu_ref=mu_o, mode="q01", nfev=nfev[0],
                       gain_q01=r01["gain_pred"])
            if log:
                log(f"  joint: q01 grid result cheaper ({r01['gain_pred']:.3f}x vs "
                    f"{out['gain_pred'] if out else float('nan'):.3f}x)")
            out = r01
    return out


def _joint_search(x0, nm, f, unpack, repair, scaled, qi, D0, maxfev, mode, starts=(), law_phase=False):
    """strict D >= D0 Nelder-Mead from x0 and from the extra starts (e.g. the q01 grid optimum); optionally first a
    phase on the frontier exchange objective log C - 12 log D (L59), repaired to D0, as another start. Returns the
    best point repaired to D0 (uniform mu scale)."""
    import numpy as np
    from scipy.optimize import minimize
    st = [(x0, 0.3)] + [(np.asarray(x, dtype=float), 0.15) for x in starts]
    r1 = None
    if law_phase:
        mode["strict"] = False
        r1 = nm(x0, 0.4, maxfev, 1e-4)
        q1_, mu1_ = unpack(r1.x)
        s1 = repair(q1_, mu1_, D0)
        if s1 is not None:
            st.append((np.array([math.log(q1_[k]) for k in qi] + [math.log(m) for m in scaled(mu1_, s1)]), 0.15))
    mode["strict"] = True
    best = None
    for xs, step in st:
        r2 = nm(xs, step, maxfev, 1e-5)
        r2 = minimize(f, r2.x, method="Nelder-Mead", options={"maxfev": maxfev // 2, "xatol": 1e-3, "fatol": 1e-5})
        if best is None or r2.fun < best.fun:
            best = r2
    q, mu = unpack(best.x)
    s2 = repair(q, mu, D0)
    return q, mu, s2, r1, best
