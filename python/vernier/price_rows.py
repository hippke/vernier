# SPDX-License-Identifier: GPL-3.0-or-later
"""Production price rows: stage prices measured on production slices, keyed by the stage
description (merge x evaluation x scope, vernier.stagedesc) plus a regime, on top of the probe table.

Why: the probe table prices list sums with `child_batch` probes that do not look like production lists (4-35x low),
has no children-enumeration row (scalar 2.17 ns/child against 3.6-125 ns measured), no select row, and counts
list-stage templates before de-duplication (children, not evaluated templates). Rows fix those terms; every other
group keeps the probe price.

Row schema (`vernier-price-rows/1`):
    {"key": {"kernel", "variant" (or "*"), "scope" (full/list/"*"), "regime"}, "unit": "template" | "child" | ...,
     "model": {"a_ns": a, "b_ns": b, "x": "N" | "NG" | "q" | "1"},   # ns per unit = a + b * x
     "status": "measured" | "pending merge", "src": [...], "fit": {...}}
Special rows: kernel "select" (unit "template" and "survivor": a = ns per evaluated template, b = ns per survivor),
kernel "dedup" (evaluated templates per enumerated child = 1 / (1 / a + b * x), x = children per evaluated parent),
kernel "shared" (masked full-bank evaluation of an incoherent list stage, ns per cell = a + b * N).

Stage price c(T_k, N_k, phi_k, bank) = list or shared evaluation, whichever is cheaper (`stage_price`): the planner
uses it through `plan_cost` (plan_wall_cost calls it when the table carries `price_rows`).
"""
import contextlib
import json
import math
from pathlib import Path

SCHEMA = "vernier-price-rows/1"
SEGCOMB_FAST_G_MAX = 32   # COH_SEGCOMB rec fast path (coh_segcomb.c) covers G <= 32
# Shipped row tables, newest first: default_rows() returns the first one present. Older tables stay loadable by name
# (load_named) so stored plans / reports priced with them reproduce.
ROW_TABLES = ("rows-ref-r33.json", "rows-ref-r20.json", "rows-ref-mcfg.json")   # default_rows() (rebalance default) unchanged
_DEFAULT_ROWS_CACHE = [None]


def load(path):
    doc = json.loads(Path(path).read_text())
    if doc.get("schema") != SCHEMA:
        raise ValueError(f"{path}: not a {SCHEMA} document")
    return doc


def default_rows():
    """Return the shipped wall-clock production rows (reference host wisdom refit), cached in memory."""
    if _DEFAULT_ROWS_CACHE[0] is None:
        base = Path(__file__).parent / "data" / "prices"
        for name in ROW_TABLES:
            p = base / name
            if p.exists():
                _DEFAULT_ROWS_CACHE[0] = load(p)
                break
    return _DEFAULT_ROWS_CACHE[0]


def load_named(name):
    """A shipped row table by file name or version tag ('r33', 'r20', 'mcfg', 'rows-ref-r20.json')."""
    nm = str(name)
    if not nm.endswith(".json"):
        nm = nm if nm.startswith("rows-ref-") else f"rows-ref-{nm}"
        nm += ".json"
    return load(Path(__file__).parent / "data" / "prices" / nm)


def segcomb_variant_ns(rows_doc, variant, lattice, N, G, m_max=1, is_final=False):
    """Predicted wall-clock ns per evaluated template for a COH_SEGCOMB stage under `rows_doc`.
    Returns None if no matching row exists for `(variant, lattice, is_final)`."""
    rows = rows_doc["rows"] if isinstance(rows_doc, dict) else rows_doc
    regime = str(lattice) + (":last" if is_final else "")
    r = _match(rows, "COH_SEGCOMB", variant, "list", regime)
    if r is None and is_final:
        r = _match(rows, "COH_SEGCOMB", variant, "list", str(lattice))
    if r is None:
        return None
    N_f = float(max(1, int(N)))
    G_i = max(1, int(G))
    G_f = float(G_i)
    m_f = max(1.0, float(m_max or 1))
    zfft = N_f * max(2.0, G_f) * math.log2(max(2.0, G_f)) / m_f
    ng3 = N_f * G_f if (G_i > 0 and (G_i & (G_i - 1)) != 0) else 0.0
    ng32 = N_f * G_f if G_i > SEGCOMB_FAST_G_MAX else 0.0
    xs = {"N": N_f, "NG": N_f * G_f, "NG3": ng3, "NG_G32": ng32, "ZFFT": zfft, "NZ": N_f * zfft, "1": 1.0}
    m = r["model"]
    x1 = xs.get(m.get("x", "1"), 1.0)
    x2 = xs.get(m.get("x2"), 0.0) if m.get("x2") else 0.0
    x3 = xs.get(m.get("x3"), 0.0) if m.get("x3") else 0.0
    return row_ns(r, x1, x2, x3)


def _is_mtf_plan(plan):
    """True when `plan` belongs to the N3:MTF family (which waits on the executed stage-0 certification before production-row pricing)."""
    meta = plan.get("meta") or {}
    if meta.get("shape") == "mtf":
        return True
    fam = str(meta.get("family") or "")
    return fam == "N3" or fam.startswith("N3:")


def rows_apply(plan, scope="sc_bcc"):
    """True when production rows price `plan` under rows_scope `scope`:
      - "all": every plan;
      - "sc_bcc": SC-BCC (stage 0 INCOH_DIRECT bcc on A3*) and coherent_prefix (stage 0 COH_SEGCOMB rec on A3*)
        with fstat_seg providers only;
      - "n2": non-MTF FFT-grid / rect_fmean families (fdmt_subcoh_zoom, ss_chain, azf_zoom, h, and generic fftgrid
        plans; excludes N3:MTF which waits on the executed stage-0 certification);
      - "sc_bcc+n2": union of "sc_bcc" and "n2"."""
    if scope == "all":
        return True
    st = (plan.get("stages") or [None])[0]
    if not st:
        return False
    comb, bank = st.get("combine") or {}, st.get("bank") or {}
    lat = bank.get("lattice", bank.get("kind"))
    if scope in ("n2", "sc_bcc+n2"):
        if lat in ("fftgrid", "rect_fmean") and not _is_mtf_plan(plan):
            return True
        if scope == "n2":
            return False
    sc_bcc = comb.get("kind") == "INCOH_DIRECT" and comb.get("variant") == "bcc"
    coh_prefix = comb.get("kind") == "COH_SEGCOMB" and comb.get("variant") == "rec"   # coherent_prefix (rows r77)
    if not (sc_bcc or coh_prefix):
        return False
    if lat != "a3star":
        return False
    return all(sp.get("kind") == "fstat_seg" for sp in plan.get("spectra", []))


def _lattice(st):
    b = st["bank"]
    return b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]


# s0k kernel (the default kernel of the integer-stride sc_bcc stage 0, impls.s0k_stage_q0): measured stage-0 combine time
# ratio s0k / previous kernels per regime (reference host EPYC 4565P, AVX-512BW, 1 thread, sc_bcc k0 slices).
# Applied to the stage's combine price (the code-copy fill is inside the measured ratio); impl
# "ref" (knob s0k=False) prices the previous kernels. Rows fitted on s0k timings should set the factor to 1.
# Opt-in (planner knob {"s0k_price": True}, context manager s0k_price_set): with it the planner's rebalance and price-rows
# costs see the faster stage 0 (moves sc_bcc rebalance results, e.g. the 1e10 core_s pick's mu0 / q0, same D); without
# it (default) prices are those of the previous kernels, as fitted in the shipped price rows.
S0K_COMBINE_FACTOR = {"a3star": 0.38, "a3star:q2": 0.66, "a3star:q3": 0.66}
_S0K_PRICE = False


@contextlib.contextmanager
def s0k_price_set(on):
    """Temporarily apply (True) or not (False, the default) S0K_COMBINE_FACTOR in plan_cost."""
    global _S0K_PRICE
    old = _S0K_PRICE
    _S0K_PRICE = bool(on)
    try:
        yield
    finally:
        _S0K_PRICE = old


def s0k_combine_factor(plan, k, force=None):
    """Price factor of stage k's combine for the s0k kernel (1.0 when the stage's kernel is not s0k or the s0k price
    option is off; force=True/False overrides the option)."""
    from . import impls as _impls
    on = _S0K_PRICE if force is None else bool(force)
    if not on or not _impls.s0k_stage_q0(plan["stages"][k]):
        return 1.0
    return float(S0K_COMBINE_FACTOR.get(stage_key(plan, k)[3], 1.0))


def stage_key(plan, k):
    """(kernel, variant, scope, regime) of stage k: the row key. regime = what changes the production cost at the same
    kernel: INCOH_DIRECT list -> col1 (FFT-grid path, n_col = 1) / strips (class strips, n_col > 1); full -> lattice;
    COH_SEGCOMB -> lattice (+ ':last'); INCOH_TREE -> variant."""
    st = plan["stages"][k]
    c = st["combine"]
    kind, var = c["kind"], c.get("variant", "auto")
    specs = {s["id"]: s for s in plan["spectra"]}
    sp = specs[st["spectra"]]
    scope = "list" if (k > 0 and st["bank"]["kind"] == "children") else "full"
    last = (k == len(plan["stages"]) - 1)
    lat = _lattice(st)
    if kind == "INCOH_DIRECT" and scope == "list":
        if lat == "a3star":
            regime = "a3star"
        else:
            cols = sp.get("cols", {})
            n_col = int(cols.get("fd", 1)) * int(cols.get("fdd", 1))
            regime = "col1" if n_col == 1 else "strips"
    elif kind == "COH_SEGCOMB":
        regime = lat + (":last" if last else "")
    elif kind == "INCOH_DIRECT" and lat == "a3star" and int(st["bank"].get("f_stride_q0", 1)) > 1:
        regime = f"a3star:q{int(st['bank']['f_stride_q0'])}"   # strided q0 = 3 kernel, 3 loads per vector
    else:
        regime = lat
    return kind, var, scope, regime


def children_key(plan, k):
    st = plan["stages"][k]
    return "children", _lattice(st), "list", "last" if k == len(plan["stages"]) - 1 else "inner"


def exec_res_col_factor(plan, k, r):
    """Per-template multiplier of a combine row: (P / 4) ** model.p_exp for the provider oversampling P the
    stage reads, times cc ** model.cc_exp for the exec_res fd-column multiplier (meta.exec_res.cc) on stages that read
    the coarse (power) provider (rows r77; fitted on reference-host slices of SC-BCC designs with cc = 1, 2, 4
    and P = 2-16). Rows without these fields: 1.0."""
    st = plan["stages"][k]
    sp = next((s for s in plan["spectra"] if s["id"] == st["spectra"]), {})
    f = 1.0
    pe = float(r["model"].get("p_exp", 0.0) or 0.0)
    if pe != 0.0:   # rows r77: per-template cost grows with the provider oversampling P (row length), (P / 4) ** p_exp
        f *= (float(sp.get("P", 4)) / 4.0) ** pe
    ph = float(r["model"].get("p_exp_hi", 0.0) or 0.0)
    if ph != 0.0:   # rows r77: steeper above P = 8 (coherent_prefix fine providers at P = 16), max(1, P / 8) ** p_exp_hi
        f *= max(1.0, float(sp.get("P", 4)) / 8.0) ** ph
    e = float(r["model"].get("cc_exp", 0.0) or 0.0)
    if e == 0.0:
        return f
    xr = (plan.get("meta") or {}).get("exec_res") or {}
    cc = float(xr.get("cc", 1) or 1)
    if cc == 1.0:
        return f
    return f * (cc ** e if sp.get("emit", "power") == "power" else 1.0)


def x_value(x, plan, k, q=None, phi=None):
    st = plan["stages"][k]
    if x in ("ZFFT", "NZ"):   # FFT work per parent shared over its window: N G log2 G / m_max (xfft); NZ = N x that
        G = max(2.0, float(st["combine"].get("G", 1)))
        m = max(1.0, float(st["bank"].get("m_max", 1) or 1))
        z = float(st["N"]) * G * math.log2(G) / m
        return z * float(st["N"]) if x == "NZ" else z
    if x == "N":
        return float(st["N"])
    if x == "NG":
        return float(st["N"]) * float(st["combine"].get("G", 1))
    if x == "q":
        return float(q or 0.0)
    if x == "NG_G32":   # rec on A3* children: N G again when G is outside the G <= 32 fast path (rows r33)
        G = int(st["combine"].get("G", 1))
        return float(st["N"]) * float(G) if G > SEGCOMB_FAST_G_MAX else 0.0
    if x == "NG_G32N":   # rows r77: the G > 32 slow path costs extra N G only for N > 1 (N = 1 finals stay on N G)
        G = int(st["combine"].get("G", 1))
        return float(st["N"]) * float(G) if (G > SEGCOMB_FAST_G_MAX and int(st["N"]) > 1) else 0.0
    if x == "G":   # children rows: enumeration cost per child grows with the G of the stage (rows r33)
        return float(st["combine"].get("G", 1))
    if x == "NG3":   # xfft: N G when the per-parent FFT length G is not a power of two (radix-3 / mixed FFTW plans)
        G = int(st["combine"].get("G", 1))
        return float(st["N"]) * float(G) if (G > 0 and (G & (G - 1)) != 0) else 0.0
    if x == "N_SPARSE":   # sparse-fill class setup / L3 refill penalty for INCOH_DIRECT/child_batch col1
        p = min(1.0, max(1e-6, float(phi if phi is not None else 1.0)))
        return float(st["N"]) / max(1.0, p * 500.0)
    return 1.0


def _match(rows, kernel, variant, scope, regime):
    """Most specific row: exact key first, then variant '*', then regime '*'."""
    best = None
    for r in rows:
        k = r["key"]
        if k["kernel"] != kernel:
            continue
        sc = 0
        for f, v in (("variant", variant), ("scope", scope), ("regime", regime)):
            rv = k.get(f, "*")
            if rv == v:
                sc += 2
            elif rv == "*":
                sc += 0
            else:
                sc = -1
                break
        if sc >= 0 and (best is None or sc > best[0]):
            best = (sc, r)
    return best[1] if best else None


def row_ns(r, xv, xv2=0.0, xv3=0.0):
    m = r["model"]
    return max(0.0, float(m.get("a_ns", 0.0)) + float(m.get("b_ns", 0.0)) * float(xv)
               + float(m.get("c_ns", 0.0)) * float(xv2) + float(m.get("d_ns", 0.0)) * float(xv3))


def dedup(rows, merge, x):
    """Evaluated templates per enumerated child of a list stage (de-duplication of overlapping windows)."""
    r = _match(rows, "dedup", merge, "list", "*")
    if r is None:
        return 1.0
    a, b = float(r["model"]["a_ns"]), float(r["model"]["b_ns"])
    return 1.0 / (1.0 / max(1e-6, a) + b * max(0.0, x))


def stage_price(rows, kind, variant, regime, N, G=1, phi=None, cells=None, n_tpl=None, n_child=None, n_surv=0.0,
                last=False, q=None, lattice="fftgrid", full_ns_term=None, merge=None, n_parent=None):
    """c(T_k, N_k, phi_k, bank) of one list stage in seconds: dict(list=..., shared=..., best=..., parts).
    T_k enters through the shape (N, G) and the spectra row of the stage, not here. phi = n_tpl / cells.
    The shared option exists only for incoherent list stages on an FFT grid (stage_price -> None else)."""
    xs = {"N": float(N), "NG": float(N) * float(G), "q": float(q or 0.0), "1": 1.0}
    r = _match(rows, kind, variant, "list", regime)
    comb = (n_tpl or 0.0) * row_ns(r, xs[r["model"]["x"]]) * 1e-9 if r else None
    rc = _match(rows, "children", lattice, "list", "last" if last else "inner")
    ch = (n_child or 0.0) * row_ns(rc, float(G) if rc and rc["model"].get("x") == "G" else 1.0) * 1e-9 if rc else 0.0
    rs = _match(rows, "select", "*", "list", "*")
    sel = 0.0
    if rs:
        sel = ((n_tpl or 0.0) * float(rs["model"]["a_ns"]) + float(n_surv or 0.0) * float(rs["model"]["b_ns"])) * 1e-9
    out = {"list": None if comb is None else comb + ch + sel, "combine": comb, "children": ch, "select": sel,
           "shared": None}
    if kind == "INCOH_DIRECT" and lattice == "fftgrid" and cells:
        rsh = _match(rows, "shared", "*", "list", "*")
        if rsh is not None:
            ns_cell = row_ns(rsh, float(N))
            m = rsh["model"]
            if "parent_ns" in m:
                # shared option: full pass over the stage's clip box G (M_k cells x N terms) + parent pass
                # (mask built per stage k-1 survivor, no children enumerated) + per stage-k survivor records;
                # select of the stage is the same in both evaluations
                par = (float(m["parent_ns"]) * float(n_parent or 0.0) + float(m.get("surv_ns", 0.0)) * float(n_surv or 0.0)) * 1e-9
                out["shared"] = cells * ns_cell * 1e-9 + par + sel
                out["shared_parts"] = {"full_pass": cells * ns_cell * 1e-9, "parent_pass": par, "select": sel}
            else:   # placeholder form: children enumeration kept for the mask
                out["shared"] = cells * ns_cell * 1e-9 + ch + sel
            out["shared_status"] = rsh.get("status", "measured")
    cands = [v for v in (out["list"], out["shared"]) if v is not None]
    out["best"] = min(cands) if cands else None
    out["choice"] = "shared" if (out["shared"] is not None and out["list"] is not None and out["shared"] < out["list"]) \
        else "list"
    return out


# Fixed per-tile cost (prep + spectra + pass) of fd / fdd-tiled plans, calibrated on 23
# reference tiles: measured fixed s/tile =
# A + B x (rows' pass + spectra s/tile), relative-weighted LSQ, median |err| 11 %, max 35 %.
TILE_FIXED_A_S = 0.2082
TILE_FIXED_B = 0.2818

# Stage-0 (INCOH_DIRECT full-bank StackSlide) working-set multiplier for fd / fdd-tiled plans on
# the reference host (AMD EPYC 4565P: L2 = 1 MiB/core, L3 = 32 MiB/CCX). Active frequency-sweep bytes across N segments
# W_act = N * ceil(tile_df * T_seg * P) * bpe, plus fdd-drift column spread c_fdd = tile_dfdd * tmax * T_seg^2 / 2:
#   f_ws(W_act, c_fdd) = 1 + A2 * (W_act/L2)/(1 + W_act/L2) + A3 * (W_act/L3_eff)^4/(1 + (W_act/L3_eff)^4)
#                        + AFDD * (c_fdd/(CFDD0 + c_fdd))
# Two-stage fit on 24 train shapes (22 faithful slices + 2 real full tiles across 4 N4 designs), validated on 14
# strictly held-out shapes (RMS 10.93% -> 2.74%, med|err| 7.37% -> 1.87%, max|err| 22.58% -> 5.66%).
# Untiled plans (n_fd <= 1 and n_fdd <= 1) are never modified (mult = 1.0).
TILE_WS_L2_B = float(1 << 20)
TILE_WS_L3_EFF_B = float(28 << 20)   # 0.875 x 32 MiB EPYC 4565P L3
TILE_WS_A2 = 0.0450
TILE_WS_A3 = 0.2450
TILE_WS_P3 = 4.0
TILE_WS_AFDD = 0.0841
TILE_WS_CFDD0 = 6.0


def tile_working_set(plan, tc=None):
    """Stage-0 working-set multiplier for fd / fdd-tiled INCOH_DIRECT full-bank plans.
    Returns None for untiled plans (n_fd <= 1 and n_fdd <= 1) or non-INCOH_DIRECT stage 0."""
    from . import planner_shapes as S
    if tc is None:
        tc = S._tile_band_components(plan)
    if tc["n_fd"] <= 1 and tc["n_fdd"] <= 1:
        return None
    stages = plan.get("stages") or []
    if not stages:
        return None
    st0 = stages[0]
    if (st0.get("combine") or {}).get("kind") != "INCOH_DIRECT":
        return None
    if (st0.get("bank") or {}).get("kind") == "children":
        return None
    sp0 = next((s for s in plan.get("spectra", []) if s.get("id") == st0.get("spectra")), None)
    if sp0 is None or sp0.get("T_seg") is None:
        return None
    T_seg = float(sp0["T_seg"])
    n_seg = int((sp0.get("segments") or {}).get("count", len((sp0.get("segments") or {}).get("list", [1]))))
    P = float(sp0.get("P", 1))
    bpe = (2 if sp0.get("storage") == "f16c" else 4) if sp0.get("emit", "power") == "power" else 16
    nb_act = int(math.ceil(max(0.0, float(tc["tile_df"])) * T_seg * P))
    w_act = float(max(1, n_seg) * max(1, nb_act) * bpe)
    tmax = 0.5 * float(max(1, n_seg)) * T_seg
    c_fdd = max(0.0, float(tc.get("tile_dfdd", 0.0) or 0.0)) * tmax * T_seg * T_seg * 0.5
    r2 = w_act / TILE_WS_L2_B
    r3 = (w_act / TILE_WS_L3_EFF_B) ** TILE_WS_P3
    rf = (c_fdd / (TILE_WS_CFDD0 + c_fdd)) if c_fdd > 0.0 else 0.0
    mult = 1.0 + TILE_WS_A2 * (r2 / (1.0 + r2)) + TILE_WS_A3 * (r3 / (1.0 + r3)) + TILE_WS_AFDD * rf
    return {"mult": mult, "w_act_bytes": w_act, "c_fdd": c_fdd}


def plan_cost(plan, table, rows_doc, counters=None, allow_shared=False, geo_scale=1.0, count_mode="countfix", layout=None, dedup="row"):
    """Price a plan with the probe table + production rows. counters: optional executor counters of the same plan
    ({"stages": [{"units": {...}}...]} or the per_stage list of a vernier.run result) -> price-only check (counts
    from the executor instead of the planner). Returns dict(core_s_raw, per_stage, groups, ...)."""
    from . import prices as P
    from . import planner_shapes as S
    from . import price_counts as PCN
    rows = rows_doc["rows"] if isinstance(rows_doc, dict) else rows_doc
    tab = table if (isinstance(table, dict) and table.get("schema") == "vernier-prices/1") else P.resolve_table(table)
    est = S.estimate_plan_units(plan)
    tc = S._tile_band_components(plan)
    groups = P._fast_kernel_calls(plan, est, tc, P.table_device(tab))
    kidx, _ = P.kernels_index(tab, threads=1, device=None)
    stages = plan["stages"]
    n_st = len(stages)
    cps = None
    if counters is not None:
        cps = counters["stages"] if isinstance(counters, dict) and "stages" in counters else \
            [s for s in counters if int(s.get("k", 0)) >= 0]
        cps = [s.get("units", s) for s in cps]
    # planner counts per stage (price_counts: cost-model counts, never read by the certifier); count_mode "pricewm" =
    # legacy count path (children x de-dup, survivors x de-dup), "countfix" = calibrated distinct counts
    tpl, chl, srv, kgrid = [], [], [], []
    if cps is not None:
        for k in range(n_st):
            u = cps[k]
            tpl.append(float(u.get("template", 0.0)))
            chl.append(float(u.get("child", 0.0)))
            srv.append(float(u.get("survivor", 0.0)))
            kgrid.append(None)
    else:
        for c in PCN.plan_counts(plan, est, rows, mode=count_mode, layout=layout, dedup=dedup):
            tpl.append(c["templates"])
            chl.append(c["children"])
            srv.append(c["survivors"])
            kgrid.append(c.get("K_grid"))
    per = [{"k": k, "key": list(stage_key(plan, k)), "templates": tpl[k], "children": chl[k], "survivors": srv[k],
            "s": 0.0, "parts": {}} for k in range(n_st)]
    pre = {"pass": 0.0, "spectra": 0.0}
    out_groups = []
    from . import stagedesc as SD
    for g in groups:
        gk = g["kernel"]
        k = g.get("stage")
        ns, unit, how = P._lookup_kernel_ns(kidx, g, scalar_table=tab)
        n = float(g["units"].get(unit, 0.0)) if unit else 0.0
        src = how
        r = None
        if gk in ("pass", "spectra") and ns is not None:
            sp_k = None
            if gk == "spectra":
                sp_k = next((sp for sp in plan["spectra"] if sp["id"] == g.get("provider")), None)
            r = _match(rows, gk, g["variant"], "*", (sp_k or {}).get("emit", "*") if gk == "spectra" else "*")
            if r is not None and r["model"].get("x") == "probe":   # production = a + b x probe price
                ns, src = row_ns(r, ns), "row"
        if gk == "children":
            kern, lat, scope, regime = children_key(plan, k)
            r = _match(rows, "children", lat, "list", regime)
            n = chl[k]
            if r is not None:
                ns, unit, src = row_ns(r, x_value(r["model"].get("x", "1"), plan, k)), "child", "row"
        elif gk in ("INCOH_DIRECT", "INCOH_TREE", "COH_SEGCOMB", "COH_DIRECT", "MAXPLUS_TRACK"):
            kind, var, scope, regime = stage_key(plan, k)
            r = _match(rows, kind, var, scope, regime)
            if r is None and kind == "INCOH_DIRECT" and scope == "list" and regime == "a3star":
                # Backward compatibility with older row files lacking the dedicated a3star list row
                r = _match(rows, kind, var, scope, "strips")
            if r is None and kind == "INCOH_DIRECT" and regime.startswith("a3star:q"):
                # Strided stage-0 banks above the fitted q0 classes (exec_res pc x2 on q0 = 3 -> q0 = 6)
                # take the widest fitted stride class (q4+, rows r77) instead of the probe price; row files without it
                # (r33 and older) keep their behaviour
                r = _match(rows, kind, var, scope, "a3star:q4")
            n = tpl[k]
            if r is not None:
                q = srv[k] / max(1.0, tpl[k])
                kg_k = kgrid[k]
                phi_k = (tpl[k] / max(1.0, float(kg_k))) if (kg_k is not None and float(kg_k) > 0.0) else None
                x2 = x_value(r["model"]["x2"], plan, k, q=q, phi=phi_k) if r["model"].get("x2") else 0.0
                x3 = x_value(r["model"]["x3"], plan, k, q=q, phi=phi_k) if r["model"].get("x3") else 0.0
                x1 = (float(ns) if unit == "template" and ns is not None else None) if r["model"]["x"] == "probe" \
                    else x_value(r["model"]["x"], plan, k, q=q, phi=phi_k)
                if x1 is not None:
                    ns, unit, src = row_ns(r, x1, x2, x3) * exec_res_col_factor(plan, k, r), "template", "row"
            elif unit != "template" and ns is not None:
                n = float(g["units"].get(unit, 0.0))
        if gk == "pass" and r is not None and r["model"].get("n") == "exec_pass" and (count_mode != "pricewm" or cps is not None):
            n = PCN.pass_samples(plan)   # row fitted on the executor's pass samples (2 T_read read_bw per tile)
        if gk in ("pass", "spectra"):
            n *= float(geo_scale)   # counters of a sub-box / several tiles: geometric units scale with the box
        s = n * (ns or 0.0) * 1e-9
        g2 = {"kernel": gk, "variant": g["variant"], "stage": k, "unit": unit, "n": n, "ns": ns, "s": s, "src": src}
        out_groups.append(g2)
        if gk == "pass":
            pre["pass"] += s
        elif gk == "spectra":
            pre["spectra"] += s
            # attribute to the first stage that reads it
            for kk, st in enumerate(stages):
                if st["spectra"] == g.get("provider"):
                    per[kk]["parts"]["spectra"] = per[kk]["parts"].get("spectra", 0.0) + s
                    per[kk]["s"] += s
                    break
        else:
            if gk != "children" and k is not None:
                # s0k kernel (1.0 unless the stage names impl "s0k"); rows measured with s0k (s0k_in_rows, rows s3) carry it
                f_s0k = 1.0 if (isinstance(rows_doc, dict) and rows_doc.get("s0k_in_rows")) else s0k_combine_factor(plan, k)
                if f_s0k != 1.0:
                    s *= f_s0k
                    g2["s"] = s
                    g2["s0k_factor"] = f_s0k
            per[k]["parts"][gk if gk == "children" else "combine"] = s
            per[k]["s"] += s
    rs = _match(rows, "select", "*", "*", "*")
    for k in range(n_st):
        scope = "list" if k > 0 else "full"
        r = _match(rows, "select", "*", scope, "*") or rs
        if r is None:
            continue
        s = (tpl[k] * float(r["model"]["a_ns"]) + srv[k] * float(r["model"]["b_ns"])) * 1e-9
        per[k]["parts"]["select"] = s
        per[k]["s"] += s
        out_groups.append({"kernel": "select", "variant": "*", "stage": k, "unit": "template+survivor",
                           "n": tpl[k], "ns": None, "s": s, "src": "row"})
    # shared option per incoherent list stage on an FFT grid
    shared = []
    if True:
        for k in range(1, n_st):
            kind, var, scope, regime = stage_key(plan, k)
            if kind != "INCOH_DIRECT" or scope != "list" or _lattice(stages[k]) != "fftgrid":
                continue
            if cps is None and kgrid[k] is not None and float(kgrid[k]) > 0.0:
                M_all = float(kgrid[k])
            else:
                try:
                    M, _ = SD.grid_cells(plan, k, est=est, n_tiles=tc["n_tiles"])
                except Exception:  # noqa: BLE001
                    continue
                M_all = M * float(tc["n_tiles"]) if cps is None else M
            sp = stage_price(rows, kind, var, regime, int(stages[k]["N"]), phi=tpl[k] / max(1.0, M_all),
                             cells=M_all, n_tpl=tpl[k], n_child=chl[k], n_surv=srv[k],
                             last=(k == n_st - 1), lattice="fftgrid", n_parent=srv[k - 1])
            shared.append({"k": k, "phi": tpl[k] / max(1.0, M_all), "cells": M_all, "list_s": sp["list"],
                           "shared_s": sp["shared"], "choice": sp["choice"], "status": sp.get("shared_status"),
                           "list_parts": {"combine": sp["combine"], "children": sp["children"], "select": sp["select"]},
                           "shared_parts": sp.get("shared_parts")})
            if allow_shared and sp["choice"] == "shared":
                per[k]["s"] += sp["shared"] - sp["list"]
                per[k]["parts"]["shared_delta"] = sp["shared"] - sp["list"]
    tile_fixed = None
    tile_ws = None
    if (tc["n_fd"] > 1 or tc["n_fdd"] > 1) and cps is None:
        # fd / fdd-tiled plans price their fixed per-tile part by the calibrated law (rows over-price it ~3.5x)
        old_fixed = pre["pass"] + pre["spectra"]
        new_fixed = float(tc["n_tiles"]) * TILE_FIXED_A_S + TILE_FIXED_B * old_fixed
        scale = new_fixed / old_fixed if old_fixed > 0.0 else 0.0
        for kk in range(n_st):
            sp_s = per[kk]["parts"].get("spectra")
            if sp_s:
                per[kk]["parts"]["spectra"] = sp_s * scale
                per[kk]["s"] += sp_s * (scale - 1.0)
        pre = {"pass": pre["pass"] * scale, "spectra": pre["spectra"] * scale}
        if old_fixed <= 0.0:
            pre["pass"] = new_fixed
        tile_fixed = {"n_tiles": float(tc["n_tiles"]), "rows_s": old_fixed, "fixed_s": new_fixed}
        # Stage-0 INCOH_DIRECT full-bank working-set multiplier (L2/L3 active sweep + fdd column spread)
        tw = tile_working_set(plan, tc=tc) if (rows_doc.get("tile_ws", True) if isinstance(rows_doc, dict) else True) else None
        if tw is not None and tw["mult"] != 1.0 and n_st > 0:
            st0_comb = per[0]["parts"].get("combine", 0.0)
            if st0_comb > 0.0:
                delta = st0_comb * (tw["mult"] - 1.0)
                per[0]["parts"]["combine"] = st0_comb + delta
                per[0]["s"] += delta
                for g2 in out_groups:
                    if g2.get("stage") == 0 and g2.get("kernel") == "INCOH_DIRECT":
                        g2["s"] *= tw["mult"]
                        if g2.get("ns") is not None:
                            g2["ns"] *= tw["mult"]
                tile_ws = dict(tw, base_s=st0_comb, scaled_s=st0_comb + delta)
    tot = pre["pass"] + sum(p["s"] for p in per)
    return {"core_s_raw": tot, "pass_s": pre["pass"], "spectra_s": pre["spectra"], "per_stage": per,
            "tile_fixed": tile_fixed, "tile_ws": tile_ws,
            "groups": out_groups, "shared": shared, "counts": "executor" if cps is not None else "planner",
            "rows_fingerprint": rows_doc.get("fingerprint") if isinstance(rows_doc, dict) else None}
