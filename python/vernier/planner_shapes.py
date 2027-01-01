# SPDX-License-Identifier: GPL-3.0-or-later
"""Ladder shapes, box scaling, plan translators (vernier-plan/1), RAM & unit estimators."""
import copy
import contextlib
import math
import os
import re
from scipy import stats

from . import impls as _impls
from . import plan as _plan
from . import prices as _prices

SHAPES = (
    "azf_zoom",
    "fdmt_subcoh_zoom",
    "mtf",
    "sc_bcc",
    "ss_chain",
    "h",
    "coherent_prefix",
    "delta_tracked",
)

DAY = 86400.0
YEAR = 365.0 * DAY
REF_B = 1480.0
REF_F_LO = 20.0
REF_F_HI = 1500.0
REF_TAU_S = 330.0 * 365.25 * DAY  # 10414008000 s (Cas A age)
REF_GPS0 = 1368975618.0

# REF_BOX sky: a rounded Cas A position for the Gaussian benchmark (antenna patterns only); it lies ~50 arcsec from the
# CCO. Real-data Cas A searches must use vernier.skybudget.CAS_A_CCO propagated to the data epoch (position_at) and
# check the full-year stages against skybudget.cell_radius (the position offset matters at full-year coherence).
REF_BOX = {
    "sky": {"ra": 6.1237, "dec": 1.0267},
    "ref_time_gps": REF_GPS0 + 0.5 * YEAR,
    "f": [REF_F_LO, REF_F_HI],
    "fd": {"rule": "age", "tau_s": REF_TAU_S},
    "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": REF_TAU_S},
    "rect_at_fmax": "per_tile",   # default: the age rules at each tile's own f_hi
    "pad": "R2",
}

# The box the certified atlas rows were conformed and certified on: the reference box with the rectangle at f_hi. Their
# stored plans, certificates (plan_sha256) and Lean records refer to it; AtlasEntry.to_design, lean_record and the atlas
# tools rebuild rows on ATLAS_BOX, the planner's default problem is REF_BOX (per-tile).
ATLAS_BOX = dict(REF_BOX, rect_at_fmax=True)

REF_DATA_LAYOUT = {
    "detectors": ["H1", "L1"],
    "window_gps": [REF_GPS0, REF_GPS0 + YEAR],
    "T_read": YEAR,
    "T_sft": 1800.0,
    "layout_sha256": None,
    "noise": "known",
    "line_mask_sha256": None,
}


def canonical_shape(family_str):
    """Map any design-family label (historical or unified naming) to one of the 8 canonical Vernier SHAPES."""
    if not family_str:
        return "fdmt_subcoh_zoom"
    s = str(family_str).strip()
    sl = s.lower()
    if sl in SHAPES:
        return sl
    if "azf" in sl or s in ("G-ib", "R3ps"):
        return "azf_zoom"
    if "mtf" in sl or s.startswith("N3"):
        return "mtf"
    if "sc-bcc" in sl or "sc_bcc" in sl or s.startswith("N4"):
        return "sc_bcc"
    if "ss-chain" in sl or "stackslide" in sl or sl.startswith("s2") or sl.startswith("s3") or sl.startswith("s4"):
        return "ss_chain"
    if s == "H" or sl.startswith("h:") or sl.startswith("r10") or sl.startswith("r11") or sl.startswith("r16_h"):
        return "h"
    if s in ("C", "B") or sl.startswith("c:") or sl.startswith("b:") or "coherent_prefix" in sl:
        return "coherent_prefix"
    if "shv" in sl or "viterbi" in sl or "wander" in sl or "delta" in sl or "maxplus" in sl:
        return "delta_tracked"
    if any(k in sl for k in ("fdmt", "subcoh", "n1", "n2", "r9", "r15", "short-inc", "hybrid")):
        return "fdmt_subcoh_zoom"
    return "fdmt_subcoh_zoom"


def box_bandwidth(box):
    f_lo, f_hi = float(box["f"][0]), float(box["f"][1])
    return max(1e-6, f_hi - f_lo)


def box_fd_span(box):
    f_hi = float(box["f"][1])
    fd = box["fd"]
    if fd["rule"] == "range":
        return abs(float(fd["hi"]) - float(fd["lo"]))
    # age rule: [-f/tau, 0]
    return f_hi / float(fd["tau_s"])


def box_fdd_span(box):
    f_hi = float(box["f"][1])
    fdd = box["fdd"]
    if fdd["rule"] == "range":
        return abs(float(fdd["hi"]) - float(fdd["lo"]))
    if fdd["rule"] == "age":
        return float(fdd["k_hi"]) * f_hi / (float(fdd["tau_s"]) ** 2)
    # braking rule n fd^2 / f: the executed bounding rectangle (bank.c vn__box_bounds / tiles.c; it was
    # (n_hi - n_lo) fd_max^2 / f_hi, 1.4 f_hi / f_lo below the executed range for n in [2, 7])
    f_lo = max(1e-3, float(box["f"][0]))
    fdr = box["fd"]
    if fdr["rule"] == "range":
        lo, hi = float(fdr["lo"]), float(fdr["hi"])
    else:
        lo, hi = -f_hi / float(fdr["tau_s"]), 0.0
    q_min = 0.0 if (lo <= 0.0 <= hi) else min(lo * lo, hi * hi)
    q_max = max(lo * lo, hi * hi)
    v = [float(n) * q / f for n in (fdd["n_lo"], fdd["n_hi"]) for q in (q_min, q_max) for f in (f_lo, max(1e-3, f_hi))]
    from . import twins_bank as _tb
    cap = _tb.braking_cap(box, f_hi)                 # braking wedge AND age box
    ta = _tb.agecons_tau(box)
    if ta > 0 and not fdd.get("k_hi"):               # age-consistent cap of the bounding rectangle
        cap = min(cap, _tb.agecons_cap(ta, lo, hi, f_lo))
    return min(max(v), cap) - min(min(v), cap)


def box_volume_ratio(box, ref_box=None):
    """Dimensionless search-space volume ratio (B * |fd| * |fdd|) relative to the Cas A reference box on which the atlas
    rows are priced and certified (ATLAS_BOX, the rectangle), so a per-tile box scales the rows' costs by its area
    factor whatever the default problem box is."""
    ref = ref_box or ATLAS_BOX
    vol = box_bandwidth(box) * max(1e-30, box_fd_span(box)) * max(1e-45, box_fdd_span(box))
    rvol = box_bandwidth(ref) * max(1e-30, box_fd_span(ref)) * max(1e-45, box_fdd_span(ref))
    # per-tile boxes: the executed (fd, fdd) area relative to the rectangle (per-tile staircase at 2 Hz tiles); 1 for the
    # rectangle, so rect boxes are unchanged
    if box.get("rect_at_fmax", True) == "per_tile":
        vol *= box_area_factor(box, 2.0)
    if ref.get("rect_at_fmax", True) == "per_tile":
        rvol *= box_area_factor(ref, 2.0)
    return max(1e-12, vol / rvol)


def plan_has_anchored_bank(plan_doc):
    """True if a stage bank is anchored on its provider's columns (I4); per-tile boxes do not support those."""
    from . import twins_bank as _tb
    try:
        return any(_tb.plan_bank_geom(plan_doc, k)["anchored"] for k in range(len(plan_doc["stages"])))
    except (KeyError, ValueError, ZeroDivisionError):
        return True


def per_tile_fallback(plan_doc):
    """A per-tile plan whose design has anchored banks falls back to the rectangle (in place; returns it)."""
    if plan_doc.get("box", {}).get("rect_at_fmax") == "per_tile" and plan_has_anchored_bank(plan_doc):
        plan_doc["box"]["rect_at_fmax"] = True
    return plan_doc


def box_tile_spans(box, tile_df_hz=None):
    """[(w, fd_span, fdd_span)] of the f slices the executor searches. rect / per-f boxes: one slice over the
    whole band with the f_max spans (the planner's convention). per_tile boxes ('rect_at_fmax': 'per_tile'): one slice
    per f tile (tiles.c grid, tile_df_hz = prep.tile.df_hz) with the age rules at the tile's f_hi (the covering f pad
    of tiles.c per_tile_ranges, <= 1e-3 Hz, is left out of this analytic model; the bank twin counts it exactly)."""
    B = box_bandwidth(box)
    if box.get("rect_at_fmax") != "per_tile":
        return [(B, box_fd_span(box), box_fdd_span(box))]
    from . import twins_bank as _tb
    if _tb.agecons_tau(box) > 0:                   # age-consistent region: priced at its area (box_tile_spans_np)
        w_, a_, c_ = box_tile_spans_np(box, tile_df_hz)
        return [(float(x), float(y), float(z)) for x, y, z in zip(w_, a_, c_)]
    f0, f1 = float(box["f"][0]), float(box["f"][1])
    df = float(tile_df_hz or 0.0)
    n = max(1, int(math.ceil(B / df * (1.0 - 1e-12)))) if df > 0.0 else 1
    w = B / n
    out = []
    for i in range(n):
        fh = f1 if i == n - 1 else f0 + w * (i + 1)
        sub = dict(box, f=[f0 + w * i, fh])        # the tile's own f range (braking spans use its f_lo)
        out.append((w, box_fd_span(sub), box_fdd_span(sub)))
    return out


def _np_max(x, lo):
    import numpy as _np
    return _np.maximum(x, lo)


def box_tile_spans_np(box, tile_df_hz=None):
    """Vectorised box_tile_spans: numpy arrays (w, fd_span, fdd_span), same per-tile formulas."""
    import numpy as _np
    if box.get("rect_at_fmax") != "per_tile":
        return (_np.array([box_bandwidth(box)]), _np.array([box_fd_span(box)]), _np.array([box_fdd_span(box)]))
    f0, f1 = float(box["f"][0]), float(box["f"][1])
    B = box_bandwidth(box)
    df = float(tile_df_hz or 0.0)
    n = max(1, int(math.ceil(B / df * (1.0 - 1e-12)))) if df > 0.0 else 1
    w = B / n
    i = _np.arange(n, dtype=float)
    fh = f0 + w * (i + 1.0)
    fh[-1] = f1
    fl = f0 + w * i
    fd = box["fd"]
    if fd["rule"] == "range":
        fd_lo = _np.full(n, float(fd["lo"])); fd_hi = _np.full(n, float(fd["hi"]))
    else:
        fd_lo = -fh / float(fd["tau_s"]); fd_hi = _np.zeros(n)
    fds = _np.abs(fd_hi - fd_lo)
    fdd = box["fdd"]
    if fdd["rule"] == "range":
        fdds = _np.full(n, abs(float(fdd["hi"]) - float(fdd["lo"])))
    elif fdd["rule"] == "age":
        fdds = float(fdd["k_hi"]) * fh / (float(fdd["tau_s"]) ** 2)
    else:
        q_min = _np.where((fd_lo <= 0.0) & (fd_hi >= 0.0), 0.0, _np.minimum(fd_lo * fd_lo, fd_hi * fd_hi))
        q_max = _np.maximum(fd_lo * fd_lo, fd_hi * fd_hi)
        flo = _np.maximum(1e-3, fl)
        fhi = _np.maximum(1e-3, fh)
        vals = [float(nn) * q / ff for nn in (fdd["n_lo"], fdd["n_hi"]) for q in (q_min, q_max) for ff in (flo, fhi)]
        from . import twins_bank as _tb
        cap = _tb.braking_cap(box, 1.0) * fh                            # age cap at the tile's f_hi
        fdds = _np.minimum(_np.max(vals, axis=0), cap) - _np.minimum(_np.min(vals, axis=0), cap)
        if _tb.agecons_tau(box) > 0 and fd["rule"] == "age":
            # price the age-consistent region by its (fd, fdd) area per tile, not its bounding rectangle:
            # the effective fdd span is area / fd span (the executor's polytope keeps ~ the area plus the pads)
            fdds = agecons_area_np(box, flo, fhi) / _np.maximum(fds, 1e-300)
    return _np.full(n, w), fds, fdds


AGECONS_QUAD_N = 257   # Simpson nodes in |fd| per tile for the age-consistent area


def agecons_area_np(box, fl, fh):
    """(fd, fdd) area of the age-consistent braking region of per-tile boxes with f in [fl, fh] (arrays):
    fd in [-fh / tau_s, 0], n_lo fd^2 / fh <= fdd <= min(n_hi fd^2 / fl, |fd| / tau_a + fd^2 / fl, k_hi fh / tau^2)
    (the per-tile rules at the tile's f ends, as box_tile_spans_np). Composite Simpson over |fd| (the integrand is
    piecewise quadratic with at most two kinks; error < 1e-4 relative at 257 nodes)."""
    import numpy as _np
    from . import twins_bank as _tb
    fdd = box["fdd"]
    ta = _tb.agecons_tau(box)
    tau = float(box["fd"]["tau_s"])
    n_lo, n_hi = float(fdd["n_lo"]), float(fdd["n_hi"])
    fl = _np.atleast_1d(_np.asarray(fl, dtype=float))
    fh = _np.atleast_1d(_np.asarray(fh, dtype=float))
    X = fh / tau
    t = _np.linspace(0.0, 1.0, AGECONS_QUAD_N)
    x = X[:, None] * t[None, :]
    q = x * x
    up = _np.minimum(n_hi * q / fl[:, None], x / ta + q / fl[:, None])
    capk = _tb.braking_cap(box, 1.0)
    if math.isfinite(capk):
        up = _np.minimum(up, capk * fh[:, None])
    h = _np.maximum(up - n_lo * q / fh[:, None], 0.0)
    wts = _np.ones(AGECONS_QUAD_N)
    wts[1:-1:2] = 4.0
    wts[2:-1:2] = 2.0
    return (h @ wts) * (X / (3.0 * (AGECONS_QUAD_N - 1)))


def box_area_factor(box, tile_df_hz=None):
    """Executed (fd, fdd) area integrated over f, relative to the rectangle B * fd_span(f_max) * fdd_span(f_max).
    rect: 1. per_tile: the staircase sum (box_tile_spans). per-f (rect_at_fmax false): exact integral of the age
    rules ((f1^3 - f0^3) / (3 f1^2 B) with both age rules, (f1^2 - f0^2) / (2 f1 B) with one)."""
    mode = box.get("rect_at_fmax", True)
    if mode == "per_tile":
        B, fd, fdd = box_bandwidth(box), box_fd_span(box), box_fdd_span(box)
        if fd <= 0.0 or fdd <= 0.0:
            return 1.0
        w, a, c = box_tile_spans_np(box, tile_df_hz)
        return float((w * a * c).sum()) / (B * fd * fdd)
    if bool(mode):
        return 1.0
    f0, f1 = float(box["f"][0]), float(box["f"][1])
    n_age = int(box["fd"]["rule"] == "age") + int(box["fdd"]["rule"] == "age")
    if n_age == 2:
        return (f1 ** 3 - f0 ** 3) / (3.0 * f1 * f1 * (f1 - f0))
    if n_age == 1:
        return (f1 * f1 - f0 * f0) / (2.0 * f1 * (f1 - f0))
    return 1.0


def is_reference_box(box, data_layout=None, rtol=1e-2):
    """Return True if (box, data_layout) matches the Cas A reference problem within rtol (same fd / fdd rules, and
    bandwidth, f_hi and spans within rtol). The rules are compared first: a braking box with n_hi - n_lo = k_hi has the
    age box's span but other sources (before, such boxes were planned as the reference age box)."""
    fd, fdd, rfd, rfdd = box["fd"], box["fdd"], REF_BOX["fd"], REF_BOX["fdd"]
    if fd.get("rule") != rfd["rule"] or fdd.get("rule") != rfdd["rule"]:
        return False
    if abs(float(fdd.get("k_hi", rfdd["k_hi"])) / float(rfdd["k_hi"]) - 1.0) > rtol:
        return False
    b_ok = abs(box_bandwidth(box) / REF_B - 1.0) <= rtol and abs(float(box["f"][1]) / REF_F_HI - 1.0) <= rtol
    fd_ok = abs(box_fd_span(box) / box_fd_span(REF_BOX) - 1.0) <= rtol
    fdd_ok = abs(box_fdd_span(box) / box_fdd_span(REF_BOX) - 1.0) <= rtol
    if not (b_ok and fd_ok and fdd_ok):
        return False
    if data_layout is not None:
        w = data_layout.get("window_gps", REF_DATA_LAYOUT["window_gps"])
        if (float(w[1]) - float(w[0])) < 0.99 * YEAR:
            return False
    return True


def data_window_span(data_layout):
    w = data_layout["window_gps"]
    return max(1.0, float(w[1]) - float(w[0]))


def _snap_P(p_val):
    p_val = float(p_val)
    for cand in (1, 2, 4, 8, 16):
        if p_val <= cand * 1.1:
            return cand
    return 16


def _chi2_threshold(dof, q):
    """Upper-tail threshold x such that P(chi2_dof >= x) = q (safe for very small q)."""
    dof = max(1, int(dof))
    q = min(0.999999, max(1e-300, float(q)))
    try:
        x = float(stats.chi2.isf(q, dof))
        if math.isfinite(x) and x > 0:
            return round(x, 6)
    except Exception:
        pass
    # Asymptotic Wilson-Hilferty / exact large-deviation fallback for q < 1e-300
    lq = -math.log(q)
    return round(float(dof + 2.0 * lq + 2.0 * math.sqrt(dof * lq)), 6)


def _normalize_box(box):
    b = copy.deepcopy(box)
    b.setdefault("rect_at_fmax", True)
    b.setdefault("pad", "R2")
    return b


def _stage_metric_3x3(T, L, N, metric):
    """Exact 3x3 diagonal/off-diagonal metric entries (g00, g02, g11, g22) matching src/bank/metric.c:vn__gsemi."""
    if metric == "coh":
        Tg = float(T)
        g = 1.0
    else:
        g = float(max(1, int(N)))
        Tg = float(L) / g
    g2 = g * g
    Tg2 = Tg * Tg
    Tg4 = Tg2 * Tg2
    Tg6 = Tg4 * Tg2
    m2 = Tg2 * (g2 - 1.0) / 12.0
    m4 = Tg4 * (g2 - 1.0) * (3.0 * g2 - 7.0) / 240.0
    v1 = Tg2 / 12.0
    v2 = Tg4 / 720.0
    v3 = Tg6 / (36.0 * 448.0)
    c13 = Tg4 / 480.0
    s = (2.0 * math.pi) ** 2
    g00 = v1 * s
    g02 = (0.5 * v1 * m2 + c13) * s
    g11 = (v1 * m2 + v2) * s
    g22 = (0.25 * v1 * m4 + v2 * m2 + v3 + c13 * m2) * s
    return g00, g02, g11, g22


def _a3star_f_step_hz(T, L, N, metric, mu):
    """Uncontracted A3* (BCC) f-axis lattice step 2 * gen[0][0] matching src/bank/bank.c:vn_bank_realise."""
    g00, _, _, _ = _stage_metric_3x3(T, L, N, metric)
    return 4.0 * math.sqrt(max(1e-12, float(mu)) / 5.0) / math.sqrt(max(1e-30, g00))


# 5-smooth P (opt-in): provider oversampling values the executor accepts (src/exec/plan.c vn__spec_P_ok:
# r 2^k <= 64, r in {1, 3, 5, 9}).  The A3* stage-0 P choice uses "pow2" (default, unchanged) or "5smooth"
# (planner knob knobs={"a3star_p": "5smooth"}; context manager a3star_p_set).
A3STAR_P_SETS = {
    "pow2": (1, 2, 4, 8, 16, 32, 64),
    "5smooth": (1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 32, 36, 40, 48, 64),
}
_A3STAR_P_SET = "pow2"
# (A3STAR_5SMOOTH_P_MAX removed: an A/B benchmark showed a larger P costs up to 2.4x per stage-0 template)
A3STAR_5SMOOTH_TIE = 0.02      # contraction margin within which the smaller P wins


# A3* stage-0 orientation (opt-in). "100" (default, unchanged) | "auto": at the chosen P the bank
# takes orient "111" (body diagonal along f: uncontracted f step x sqrt(3)/2, same A3* covering) when that gives a
# larger contraction kappa at an integer stride q no larger than the [100] stride (fewer templates, no costlier
# stride class). Knob knobs={"a3star_orient": "auto"}; context manager a3star_orient_set.
# Knob mtf_geom: "family" (default: n3_to_plan and every atlas rebuild path rewrite the SC
# stages to the family design geometry, mtf_fidelity.conform_family_geometry) | "plan" (the old generic ladder translation). Env VERNIER_MTF_GEOM; context manager
# mtf_geom_set.
MTF_GEOM_MODES = ("plan", "family")
_MTF_GEOM = os.environ.get("VERNIER_MTF_GEOM", "family")


def mtf_geom_mode():
    return _MTF_GEOM


@contextlib.contextmanager
def mtf_geom_set(name):
    global _MTF_GEOM
    if name not in MTF_GEOM_MODES:
        raise ValueError(f"mtf_geom must be one of {list(MTF_GEOM_MODES)}, got {name!r}")
    old = _MTF_GEOM
    _MTF_GEOM = name
    try:
        yield
    finally:
        _MTF_GEOM = old


# Knob mtf_s0: stage-0 INCOH_TREE lattice of mtf plans. "native" (plan.c derive; certified by the executed
# stage-0 law) | "family" (designs whose family CS table is all zero run the family's L_sub plain coarse trees via an
# explicit bank.step: the family certificate then covers stage 0, mtf_fidelity.conform_stage0). Env VERNIER_MTF_S0;
# context manager mtf_s0_set.
MTF_S0_MODES = ("native", "family")
_MTF_S0 = os.environ.get("VERNIER_MTF_S0", "native")


def mtf_s0_mode():
    return _MTF_S0


@contextlib.contextmanager
def mtf_s0_set(name):
    global _MTF_S0
    if name not in MTF_S0_MODES:
        raise ValueError(f"mtf_s0 must be one of {list(MTF_S0_MODES)}, got {name!r}")
    old = _MTF_S0
    _MTF_S0 = name
    try:
        yield
    finally:
        _MTF_S0 = old


A3STAR_ORIENTS = ("100", "auto")
_A3STAR_ORIENT = "100"
_ORIENT_FSTEP = {"100": 1.0, "111": 0.86602540378443864676}


@contextlib.contextmanager
def a3star_orient_set(name):
    """Temporarily select the A3* stage-0 orientation rule ("100" | "auto"); restores the previous rule on exit."""
    global _A3STAR_ORIENT
    if name not in A3STAR_ORIENTS:
        raise ValueError(f"a3star_orient must be one of {list(A3STAR_ORIENTS)}, got {name!r}")
    old = _A3STAR_ORIENT
    _A3STAR_ORIENT = name
    try:
        yield
    finally:
        _A3STAR_ORIENT = old


# Opt-in: exact integer half-window of rect_window children stages. A child window must contain the
# child nearest (per axis, box cell) to every point of the parent's decoded cell: parent at y (child units) with the
# window centre r = floor(y + 0.5) (children.c enum_parent), so |y - r| <= 1/2, the point lies within R/2 of y
# (R = pstep / cstep) and its nearest child within 1/2 of the point: |c - r| <= 1 + R/2, i.e. win = floor(R/2 + 1).
# The default rule ceil(R/2 + 1/2) is the same except for R in (2j+1, 2j+2) (one node wider). Knob
# knobs={"win_exact": True}; env VERNIER_WIN_EXACT=1; context manager win_exact_set.
_WIN_EXACT = os.environ.get("VERNIER_WIN_EXACT", "0") == "1"


@contextlib.contextmanager
def win_exact_set(on):
    """Temporarily select the exact rect_window half-window rule; restores the previous rule on exit."""
    global _WIN_EXACT
    old = _WIN_EXACT
    _WIN_EXACT = old if on is None else bool(on)
    try:
        yield
    finally:
        _WIN_EXACT = old


def win_half(R):
    """Half-window (nodes) of a rect_window child stage for parent / child step ratio R > 0 (exact half-window knob)."""
    if _WIN_EXACT:
        return int(math.floor(0.5 * R + 1.0 + 1e-9))
    return int(math.ceil(0.5 * R + 0.5))


# Stage-0 'screen' kernel: exact uint16 screen + shared pair / quad sums, the DEFAULT kernel of the integer-stride sc_bcc stage 0
# (INCOH_DIRECT bcc; src/combine/incoh_s0k.c; EXACT, same survivors). Knob knobs={"s0k": False} restores the previous
# kernels (conform_s0k names impl "ref" on those stages); context manager s0k_set. The kernel keeps a uint16 code copy
# of the stage-0 rows (half the fp32 size + pads): s0k_code_bytes, counted by estimate_ram_bytes (tile fit) for every
# stage whose kernel is the screen kernel (impls.s0k_stage_q0).
_S0K = True
S0K_PAD = 2 * 256 + 1024 + 128   # zero codes on each side of a code row (S0K_PAD in incoh_s0k.c)


@contextlib.contextmanager
def s0k_set(on):
    """Temporarily select the screen stage-0 kernel (s0k) (True, the default) or the previous one (False)."""
    global _S0K
    old = _S0K
    _S0K = bool(on) and str(on).lower() not in ("0", "false", "off", "no")
    try:
        yield
    finally:
        _S0K = old


def conform_s0k(plan_doc):
    """Knob s0k = False (no-op under the default True): name impl "ref" (the previous kernels) on the stages
    whose default kernel is the s0k screen kernel. Idempotent."""
    if _S0K:
        return plan_doc
    for st in plan_doc.get("stages", []):
        c = st.get("combine") or {}
        if _impls.s0k_stage_q0(st) and c.get("impl", "default") in ("default", "s0k"):
            c["impl"] = "ref"
    return plan_doc


def s0k_code_bytes(n_seg, n_cols, n_bins, q0):
    """Bytes of the s0k code copy of a power provider read by an s0k stage (vn_s0k_qcopy_bytes)."""
    q0 = max(1, int(q0))
    sub = (int(n_bins) + q0 - 1) // q0 + 2 * S0K_PAD
    sub = (sub + 31) // 32 * 32
    return int(n_seg) * int(n_cols) * q0 * sub * 2


def a3star_stride(step, f_bin):
    """(q, kappa) of the largest integer stride q f_bin <= step (q >= 1), or (0, 1.0) when step < f_bin."""
    if not (f_bin > 0) or step < f_bin * (1.0 - 1e-12):
        return 0, 1.0
    q = max(1, int(math.floor(step / f_bin + 1e-12)))
    while q > 1 and q * f_bin > step * (1.0 + 1e-12):
        q -= 1
    if q * f_bin > step * (1.0 + 1e-12):
        return 0, 1.0
    return q, min(1.0, (q * f_bin) / step)


@contextlib.contextmanager
def a3star_p_set(name):
    """Temporarily select the A3* stage-0 P set ("pow2" | "5smooth"); restores the previous set on exit."""
    global _A3STAR_P_SET
    if name not in A3STAR_P_SETS:
        raise ValueError(f"a3star_p must be one of {sorted(A3STAR_P_SETS)}, got {name!r}")
    old = _A3STAR_P_SET
    _A3STAR_P_SET = name
    try:
        yield
    finally:
        _A3STAR_P_SET = old


def _a3star_contraction_5smooth(step, T, p_lo, p_hi):
    """5-smooth P choice in [p_lo, p_hi]: the largest contraction kappa = q0 f_bin / step; a smaller P wins within
    A3STAR_5SMOOTH_TIE of the best kappa.  The caller passes p_hi = the power-of-2 choice: a larger P costs more per
    stage-0 template (row footprint; measured A/B: P 4 -> 10 is 2.4x per template) than its contraction saves."""
    cands = []
    for P in A3STAR_P_SETS["5smooth"]:
        if P < p_lo or P > p_hi:
            continue
        f_bin = 1.0 / (float(P) * float(T))
        ratio = step / f_bin
        if ratio < 1.0:
            continue
        q0 = max(1, int(math.floor(ratio + 1e-12)))
        while q0 > 1 and q0 * f_bin > step * (1.0 + 1e-12):
            q0 -= 1
        if q0 * f_bin > step * (1.0 + 1e-12):
            continue
        cands.append((P, q0, min(1.0, (q0 * f_bin) / step)))
    if not cands:
        return None
    kbest = max(c[2] for c in cands)
    return min((c for c in cands if c[2] >= kbest - A3STAR_5SMOOTH_TIE), key=lambda c: c[0])


def _a3star_contraction(T, L, N, metric, mu, P_min=2, P_max=16):
    """Choose (P, f_stride_q0, contraction) so an A3* bank has an exact integer f-stride (I100 Lemma F3).

    Guarantees q0 >= 1 and q0 * f_bin <= step (contraction <= 1.0), enabling INCOH_DIRECT's fast path.
    Prefers the smallest valid power-of-2 P >= P_min achieving contraction >= 0.70 (up to P_max).
    With the opt-in "5smooth" set (a3star_p_set / knob a3star_p) it may lower P to a 5-smooth value in [P2/2 + 1, P2]
    (P2 = the power-of-2 choice) when that gives a larger contraction.
    """
    step = _a3star_f_step_hz(T, L, N, metric, mu)
    p_lo = _snap_P(max(1, int(P_min)))
    best = None
    for P in (1, 2, 4, 8, 16, 32, 64):
        if P < p_lo:
            continue
        f_bin = 1.0 / (float(P) * float(T))
        ratio = step / f_bin
        if ratio < 1.0:
            continue
        q0 = int(math.floor(ratio + 1e-12))
        if q0 < 1:
            q0 = 1
        # Ensure strict contraction (q0 * f_bin <= step) even under rounding
        while q0 > 1 and q0 * f_bin > step * (1.0 + 1e-12):
            q0 -= 1
        if q0 * f_bin > step * (1.0 + 1e-12):
            continue
        kappa = min(1.0, (q0 * f_bin) / step)
        best = (P, q0, kappa)
        if kappa >= 0.70 or P >= P_max:
            break
    if best is None:
        # Extreme tiny mu: pick P=64 without contraction
        return 64, 0, 1.0
    if _A3STAR_P_SET == "5smooth":
        # 5-smooth P never above the power-of-2 choice: P in [P2/2 + 1, P2] (e.g. 4 -> 3, 8 -> 5 or 6); the certificate
        # takes sigma from the executed provider P (plan_law C-4), so the certifier prices the coarser bins
        b5 = _a3star_contraction_5smooth(step, T, max(2, best[0] // 2 + 1), best[0])
        if b5 is not None and b5[2] > best[2] + 1e-12:
            return b5
    return best


def _chol_upper_3x3(g00, g02, g11, g22):
    u00 = math.sqrt(max(1e-60, g00))
    u11 = math.sqrt(max(1e-60, g11))
    u02 = g02 / u00
    d2 = max(1e-60, g22 - u02 * u02)
    u22 = math.sqrt(d2)
    return (
        (u00, 0.0, u02),
        (0.0, u11, 0.0),
        (0.0, 0.0, u22),
    )


def _inv_upper_3x3(U):
    ui00 = 1.0 / U[0][0]
    ui11 = 1.0 / U[1][1]
    ui22 = 1.0 / U[2][2]
    ui01 = -(U[0][1] * ui11) / U[0][0]
    ui12 = -(U[1][2] * ui22) / U[1][1]
    ui02 = -(U[0][1] * ui12 + U[0][2] * ui22) / U[0][0]
    return (
        (ui00, ui01, ui02),
        (0.0, ui11, ui12),
        (0.0, 0.0, ui22),
    )


def _det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def _a3star_bank_count(box, T, L, N, metric, mu, contraction=1.0, f_stride_q0=0, f_bin_hz=0.0, tile_df_hz=None,
                       orient="100"):
    """Expected A3* (BCC) template count on `box`, matching src/bank/bank.c + src/bank/metric.c. orient "111"
    (body diagonal along f): the uncontracted f step is sqrt(3)/2 of the [100] step; the cell volume is the same."""
    g00, g02, g11, g22 = _stage_metric_3x3(T, L, N, metric)
    det_g = max(1e-300, g11 * max(1e-300, g00 * g22 - g02 * g02))
    v_cell = 32.0 * ((max(1e-9, float(mu)) / 5.0) ** 1.5) / math.sqrt(det_g)
    kappa = 1.0
    if f_stride_q0 and f_stride_q0 > 0 and f_bin_hz and f_bin_hz > 0:
        step = _a3star_f_step_hz(T, L, N, metric, mu) * _ORIENT_FSTEP.get(str(orient or "100"), 1.0)
        kappa = min(1.0, max(1e-6, (float(f_stride_q0) * float(f_bin_hz)) / max(1e-30, step)))
    elif contraction and 0.0 < float(contraction) <= 1.0:
        kappa = float(contraction)
    B = box_bandwidth(box)
    fd_s = box_fd_span(box)
    fdd_s = box_fdd_span(box)
    v_box = B * max(1e-30, fd_s) * max(1e-45, fdd_s)
    if box.get("rect_at_fmax", True) == "per_tile":
        # exact staircase of the per-tile box (sum over f tiles)
        w, a, c = box_tile_spans_np(box, tile_df_hz)
        v_box = float((w * _np_max(a, 1e-30) * _np_max(c, 1e-45)).sum())
    elif not box.get("rect_at_fmax", True):
        # per-f age box: exact f-integral of the age rules (was a crude 0.5)
        v_box *= box_area_factor(box)
    return max(1.0, v_box / max(1e-300, v_cell * kappa))


def _minkowski_children_a3star(p_T, p_L, p_N, p_metric, p_mu, c_T, c_L, c_N, c_metric, c_mu, c_kappa=1.0):
    """Expected Minkowski-ellipsoid A3* child count per parent, matching src/bank/children.c:enclosure_c."""
    gp = _stage_metric_3x3(p_T, p_L, p_N, p_metric)
    gc = _stage_metric_3x3(c_T, c_L, c_N, c_metric)
    Up = _chol_upper_3x3(*gp)
    Uc = _chol_upper_3x3(*gc)
    Uip = _inv_upper_3x3(Up)
    # QA = mu_p * Uip @ Uip^T
    mu_p = max(1e-9, float(p_mu))
    QA = [
        [mu_p * sum(Uip[i][k] * Uip[j][k] for k in range(3)) for j in range(3)]
        for i in range(3)
    ]
    # Child gen = Uic * (0.5 * a_c) with column 0 scaled by c_kappa -> gi_c = diag(1/c_kappa, 1, 1) * Uc / (0.5 * a_c)
    sc_c = 2.0 * math.sqrt(max(1e-9, float(c_mu)) / 5.0)
    kap = min(1.0, max(1e-6, float(c_kappa)))
    gi = [
        [Uc[i][j] / (sc_c * (kap if i == 0 else 1.0)) for j in range(3)]
        for i in range(3)
    ]
    # Ac = gi @ QA @ gi^T
    Tmp = [[sum(gi[i][k] * QA[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    Ac = [[sum(Tmp[i][k] * gi[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
    best_det = float("inf")
    # Coarse log-grid over t in [1e-5, 1e5] (61 pts) + local refinement
    best_u = 0.0
    for k in range(61):
        u = -5.0 + 10.0 * k / 60.0
        t = 10.0 ** u
        a1 = 1.0 + 1.0 / t
        b1 = (1.0 + t) * 1.25
        M = [
            [a1 * Ac[i][j] + (b1 if i == j else 0.0) for j in range(3)]
            for i in range(3)
        ]
        d = _det3(M)
        if d > 0 and d < best_det:
            best_det = d
            best_u = u
    for k in range(-8, 9):
        u = best_u + (10.0 / 60.0) * k / 8.0
        t = 10.0 ** u
        a1 = 1.0 + 1.0 / t
        b1 = (1.0 + t) * 1.25
        M = [
            [a1 * Ac[i][j] + (b1 if i == j else 0.0) for j in range(3)]
            for i in range(3)
        ]
        d = _det3(M)
        if d > 0 and d < best_det:
            best_det = d
    if not math.isfinite(best_det) or best_det <= 0:
        return 64.0
    # Volume of 3D ellipsoid {x^T Ec^-1 x <= 1} is (4/3) pi sqrt(det(Ec)), divided by A3* cell volume 4
    return max(1.0, (math.pi / 3.0) * math.sqrt(best_det))


def _normalize_data(data_layout, T_read):
    d = copy.deepcopy(data_layout)
    w0, w1 = float(d["window_gps"][0]), float(d["window_gps"][1])
    span = max(1.0, w1 - w0)
    t_sft = float(d.get("T_sft", 1800.0))
    # Enforce T_read >= T_sft (when window allows) so prep reads at least one full SFT (BRIEF PLAN item 1)
    min_tr = min(span, t_sft)
    tr = min(span, max(float(T_read), min_tr))
    d["T_read"] = float(tr)
    d.setdefault("T_sft", t_sft)
    d.setdefault("layout_sha256", None)
    d.setdefault("noise", "known")
    d.setdefault("line_mask_sha256", None)
    return d


def _default_prep(box, T_read, *, has_zoom=False, win_span=None):
    B = box_bandwidth(box)
    if has_zoom:
        # Narrow tiles keep lazy zoom demodulation cheap (fs ~ 12.5 Hz instead of 1850 Hz) while bounding
        # fd-drift tiling overhead (2.27 Hz over 1 yr -> 10 Hz tiles have only ~1.23x pass overhead).
        df = min(B, 10.0 if T_read <= 30 * DAY else 2.0)
    else:
        # Tile frequency width: keep tiles <= 2 Hz for long spans and <= 20 Hz for short spans
        # so pass/wls and segment FFTs stay L2/L3 cache-resident (~2.5x faster than 1480-Hz single tile).
        df = min(B, 2.0 if T_read > 30 * DAY else (10.0 if T_read > DAY else 20.0))
    dechirp = "tile_centre" if (df < B * 0.999 or T_read > 7 * DAY) else "none"
    return {
        "resampler": {"kind": "wls", "taps": 12},
        "fs_over_band": 1.25,
        "dechirp": dechirp,
        "merge_detectors": True,
        "tile": {"df_hz": float(df), "halo_hz": "auto"},
    }


def _clean_ladder(raw_ladder, T_max):
    """Sanitize a list of (T_k, L_k) pairs so that N_k = round(L_k/T_k) >= 1, L_k = N_k * T_k,
    and both T_k and L_k are monotonically non-decreasing."""
    cleaned = []
    for T, L in raw_ladder:
        T = max(1.0, float(T))
        L = max(T, float(L))
        if T_max is not None and L > T_max * 1.0001:
            scale = T_max / L
            L = T_max
            T = min(T, L)
            if scale < 0.999 and T > L:
                T = L
        N = max(1, int(round(L / T)))
        T = L / float(N)
        if cleaned:
            pT, pL, _ = cleaned[-1]
            if T < pT * (1.0 - 1e-9):
                T = pT
            if L < pL * (1.0 - 1e-9):
                L = pL
            N = max(1, int(round(L / T)))
            T = L / float(N)
            if T < pT * (1.0 - 1e-9):
                # Keep N small enough that T >= pT
                N = max(1, int(math.floor(L / pT)))
                T = L / float(N)
        cleaned.append((T, L, N))
    return cleaned


def schema_objective(objective):
    """Map planner objective names ('core_s', 'wall_8t', 'wall_s', 'wall_1t', 'b_incl', 'b_excl')
    to the frozen vernier-plan/1 schema enum ('wall_s', 'b_incl', 'b_excl')."""
    if objective in ("core_s", "wall_8t", "wall_s", "wall_1t"):
        return "wall_s"
    return str(objective)


def _coherent_fftgrid_step(T, P, bx, L=None, N=1):
    """Exact metric-matched fftgrid steps (semicoherent when N > 1, coherent matching src/exec/plan.c:1054-1063
    when N == 1), zeroing unresolved dimensions whose step >= box span so uniform_cell random shift never pushes
    lam outside the box."""
    pi2 = math.pi * math.pi
    m = pi2 / (12.0 * float(P) * float(P))
    sf = 1.0 / (float(P) * float(T))
    n_seg = max(1, int(N))
    span_L = float(L) if (L is not None and float(L) > 0.0) else float(T) * n_seg
    _, _, g11, g22 = _stage_metric_3x3(float(T), span_L, n_seg, "semi" if n_seg > 1 else "coh")
    sfd = 2.0 * math.sqrt(m / max(1e-300, g11))
    sfdd = 2.0 * math.sqrt(m / max(1e-300, g22))
    fd_s = box_fd_span(bx)
    fdd_s = box_fdd_span(bx)
    use_fd = (fd_s > 0.0 and sfd < fd_s)
    use_fdd = (use_fd and fdd_s > 0.0 and sfdd < fdd_s)
    return [sf, sfd if use_fd else 0.0, sfdd if use_fdd else 0.0], use_fd, use_fdd


def _stage_steps_vec(st, spec_ids, bx):
    """Return effective (step_f, step_fd, step_fdd) for a previously built stage dict (0.0 = unresolved)."""
    sp = spec_ids.get(st["spectra"], {})
    P = float(sp.get("P", 2))
    T = float(st["T"])
    L = float(st["L"])
    N = max(1, int(st["N"]))
    bk = st["bank"]
    lat = bk.get("lattice", bk["kind"])
    sf_def = 1.0 / max(1e-30, P * T)
    if "step" in bk:
        stp = list(bk["step"]) + [0.0, 0.0, 0.0]
        return [stp[0] if stp[0] > 0.0 else sf_def, stp[1], stp[2]]
    if lat in ("a3star", "a2star"):
        mu = float(bk.get("mu", 0.3))
        _, _, g11, g22 = _stage_metric_3x3(T, L, N, bk.get("metric") or ("coh" if N == 1 else "semi"))
        sfd = 2.0 * math.sqrt(mu / max(1e-300, g11))
        sfdd = 2.0 * math.sqrt(mu / max(1e-300, g22)) if lat == "a3star" else 0.0
        return [sf_def, sfd, sfdd]
    if st["combine"]["kind"] in ("COH_SEGCOMB", "COH_DIRECT"):
        stp, _, _ = _coherent_fftgrid_step(T, P, bx, L=L, N=N)
        return stp
    if st["combine"]["kind"] == "INCOH_TREE" or (st["combine"]["kind"] == "INCOH_DIRECT" and N > 1):
        fd_s = box_fd_span(bx)
        sfd = 1.0 / max(1e-30, P * T * L)
        return [sf_def, sfd if (fd_s > 0.0 and sfd < fd_s) else 0.0, 0.0]
    cols = sp.get("cols", {})
    n_fd = int(cols.get("fd", 1))
    n_fdd = int(cols.get("fdd", 1))
    sfd = (box_fd_span(bx) / n_fd) if n_fd > 1 else 0.0
    sfdd = (box_fdd_span(bx) / n_fdd) if n_fdd > 1 else 0.0
    return [sf_def, sfd, sfdd]


def _tile_band_components(plan_doc):
    """Exact tile width, Doppler-drift halo bandwidth, and tile counts matching src/exec/tiles.c."""
    box = plan_doc["box"]
    prep = plan_doc["prep"]
    data = plan_doc["data"]
    B = box_bandwidth(box)
    fd_s = box_fd_span(box)
    fdd_s = box_fdd_span(box)
    tile = prep["tile"]
    df_req = float(tile["df_hz"])
    n_f = max(1, int(math.ceil(B / df_req * (1.0 - 1e-12)))) if (df_req > 0.0 and B > 0.0) else 1
    tile_df = B / float(n_f) if B > 0.0 else df_req
    dfd_req = float(tile.get("dfd") or 0.0)
    n_fd = max(1, int(math.ceil(fd_s / dfd_req * (1.0 - 1e-12)))) if (dfd_req > 0.0 and fd_s > 0.0) else 1
    tile_dfd = fd_s / float(n_fd) if fd_s > 0.0 else 0.0
    dfdd_req = float(tile.get("dfdd") or 0.0)
    n_fdd = max(1, int(math.ceil(fdd_s / dfdd_req * (1.0 - 1e-12)))) if (dfdd_req > 0.0 and fdd_s > 0.0) else 1
    tile_dfdd = fdd_s / float(n_fdd) if fdd_s > 0.0 else 0.0

    w = data["window_gps"]
    tref = float(box["ref_time_gps"])
    tm = max(abs(float(w[0]) - tref), abs(float(w[1]) - tref))
    if prep.get("dechirp", "tile_centre") == "tile_centre":
        halo_bw = tile_dfd * tm + 0.5 * tile_dfdd * tm * tm
    else:
        halo_bw = 2.0 * tile_dfd * tm + tile_dfdd * tm * tm
    n_tiles = n_f * n_fd * n_fdd
    if box.get("rect_at_fmax") == "per_tile":
        # per-tile boxes: variable fd cells per f tile (tiles.c); n_fd becomes the mean count, the halo the top tile's
        from . import twins_bank as _tb
        off = _tb.per_tile_offsets(plan_doc)
        if off is not None:
            n_tiles = off[-1]
            n_fd = n_tiles / float(n_f * n_fdd)
        if box["fdd"].get("rule") == "braking":
            # braking wedges: the executor's halo is the cell's own (tiles.c band_hz from the cell's fd / fdd ranges); the
            # global braking span (n_hi fd_max^2 / f_lo) was 10-100x every cell's and drove RAM, columns and prices
            ext = braking_cell_extents(plan_doc)
            if ext is not None:
                tile_dfd, tile_dfdd = ext
                if prep.get("dechirp", "tile_centre") == "tile_centre":
                    halo_bw = tile_dfd * tm + 0.5 * tile_dfdd * tm * tm
                else:
                    halo_bw = 2.0 * tile_dfd * tm + tile_dfdd * tm * tm
    return {
        "B": B, "fd_s": fd_s, "fdd_s": fdd_s, "tm": tm,
        "tile_df": tile_df, "tile_dfd": tile_dfd, "tile_dfdd": tile_dfdd,
        "halo_bw": halo_bw, "read_bw": tile_df + halo_bw,
        "n_f": n_f, "n_fd": n_fd, "n_fdd": n_fdd, "n_tiles": n_tiles,
    }


_BRAKE_EXT_CACHE = {}


def braking_cell_extents(plan_doc):
    """(max fd width, max fdd width) over the cells of a per-tile braking box (tiles.c per_tile_ranges: per f
    tile, fd cells of [-f_eff / tau, 0] (or the fd range), each with fdd in [min, max] of n q / f over n in {n_lo, n_hi},
    q in {q_min, q_max} of the cell, f in {f_lo - delta, f_eff}, capped, cut into g_fdd equal cells). The widest fdd cell
    of an f tile is one of its two end fd cells (|fd| largest); widths are maxima over all f tiles, with a 1e-9 relative
    outward margin. None when the box is not a per-tile braking box. Memoised."""
    import json as _json
    import numpy as _np
    from . import twins_bank as _tb
    box = plan_doc["box"]
    if not is_braking_per_tile(box):
        return None
    key = _json.dumps([box, plan_doc["prep"].get("tile"), plan_doc.get("data", {}).get("window_gps"),
                       [{k: v for k, v in st.items() if k != "select"} for st in plan_doc["stages"]],
                       plan_doc.get("spectra")], sort_keys=True, default=str)
    hit = _BRAKE_EXT_CACHE.get(key)
    if hit is not None:
        return hit
    lo, hi = _tb.box_bounds(box)
    g, delta, off = _per_tile_cell_grid(plan_doc)
    nf = g[0]
    i0 = _np.arange(nf, dtype=float)
    wf = (hi[0] - lo[0]) / nf
    fl = lo[0] + wf * i0
    fh = _np.where(i0 == nf - 1, hi[0], lo[0] + wf * (i0 + 1))
    fe = _np.minimum(fh + delta, float(box["f"][1]))
    fle = _np.maximum(fl - delta, float(box["f"][0]))
    if box["fd"]["rule"] == "age":
        dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(nf)
    else:
        dlo, dhi = _np.full(nf, lo[1]), _np.full(nf, hi[1])
    nfd = ((_np.diff(_np.array(off, dtype=_np.int64)) // g[2]).astype(float) if off is not None
           else _np.full(nf, float(g[1])))
    w = (dhi - dlo) / nfd
    cap = _tb.braking_cap(box, 1.0) * fe
    best = 0.0
    for a, b in ((dlo, _np.where(nfd > 1, dlo + w, dhi)), (_np.where(nfd > 1, dhi - w, dlo), dhi)):
        a2, b2 = a * a, b * b
        q_min = _np.where((a <= 0) & (b >= 0), 0.0, _np.minimum(a2, b2))
        q_max = _np.maximum(a2, b2)
        vals = [float(n) * q / ff for n in (box["fdd"]["n_lo"], box["fdd"]["n_hi"]) for q in (q_min, q_max)
                for ff in (fle, fe)]
        vlo = _np.minimum(_np.min(vals, axis=0), cap)
        vhi = _np.minimum(_np.max(vals, axis=0), cap)
        best = max(best, float(_np.max(vhi - vlo)) / g[2])
    out = (float(_np.max(w)) * (1.0 + 1e-9), best * (1.0 + 1e-9))
    if len(_BRAKE_EXT_CACHE) > 4096:
        _BRAKE_EXT_CACHE.clear()
    _BRAKE_EXT_CACHE[key] = out
    return out


def choose_segcomb_variant(
    shape, G_val, N_val, is_final=False, m_max=1, xf_flag=None, lattice="fftgrid",
    objective="b_incl", rows_doc=None,
):
    """Choose COH_SEGCOMB variant ('rec' vs 'xfft') for a coherent segment-combination stage (FIX-PLAN B3).

    Replaces the unconditional 2,3,5-smooth G override that ignored design flags (st[i]['xf']) and wall-clock
    prices (measured 2.84-2.92x slower at 1e17).
      - Non-eligible shape, G < 8, or non-2,3,5-smooth G: 'rec'.
      - Explicit xf_flag is False: 'rec' (never force xfft over an explicit False flag).
      - Explicit xf_flag is True under op-model objectives ('b_incl'/'b_excl') with no rows_doc: 'xfft'.
      - Wall-clock objectives, explicit rows_doc, or unspecified xf_flag (None): pick cheaper variant under
        wall-clock price_rows ('xfft' only when strictly cheaper than 'rec').
    """
    if shape not in ("fdmt_subcoh_zoom", "mtf", "h") or int(G_val) < 8:
        return "rec"
    try:
        _prices.fft_class_index(int(G_val))
    except ValueError:
        return "rec"
    if xf_flag is False:
        return "rec"
    is_wall = str(objective) in ("core_s", "wall_s", "wall_1t", "wall_8t")
    if xf_flag is True and (not is_wall) and rows_doc is None:
        return "xfft"
    from . import price_rows as _pr
    doc = rows_doc if rows_doc is not None else _pr.default_rows()
    if doc is None:
        return "xfft" if xf_flag is True else "rec"
    ns_rec = _pr.segcomb_variant_ns(doc, "rec", lattice, N_val, G_val, m_max=m_max, is_final=is_final)
    ns_xfft = _pr.segcomb_variant_ns(doc, "xfft", lattice, N_val, G_val, m_max=m_max, is_final=is_final)
    if ns_rec is not None and ns_xfft is not None:
        return "xfft" if ns_xfft < ns_rec else "rec"
    return "rec"


def build_plan_from_ladder(
    shape,
    ladder,
    T_read,
    box=None,
    data_layout=None,
    *,
    alpha=0.01,
    price_set="paper-M2",
    objective="b_incl",
    budget=None,
    max_ram_bytes=None,
    seed=4711,
    delta=0,
    jump_J=0,
    p_stages=None,
    mu_stages=None,
    xf_stages=None,
    price_rows_doc=None,
    P_spec=2,
    P_fine_spec=None,
    coarse_cols_fd=None,
    sc_R=2,
    G_inc=1,
    L_tree=None,
    tree_Ms=0,
    T_fine_target=None,
    k0_ss=None,
    meta=None,
    validate=True,
    rank_only=False,
    final_zoom_cell=None,
):
    """Construct a schema-valid and semantically-valid vernier-plan/1 dict for any of the 8 SHAPES.
    final_zoom_cell: optional {"d_f": Hz, "step_fd": Hz/s, "step_fdd": Hz/s^2} for a final COH_DIRECT zoom stage
    (certifier zoom cell, see n2_zoom_cell): zoom provider P = smallest power of 2 with 1 / (P T) <= d_f, children bank explicit step
    [1 / (P T), step_fd, step_fdd] (I7a); the rect_window covers the parent's whole cell (no window caps)."""
    shape = canonical_shape(shape)
    bx = _normalize_box(box or REF_BOX)
    dl_in = data_layout or REF_DATA_LAYOUT
    win_span = data_window_span(dl_in)
    T_read_logical = min(max(1.0, float(T_read)), win_span)

    if not ladder:
        ladder = [(T_read_logical, T_read_logical)]

    # Allow zoom stages beyond T_read only up to win_span
    max_L = max(L for _, L in ladder)
    if max_L > win_span:
        scale = win_span / max_L
        ladder = [(min(T, L * scale), L * scale) for T, L in ladder]
        T_read_logical = min(T_read_logical, win_span)

    clean = _clean_ladder(ladder, win_span)

    # Family C (coherent_prefix) atlas rows store [T_seg_fine, L_1] as entry 0 followed by [L_1, L_1], ...
    # Stage 0 of coherent_prefix is coherent (T_0 = L_1, N = 1) via COH_SEGCOMB over fine segments T_seg_fine.
    cp_fine_hint = T_fine_target
    if (
        shape == "coherent_prefix"
        and len(clean) >= 2
        and clean[0][2] > 1
        and clean[1][2] == 1
        and abs(clean[1][0] - clean[0][1]) / max(1.0, clean[0][1]) < 0.05
    ):
        if cp_fine_hint is None:
            cp_fine_hint = clean[0][0]
        clean = clean[1:]
        if p_stages and len(p_stages) > len(clean):
            p_stages = list(p_stages)[1:]
        if mu_stages and len(mu_stages) > len(clean):
            mu_stages = list(mu_stages)[1:]
        if xf_stages and len(xf_stages) > len(clean):
            xf_stages = list(xf_stages)[1:]

    # Deduplicate consecutive identical coherent stages (e.g. truncated family labels repeating [365d, 365d])
    if shape == "coherent_prefix" and len(clean) >= 2:
        dedup = [clean[0]]
        for tup in clean[1:]:
            if abs(tup[0] - dedup[-1][0]) / max(1.0, dedup[-1][0]) < 1e-4 and abs(tup[1] - dedup[-1][1]) / max(1.0, dedup[-1][1]) < 1e-4:
                continue
            dedup.append(tup)
        clean = dedup

    # Stage 0 always fits inside T_read_logical; absorb 4-decimal rounding drift (<= 0.1%) so stage 0 or
    # non-zoom families (ss_chain, h, mtf, sc_bcc, coherent_prefix) never accidentally flip to lazy zoom.
    non_zoom_shape = shape in ("ss_chain", "h", "mtf", "sc_bcc", "coherent_prefix")
    T_read_logical = min(win_span, max(T_read_logical, clean[0][1]))
    for T, L, _ in clean:
        if non_zoom_shape or L <= T_read_logical * (1.0 + 1e-3):
            T_read_logical = min(win_span, max(T_read_logical, L))

    # Physical data read >= T_sft (when window allows) so vn_prep_bandseries always reads >= 1 SFT
    dl = _normalize_data(dl_in, T_read_logical)
    T_read_eff = float(dl["T_read"])

    K = len(clean)
    dof_per_seg = 4  # 2F per segment (4 dof for F-stat / 2-detector power)
    p_stages = list(p_stages or [])
    mu_stages = list(mu_stages or [])
    xf_stages = list(xf_stages or [])

    spectra = []
    spec_ids = {}

    def add_spec(spec):
        sid = spec["id"]
        if sid not in spec_ids:
            spec_ids[sid] = spec
            spectra.append(spec)
        return sid

    stages = []
    T0, L0, N0 = clean[0]

    # Decide if coherent_prefix runs all stages via COH_SEGCOMB over a single fine complex provider
    cp_segcomb_all = (shape == "coherent_prefix" and K >= 2 and N0 == 1)

    # Check if we need a fine complex spectra provider for coherent follow-up stages
    need_segcomb = cp_segcomb_all or any(
        i > 0
        and L <= T_read_eff * (1.0 + 1e-9)
        and (shape != "azf_zoom")
        and T > T0 * (1.0 + 1e-6)
        and N < clean[i - 1][2]
        for i, (T, L, N) in enumerate(clean)
    )

    # Choose fine segment T_fine = T0 / 2^m (EXACT power-of-2 divisor of T0) so coarse and fine providers
    # sharing one band series ALWAYS have D_coarse / D_fine = 2^j and are guaranteed I10 size-class compatible!
    fine_sid = None
    T_fine = None
    if need_segcomb and shape in ("mtf", "sc_bcc", "h", "fdmt_subcoh_zoom", "coherent_prefix"):
        if cp_segcomb_all:
            # Single fine complex provider only (no coarse provider): pick T_fine from hint or ~7d dividing T0
            tgt = float(cp_fine_hint) if (cp_fine_hint and cp_fine_hint > 0) else min(T0, 7.0 * DAY)
            g0 = max(1, int(round(T0 / max(1.0, tgt))))
            T_fine = T0 / float(g0)
        else:
            t_candidates = [
                T for i, (T, L, _) in enumerate(clean)
                if i > 0 and L <= T_read_eff * (1.0 + 1e-9) and T > T0 * (1.0 + 1e-6)
            ]
            if (
                T_fine_target is None
                and t_candidates
                and all(abs(T / T0 - round(T / T0)) < 1e-3 and round(T / T0) >= 1 for T in t_candidates)
            ):
                T_fine = T0
            else:
                tgt = float(T_fine_target) if (T_fine_target and T_fine_target > 0) else min(T0, 7200.0)
                ratio = max(1.0, T0 / max(1.0, tgt))
                m_pow = max(0, min(14, int(round(math.log2(ratio)))))
                # If T_fine_target is larger than T0 (e.g. N4 Ts slightly > h_ss), keep m_pow=0 (T_fine = T0)
                T_fine = T0 / float(1 << m_pow)
        # Never overwrite T_fine with T_read_eff / n_fine (that would break I10 ratio T0 / T_fine = 2^m)
        n_fine = max(1, int(math.floor(T_read_eff / T_fine + 1e-12)))
        while n_fine > 1 and n_fine * T_fine > T_read_eff * (1.0 + 1e-10):
            n_fine -= 1
        p_f_val = _snap_P(P_fine_spec if P_fine_spec is not None else (max(2, P_spec) if shape == "fdmt_subcoh_zoom" else max(4, P_spec)))
        fine_sid = add_spec({
            "id": "fine",
            "kind": "fstat_seg",
            "emit": "complex",
            "T_seg": float(T_fine),
            "segments": {"select": "central" if int(n_fine) < int(math.floor(max(T_read_eff, win_span) / float(T_fine) + 1e-9)) else "all", "count": int(n_fine)},
            "P": p_f_val,
            # Column spacing _fine_col_spacing(shape) / T_fine^2 over the box; the RAM fit scales the count to
            # the fd tile and keeps the spacing. It was 2.7 / T^2 clamped to 64 columns per box: N4 fine segments of
            # 1.6-2.3 d need 1005-1911 (g1e18 n4-cert-012: 2 columns per fd tile, ~10 cycles of intra-segment drift,
            # the first COH_SEGCOMB stage kept ~0.2 of lambda). The 1 << 20 bound only guards int32 in the C decoder.
            "cols": {"fd": max(1, min(1 << 20, int(math.ceil(box_fd_span(bx) * T_fine * T_fine / _fine_col_spacing(shape))))), "fdd": 1},
            "pad_bins": 4,
            "subbin_shift": "none",
            "storage": "f32",
        })

    for i, (T, L, N) in enumerate(clean):
        is_first = (i == 0)
        is_final = (i == K - 1)
        # Stage 0 never triggers zoom; azf_zoom follow-up stages and L > T_read_eff trigger lazy zoom
        is_azf_followup = (not is_first) and (shape == "azf_zoom") and (T > T0 * (1.0 + 1e-6))
        exceeds_read = (not is_first) and (L > T_read_eff * (1.0 + 1e-9))

        mu_k = float(mu_stages[i]) if i < len(mu_stages) and mu_stages[i] else (0.3 if is_first else (0.2 if is_final else 0.4))
        use_lattice = shape in ("sc_bcc", "coherent_prefix") or (shape == "mtf" and not is_first and not exceeds_read)

        # Pick spectra provider & combiner
        if exceeds_read or is_azf_followup:
            rf = max(1.01, L / T_read_eff) if L > T_read_eff * (1.0 + 1e-9) else 1.0
            sid = add_spec({
                "id": f"zoom_{i}",
                "kind": "zoom",
                "emit": "complex",
                "T_seg": float(T),
                "segments": {"select": "central", "count": int(N)},
                "P": _zoom_cell_P(final_zoom_cell, T) if (is_final and final_zoom_cell) else _snap_P(max(2, P_spec)),
                "lazy": True,
                "read_factor": float(rf),
                "storage": "f32",
            })
            combine = {"kind": "COH_DIRECT", "variant": "zoom"}
            use_lattice = False
        elif is_first:
            if cp_segcomb_all and fine_sid is not None and T_fine is not None:
                G_val = max(1, int(round(T / T_fine)))
                T = G_val * T_fine
                N = 1
                L = T
                sid = fine_sid
                combine = {"kind": "COH_SEGCOMB", "variant": "rec", "G": int(G_val)}
            elif shape == "delta_tracked" or delta > 0 or jump_J > 0:
                p_mp = _snap_P(P_spec)
                d_mp = max(1, int(delta))
                w_fd = 2.0 * float(d_mp) / (float(p_mp) * float(T) * float(T))
                fd_s_mp = box_fd_span(bx)
                fdd_s_mp = box_fdd_span(bx)
                n_fd_mp = max(1, min(1 << 20, int(math.ceil(fd_s_mp / w_fd)))) if fd_s_mp > 0.0 else 1
                n_fdd_mp = max(1, min(1 << 16, int(math.ceil(fdd_s_mp * float(L) / w_fd)))) if fdd_s_mp > 0.0 else 1
                sid = add_spec({
                    "id": "coarse",
                    "kind": "fstat_seg",
                    "emit": "power",
                    "T_seg": float(T),
                    "segments": {"select": "central" if int(N) < int(math.floor(max(T_read_eff, win_span) / float(T) + 1e-9)) else "all", "count": int(N)},
                    "P": p_mp,
                    "cols": {"fd": n_fd_mp, "fdd": n_fdd_mp},
                    "subbin_shift": "none",
                    "storage": "f32",
                })
                combine = {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}
            elif shape == "azf_zoom" and N == 1:
                sid = add_spec({
                    "id": "coarse",
                    "kind": "dib",
                    "emit": "power",
                    "T_seg": float(T),
                    "segments": {"select": "central", "count": 1},
                    "P": _snap_P(P_spec),
                    "subbin_shift": "none",
                    "storage": "f32",
                })
                combine = {"kind": "INCOH_DIRECT", "variant": "row"}
            elif shape in ("fdmt_subcoh_zoom", "mtf") and N >= 2:
                g_inc = int(G_inc) if G_inc in (1, 2, 3) else 1
                # src/combine/incoh_tree.c:1104-1119 requires 0 <= L <= 15, (1<<L)*G_inc >= N, and (Ms == 0 or L >= 2)
                n_leaves = max(1, (int(N) + g_inc - 1) // g_inc)
                min_lt = max(1, (n_leaves - 1).bit_length()) if n_leaves > 1 else 0
                lt = min(15, max(int(L_tree) if L_tree is not None else min_lt, min_lt))
                ms_val = int(max(0, min(3, tree_Ms))) if (shape == "mtf" and lt >= 2) else 0
                n2_sc_a = (shape == "fdmt_subcoh_zoom" and coarse_cols_fd is not None and int(coarse_cols_fd) > 1)
                sp_kind = "sc_a" if (shape == "mtf" or n2_sc_a) else "fft_seg"
                sp = {
                    "id": "coarse",
                    "kind": sp_kind,
                    "emit": "power",
                    "T_seg": float(T),
                    "segments": {"select": "central" if int(N) < int(math.floor(max(T_read_eff, win_span) / float(T) + 1e-9)) else "all", "count": int(N)},
                    "P": _snap_P(P_spec),
                    "subbin_shift": "per_segment",
                    "storage": "f32",
                }
                if sp_kind == "sc_a":
                    sp["sc_R"] = 0 if n2_sc_a else int(max(1, sc_R))
                if coarse_cols_fd is not None and int(coarse_cols_fd) > 1:
                    sp["cols"] = {"fd": int(min(4096, max(1, int(coarse_cols_fd)))), "fdd": 1}
                sid = add_spec(sp)
                combine = {
                    "kind": "INCOH_TREE",
                    "variant": "cs_fdmt" if (shape == "mtf" or n2_sc_a) else "fdmt",
                    "tree": {"L": int(lt), "G_inc": g_inc, "Ms": ms_val, "TF": 4096},
                }
            elif shape == "sc_bcc":
                # Choose P_coarse and Lemma F3 integer f-stride contraction so INCOH_DIRECT hits the fast path!
                metric0 = "coh" if N == 1 else "semi"
                p_coarse, q0_stride, kappa0 = _a3star_contraction(T, L, N, metric0, mu_k, P_min=max(2, P_spec), P_max=8)
                # No 4096 clamp per box (high-budget designs need > 4096 columns when spacing is 1/T^2 or 5/T^2
                # per fd tile after the RAM fit); the RAM fit scales the count to the fd tile
                n_fd_cols = max(1, min(1 << 20, int(math.ceil(box_fd_span(bx) * T * T / 2.0))))
                sid = add_spec({
                    "id": "coarse",
                    "kind": "fstat_seg",
                    "emit": "power",
                    "T_seg": float(T),
                    "segments": {"select": "central" if int(N) < int(math.floor(max(T_read_eff, win_span) / float(T) + 1e-9)) else "all", "count": int(N)},
                    "P": int(p_coarse),
                    "cols": {"fd": n_fd_cols, "fdd": 1},
                    "pad_bins": 2,
                    "subbin_shift": "none",
                    "storage": "f32",
                })
                combine = {"kind": "INCOH_DIRECT", "variant": "bcc"}
            elif shape == "coherent_prefix" and N == 1:
                sid = add_spec({
                    "id": "coarse",
                    "kind": "coh_span",
                    "emit": "complex",
                    "T_seg": float(T),
                    "segments": {"select": "central", "count": 1},
                    "P": _snap_P(P_spec),
                    "subbin_shift": "none",
                    "storage": "f32",
                })
                combine = {"kind": "COH_DIRECT", "variant": "span_fft"}
            else:
                # ss_chain, h, or fallback N >= 1
                sp_kind = "sc_a" if shape == "ss_chain" else "fft_seg"
                p_coarse = _snap_P(P_spec)
                if use_lattice:
                    metric0 = "coh" if N == 1 else "semi"
                    p_coarse, _, _ = _a3star_contraction(T, L, N, metric0, mu_k, P_min=max(2, P_spec), P_max=8)
                sp = {
                    "id": "coarse",
                    "kind": sp_kind,
                    "emit": "power",
                    "T_seg": float(T),
                    "segments": {"select": "central" if int(N) < int(math.floor(max(T_read_eff, win_span) / float(T) + 1e-9)) else "all", "count": int(N)},
                    "P": int(p_coarse),
                    "subbin_shift": "per_segment",
                    "storage": "f32",
                }
                if sp_kind == "sc_a":
                    sp["sc_R"] = int(max(1, sc_R))
                if coarse_cols_fd is not None and int(coarse_cols_fd) > 1:
                    sp["cols"] = {"fd": int(min(4096, max(1, int(coarse_cols_fd)))), "fdd": 1}
                sid = add_spec(sp)
                combine = {"kind": "INCOH_DIRECT", "variant": "blk64" if N >= 8 else "row"}
        else:
            # Stage k >= 1 within T_read
            if abs(T - T0) / max(T0, 1.0) < 1e-6 and "coarse" in spec_ids and spec_ids["coarse"]["emit"] == "power":
                # Same T_seg as stage 0, larger span L (StackSlide chain / intermediate SS stage)
                if spec_ids["coarse"]["segments"].get("count", 0) < N:
                    spec_ids["coarse"]["segments"]["count"] = int(N)
                sid = "coarse"
                combine = {"kind": "INCOH_DIRECT", "variant": "child_batch"}
                use_lattice = (shape == "sc_bcc")
            elif fine_sid is not None and T_fine is not None:
                max_g = max(1, int(math.floor(T_read_eff / T_fine + 1e-12)))
                G_val = max(1, min(max_g, int(round(T / T_fine))))
                # Snap T and L exactly to G_val * T_fine so T == G * T_seg passes REL_TOL=1e-9!
                T_exact = G_val * T_fine
                N_exact = max(1, int(round(L / T_exact)))
                L_exact = N_exact * T_exact
                if L_exact > T_read_eff * (1.0 + 1e-9):
                    N_exact = max(1, int(math.floor(T_read_eff / T_exact + 1e-12)))
                    L_exact = N_exact * T_exact
                # Keep T monotonicity with previous stage (L need not be monotone)
                prev_T = stages[-1]["T"]
                if T_exact < prev_T * (1.0 - 1e-9):
                    G_val = max(1, min(max_g, int(math.ceil(prev_T / T_fine))))
                    T_exact = G_val * T_fine
                    N_exact = max(1, int(math.floor(min(T_read_eff, max(L_exact, T_exact)) / T_exact + 1e-12)))
                    L_exact = N_exact * T_exact
                if L_exact > T_read_eff * (1.0 + 1e-9):
                    rf = max(1.01, L_exact / T_read_eff)
                    sid = add_spec({
                        "id": f"zoom_{i}",
                        "kind": "zoom",
                        "emit": "complex",
                        "T_seg": float(T_exact),
                        "segments": {"select": "central", "count": int(N_exact)},
                        "P": _snap_P(max(2, P_spec)),
                        "lazy": True,
                        "read_factor": float(rf),
                        "storage": "f32",
                    })
                    combine = {"kind": "COH_DIRECT", "variant": "zoom"}
                    use_lattice = False
                else:
                    sid = fine_sid
                    # FIX-PLAN B3: COH_SEGCOMB variant ('rec' vs 'xfft') is chosen below once bank lattice & m_max
                    # are built, respecting design xf_stages and wall-clock price_rows instead of forcing xfft on G.
                    combine = {"kind": "COH_SEGCOMB", "variant": "rec", "G": int(G_val)}
                T, L, N = T_exact, L_exact, N_exact
            else:
                sid = add_spec({
                    "id": f"coh_{i}",
                    "kind": "coh_span",
                    "emit": "complex",
                    "T_seg": float(T),
                    "segments": {"select": "central", "count": int(N)},
                    "P": _snap_P(max(2, P_spec)),
                    "lazy": True,
                    "read_factor": 1.0,
                    "storage": "f32",
                })
                combine = {"kind": "COH_DIRECT", "variant": "dft" if N > 1 else "span_fft"}

        # Bank
        if is_first:
            if use_lattice:
                metric0 = "coh" if N == 1 else "semi"
                bank = {"kind": "a3star", "metric": metric0, "mu": mu_k, "shift": "uniform_cell", "rng_stream": 0}
                if combine["kind"] == "INCOH_DIRECT":
                    sp0 = spec_ids[sid]
                    step0 = _a3star_f_step_hz(T, L, N, metric0, mu_k)
                    fbin0 = 1.0 / (float(sp0["P"]) * float(sp0["T_seg"]))
                    q0 = int(math.floor(step0 / fbin0 + 1e-12))
                    if q0 >= 1 and q0 * fbin0 <= step0 * (1.0 + 1e-12):
                        bank["f_stride_q0"] = q0
                        bank["contraction"] = round(min(1.0, (q0 * fbin0) / step0), 9)
                        if _A3STAR_ORIENT == "auto":
                            q1, k1 = a3star_stride(step0 * _ORIENT_FSTEP["111"], fbin0)
                            if 1 <= q1 <= q0 and k1 > bank["contraction"] + 1e-9:
                                bank["orient"] = "111"
                                bank["f_stride_q0"] = q1
                                bank["contraction"] = round(k1, 9)
            else:
                bank = {"kind": "fftgrid", "shift": "per_segment" if shape in ("fdmt_subcoh_zoom", "mtf", "ss_chain") else "uniform_cell", "rng_stream": 0}
                if combine["kind"] in ("COH_SEGCOMB", "COH_DIRECT"):
                    stp, use_fd, use_fdd = _coherent_fftgrid_step(T, spec_ids[sid]["P"], bx, L=L, N=N)
                    if N > 1 or not use_fd or not use_fdd:
                        bank["step"] = stp
        else:
            prev_st = stages[-1]
            prev_is_mp = prev_st["combine"]["kind"] == "MAXPLUS_TRACK"
            prev_is_a3 = (prev_st["bank"].get("lattice", prev_st["bank"]["kind"]) == "a3star")
            if prev_is_mp:
                bank = {
                    "kind": "children", "lattice": "fftgrid", "enclosure": "path_tube",
                    "shift": "uniform_cell", "m_max": 4096, "rng_stream": i,
                }
            elif use_lattice and prev_is_a3:
                c_metric = "coh" if N == 1 else "semi"
                p_metric = prev_st["bank"].get("metric", "semi")
                p_mu = float(prev_st["bank"].get("mu", 0.3))
                m_est = _minkowski_children_a3star(
                    prev_st["T"], prev_st["L"], prev_st["N"], p_metric, p_mu,
                    T, L, N, c_metric, mu_k,
                )
                m_max_val = max(64, int(math.ceil(m_est * 1.5)) + 32)
                bank = {
                    "kind": "children", "lattice": "a3star", "metric": c_metric, "mu": mu_k,
                    "shift": "uniform_cell", "enclosure": "minkowski_ellipsoid", "m_max": m_max_val, "rng_stream": i,
                }
            else:
                # Rectangular child window: half-width matches the actual refinement ratio between stages
                t_rat = T / max(1.0, prev_st["T"])
                l_rat = L / max(1.0, prev_st["L"])
                win_f = max(1, min(8, int(math.ceil(0.5 * t_rat))))
                win_fd = max(1, min(4, int(math.ceil(0.5 * l_rat))))
                win_fdd = 0 if (box_fdd_span(bx) * T * L * L < 1.0 or l_rat <= 1.05) else 1
                step_override = None
                zc = final_zoom_cell if (is_final and final_zoom_cell and combine.get("variant") == "zoom") else None
                if zc is not None:
                    # the certifier's zoom cell; unresolved where the box has no extent or the step covers it
                    zs = [1.0 / (float(spec_ids[sid]["P"]) * float(T)), float(zc["step_fd"]), float(zc["step_fdd"])]
                    use_fd = zs[1] > 0.0 and box_fd_span(bx) > zs[1]
                    use_fdd = use_fd and zs[2] > 0.0 and box_fdd_span(bx) > zs[2]
                    stp = [zs[0], zs[1] if use_fd else 0.0, zs[2] if use_fdd else 0.0]
                    prev_stp = _stage_steps_vec(prev_st, spec_ids, bx)
                    step_override = stp
                    win_f = max(1, int(math.ceil(0.5 * prev_stp[0] / stp[0] + 1.0)))
                    win_fd = 0 if not use_fd else max(1, int(math.ceil(0.5 * (prev_stp[1] if prev_stp[1] > 0.0 else box_fd_span(bx)) / stp[1] + 1.0)))
                    win_fdd = 0 if not use_fdd else max(1, int(math.ceil(0.5 * (prev_stp[2] if prev_stp[2] > 0.0 else box_fdd_span(bx)) / stp[2] + 1.0)))
                elif combine["kind"] in ("COH_SEGCOMB", "COH_DIRECT"):
                    stp, use_fd, use_fdd = _coherent_fftgrid_step(T, spec_ids[sid]["P"], bx, L=L, N=N)
                    prev_stp = _stage_steps_vec(prev_st, spec_ids, bx)
                    if N > 1 or not use_fd or not use_fdd:
                        step_override = stp
                    if stp[0] > 0.0 and prev_stp[0] > 0.0:
                        win_f = max(1, min(16, int(math.ceil(0.5 * prev_stp[0] / stp[0] + 0.5))))
                    if not use_fd:
                        win_fd = 0
                    elif prev_stp[1] > 0.0:
                        win_fd = max(1, min(16, int(math.ceil(0.5 * prev_stp[1] / stp[1] + 0.5))))
                    else:
                        win_fd = max(win_fd, min(32, int(math.ceil(0.5 * box_fd_span(bx) / stp[1]))))
                    if not use_fdd:
                        win_fdd = 0
                    elif prev_stp[2] > 0.0:
                        win_fdd = max(1, min(8, int(math.ceil(0.5 * prev_stp[2] / stp[2] + 0.5))))
                    else:
                        win_fdd = max(1, min(16, int(math.ceil(0.5 * box_fdd_span(bx) / stp[2]))))
                m_max_val = max(32, (2 * win_f + 1) * (2 * win_fd + 1) * (2 * win_fdd + 1))
                bank = {
                    "kind": "children", "lattice": "fftgrid", "shift": "uniform_cell",
                    "enclosure": "rect_window", "win": [win_f, win_fd, win_fdd], "m_max": m_max_val, "rng_stream": i,
                }
                if step_override is not None:
                    bank["step"] = step_override

        # FIX-PLAN B3: choose COH_SEGCOMB variant ('rec' vs 'xfft') by design flag / wall-clock price rows
        if (not is_first) and combine["kind"] == "COH_SEGCOMB":
            xf_flag = xf_stages[i] if i < len(xf_stages) else None
            lat_k = bank.get("lattice", bank["kind"])
            m_max_k = int(bank.get("m_max", 1) or 1)
            combine["variant"] = choose_segcomb_variant(
                shape, int(combine.get("G", 1)), int(N),
                is_final=is_final, m_max=m_max_k, xf_flag=xf_flag,
                lattice=lat_k, objective=objective, rows_doc=price_rows_doc,
            )

        # Selector
        dof = max(4, dof_per_seg * int(N))
        if is_final:
            if combine["kind"] == "MAXPLUS_TRACK" and (delta > 0 or jump_J > 0):
                B_hz = box_bandwidth(bx)
                trials = max(1e4, B_hz * L * max(1.0, box_fd_span(bx) * L * L))
                log_q = (math.log((1.0 - CAP_SIZE_SHARE) * alpha) - math.log(trials)
                         - max(0, N - 1) * math.log(2 * max(1, delta) + 1))
                q_fin = math.exp(max(-690.0, log_q))
                x_val = _chi2_threshold(dof, q_fin)
            else:
                # Placeholder threshold; sized by bisection on final_size_bound in conform_plan below
                x_val = float(dof)
            select = {"kind": "union_final", "dof": int(dof), "alpha": float(alpha), "x": float(x_val)}
        else:
            q_k = float(p_stages[i]) if i < len(p_stages) and p_stages[i] else (1e-4 if is_first else 1e-6)
            q_k = min(0.5, max(1e-30, q_k))
            x_val = _chi2_threshold(dof, q_k)
            select = {
                "kind": "chi2_tail", "dof": int(dof), "q": q_k, "x": float(x_val),
                "cap": {"per_tile": 200000, "overflow": "declare"} if is_first else {"per_cluster": 512, "overflow": "declare"},
            }

        st = {
            "k": i,
            "T": float(T),
            "L": float(L),
            "N": int(N),
            "spectra": sid,
            "combine": combine,
            "bank": bank,
            "select": select,
        }
        if combine["kind"] == "MAXPLUS_TRACK":
            wnd = {"delta": [int(max(1, delta)), int(max(1, delta))], "J": int(jump_J)}
            if jump_J > 0:
                wnd["J_cells"] = max(4, int(round(1e-5 * T * _snap_P(P_spec))))
            st["wander"] = wnd
        stages.append(st)

    has_zoom = any(sp["kind"] == "zoom" for sp in spectra)
    # Per-detector power providers (fft_seg, dib, h4, sc_a) expect unmerged unit-variance channel-0 bandseries
    # (bs->n_chan == 1, chi2_{2 n_det}); fstat_seg/coh_span handle both n_chan==1 and n_chan==2, and zoom handles
    # n_chan==1 with emit="power". Setting merge_detectors=True with fft_seg/dib/sc_a zeroes stage-0 survivors!
    has_power_per_det = any(sp["kind"] in ("fft_seg", "dib", "h4", "sc_a") for sp in spectra)
    merge_det = not has_power_per_det
    if not merge_det:
        for sp in spectra:
            if sp["kind"] == "zoom":
                sp["emit"] = "power"
    prep_doc = _default_prep(bx, dl["T_read"], has_zoom=has_zoom, win_span=win_span)
    prep_doc["merge_detectors"] = merge_det

    cost_meta = {"price_set": str(price_set), "objective": schema_objective(objective)}
    if budget is not None and budget > 0:
        cost_meta["budget"] = float(budget)
    if max_ram_bytes is not None and max_ram_bytes >= 0:
        cost_meta["max_ram_bytes"] = int(max_ram_bytes)

    plan_meta = dict({"shape": shape}, **(meta or {}))
    if T_read_logical < T_read_eff * (1.0 - 1e-6):
        plan_meta["T_read_logical"] = float(T_read_logical)

    plan_doc = {
        "schema": "vernier-plan/1",
        "meta": plan_meta,
        "box": bx,
        "data": dl,
        "prep": prep_doc,
        "spectra": spectra,
        "stages": stages,
        "rng": {"seed": int(seed), "generator": "philox4x32-10"},
        "cost": cost_meta,
    }
    if plan_meta.get("antenna_ab"):
        # 2-dof antenna: dominant-response coarse stages (dof 2 N) before the final threshold and caps are sized
        from . import antenna_ab as _ab
        _ab.mark_plan(plan_doc)
    conform_plan(plan_doc, alpha=alpha, size_final=True, rank_only=rank_only)
    per_tile_fallback(plan_doc)          # anchored designs keep the rectangle
    if validate and not rank_only:
        _plan.validate(plan_doc)
    return plan_doc


# ---------------------------------------------------------------------------
# Plan conformance steps (child windows and bounds, MTF de-chirp cell) and the unresolved-bank guard
# ---------------------------------------------------------------------------
DECHIRP_TILE_SHAPES = ("mtf", "h")   # designs that de-chirp by splitting prep.tile.dfd <= Dc = 2 yc / h0^2
DECHIRP_SHAPES = ("mtf", "h", "fdmt_subcoh_zoom")   # all shapes guarded by conform_dechirp_guard
_NON_N2_FDMT_PREFIXES = ("R15:", "R9:", "N1:", "HYBRID-")


def _dechirp_eff_cols_fd(sp0):
    """Effective chirp-demodulating fd columns in stage-0 spectra provider sp0.
    Only sc_a with adaptive per-column tap width (sc_R == 0) and fstat_seg demodulate per fd column;
    fft_seg (and sc_a with fixed sc_R > 0 that truncates outer columns, or dib/h4) give eff_cols_fd = 1."""
    kind = sp0.get("kind")
    if kind == "fstat_seg" or (kind == "sc_a" and int(sp0.get("sc_R", 0)) == 0):
        return max(1, int((sp0.get("cols") or {}).get("fd", 1)))
    return 1


def design_yc_from_params(plan_doc, params):
    """Recover a design's stage-0 de-chirp residual yc (bins) from an atlas row's params dict (N3 yc or N2 Js)."""
    if not isinstance(params, dict):
        return None
    if params.get("yc") is not None and float(params["yc"]) > 0:
        return float(params["yc"])
    if params.get("Js") is not None and plan_doc.get("stages") and plan_doc.get("spectra"):
        js = max(1, int(params["Js"]))
        st0 = plan_doc["stages"][0]
        sp0 = {s["id"]: s for s in plan_doc["spectra"]}.get(st0.get("spectra"))
        if sp0 and float(sp0.get("T_seg", 0)) > 0:
            fd_span = box_fd_span(_normalize_box(plan_doc["box"]))
            h0 = float(sp0["T_seg"])
            return 0.5 * fd_span * h0 * h0 / float(js)
    return None


def conform_dechirp_cell(plan_doc, yc=None):
    """De-chirp cell (mtf / h; N2 records meta.dechirp_yc): the N3 MTF and H designs de-chirp
    each incoherent segment h0 (the stage-0 power provider's T_seg) within a drift cell Dc = 2 yc / h0^2,
    yc = Dc h0^2 / 2 = the residual intra-segment drift in bins (params 'yc' or label 'Dc*h0^2/2 <yc>'). Sets
    prep.tile.dfd <= Dc (de-chirped at the tile centre) for mtf / h. N2 (fdmt_subcoh_zoom) de-chirps via sc_a
    columns (Fix B, n2_to_plan) rather than tile splitting, so conform_dechirp_cell records meta.dechirp_yc without
    splitting fd tiles and leaves violating fft_seg N2 plans to fail closed in conform_dechirp_guard. Returns Dc or None."""
    meta = plan_doc.get("meta") or {}
    shape = meta.get("shape")
    if shape not in DECHIRP_SHAPES:
        return None
    if yc is None:
        yc = mtf_design_yc(plan_doc)
    if not yc or float(yc) <= 0:
        return None
    # The plan carries its design's yc, so later conform / guard passes
    # evaluate_atlas_row, the gate, atlas re-certification) do not depend on a label or params
    meta["dechirp_yc"] = float(yc)
    plan_doc["meta"] = meta
    if shape not in DECHIRP_TILE_SHAPES:
        return None
    st0 = plan_doc["stages"][0]
    sp0 = {s["id"]: s for s in plan_doc["spectra"]}[st0["spectra"]]
    h0 = float(sp0["T_seg"])
    dc = 2.0 * float(yc) / (h0 * h0)
    fd_span = box_fd_span(_normalize_box(plan_doc["box"]))
    cur = float(plan_doc["prep"]["tile"].get("dfd") or fd_span)
    eff_cols = _dechirp_eff_cols_fd(sp0)
    if fd_span <= dc or (cur / float(eff_cols)) <= dc * (1 + 1e-9):
        return None
    plan_doc["prep"]["tile"]["dfd"] = float(dc)
    plan_doc["prep"]["dechirp"] = "tile_centre"
    meta["dechirp_cell_fd"] = float(dc)
    plan_doc["meta"] = meta
    return dc


def mtf_design_yc(plan_doc):
    """Extract the design's stage-0 de-chirp residual yc (bins) from the plan's meta:
    dechirp_yc (written by n2_to_plan / n3_to_plan / conform_dechirp_cell), else meta.params.yc, else the label
    'Dc*h0^2/2 <yc>' / 'Dc h0^2/2 <yc>', else meta.dechirp_cell_fd, else for fdmt_subcoh_zoom: Js from
    meta.params.Js / meta.Js / label 'Js=<int>' (giving yc = 0.5 fd_span h0^2 / Js; non-N2 single-column families
    R15/R9/N1/HYBRID always have Js = 1). Returns None if unknown (conform_dechirp_guard fails closed)."""
    meta = plan_doc.get("meta") or {}
    for v in (meta.get("dechirp_yc"), (meta.get("params") or {}).get("yc")):
        if v is not None and float(v) > 0:
            return float(v)
    m = re.search(r"Dc\s*\*?\s*h0\^2/2\s+([0-9.]+)", str(meta.get("label", "")))   # mtf 'Dc*h0^2/2', h 'Dc h0^2/2'
    if m:
        return float(m.group(1))
    # Legacy plans record the design cell Dc = 2 yc / h0^2 only
    dc = meta.get("dechirp_cell_fd")
    if dc is not None and float(dc) > 0 and plan_doc.get("stages") and plan_doc.get("spectra"):
        st0 = plan_doc["stages"][0]
        sp0 = {s["id"]: s for s in plan_doc["spectra"]}.get(st0.get("spectra"))
        if sp0 and float(sp0.get("T_seg", 0)) > 0:
            return 0.5 * float(dc) * float(sp0["T_seg"]) ** 2
    # Recover N2 design yc = 0.5 * fd_span * h0^2 / Js from params.Js, meta.Js, or label 'Js=<int>'
    if meta.get("shape") == "fdmt_subcoh_zoom" and plan_doc.get("stages") and plan_doc.get("spectra") and plan_doc.get("box"):
        js_val = (meta.get("params") or {}).get("Js")
        if js_val is None:
            js_val = meta.get("Js")
        if js_val is None:
            m_js = re.search(r"\bJs\s*[=:]\s*(\d+)", str(meta.get("label", "")))
            if m_js:
                js_val = int(m_js.group(1))
        if js_val is None:
            fam = str(meta.get("family", ""))
            if fam.startswith(_NON_N2_FDMT_PREFIXES):
                js_val = 1
        if js_val is not None and int(js_val) >= 1:
            st0 = plan_doc["stages"][0]
            sp0 = {s["id"]: s for s in plan_doc["spectra"]}.get(st0.get("spectra"))
            if sp0 and float(sp0.get("T_seg", 0)) > 0:
                fd_span = box_fd_span(_normalize_box(plan_doc["box"]))
                h0 = float(sp0["T_seg"])
                return 0.5 * fd_span * h0 * h0 / float(int(js_val))
    return None


def mtf_dechirp_residual(plan_doc):
    """De-chirp residual guard: the executed stage-0 de-chirp residual of a guarded plan,
    yc_exec = 0.5 * (tile_dfd / eff_cols_fd) * h0^2 in bins of the stage-0 power provider (h0 = its T_seg;
    eff_cols_fd = coarse.cols.fd for sc_a with sc_R == 0 or fstat_seg, = 1 for fft_seg or fixed-R sc_a),
    and the design's yc. Returns (yc_exec, yc_design) or None for plans outside DECHIRP_SHAPES."""
    meta = plan_doc.get("meta") or {}
    if meta.get("shape") not in DECHIRP_SHAPES:
        return None
    st0 = plan_doc["stages"][0]
    sp0 = {s["id"]: s for s in plan_doc["spectra"]}[st0["spectra"]]
    h0 = float(sp0["T_seg"])
    tc = _tile_band_components(plan_doc)
    eff_cols = _dechirp_eff_cols_fd(sp0)
    return 0.5 * (float(tc["tile_dfd"]) / float(eff_cols)) * h0 * h0, mtf_design_yc(plan_doc)


def conform_dechirp_guard(plan_doc):
    """An mtf / h / fdmt_subcoh_zoom plan whose executed de-chirp residual exceeds its design's yc
    does not deliver its certified depth: mark it not certifiable (meta.planfix.uncertified, like the cap rule; the
    certificate refuses it, it can run measured-only). Fail closed: a plan whose design yc
    cannot be found (meta.dechirp_yc, params.yc, params.Js, label, meta.dechirp_cell_fd) is not certifiable whatever
    its residual, so no fixed default limit is relied upon. Returns the reason or None."""
    r = mtf_dechirp_residual(plan_doc)
    if r is None:
        return None
    y_ex, y_d = r
    if y_d and y_ex <= float(y_d) * (1.0 + 1e-6):
        return None
    why = (f"{plan_doc['meta']['shape']} de-chirp residual {y_ex:.3g} bins > design yc {y_d:.3g}" if y_d else
           f"{plan_doc['meta']['shape']} de-chirp residual {y_ex:.3g} bins, design yc unknown") + ": measured-only"
    pf = plan_doc.setdefault("meta", {}).setdefault("planfix", {})
    pf["uncertified"] = (pf["uncertified"] + "; " + why) if pf.get("uncertified") else why
    return why


def conform_windows(plan_doc):
    """Child windows: every rect_window children stage must cover its parent's decoded cell. The translation
    sized windows from its own parent-step estimate (_stage_steps_vec), which may differ from plan.c derive (eff_P = 2 for
    sc_a / dib / h4 bins, the inter-segment drift lattice in fd and fdd): measured on g1e14 (mtf), the stage-3 window
    covered 69 % of the stage-2 cell in f and 95 % in fd, and injected signals were lost at stage 3. Here, per dim d:
    win_d >= ceil(0.5 pstep_d / cstep_d + 0.5) with the DECODED steps (twins_bank.plan_bank_geom = plan.c derive);
    an unresolved parent dimension (step 0) spans the tile, a dimension without child step keeps 0. m_max grows to
    the window's node count. Returns {k: (old win, new win)}."""
    from . import twins_bank as _tb
    st_all = plan_doc["stages"]
    out = {}
    tsz = None
    for k in range(1, len(st_all)):
        st = st_all[k]
        b = st["bank"]
        if b.get("kind") != "children" or b.get("enclosure") != "rect_window" or not b.get("win"):
            continue
        if any(isinstance(w, (list, tuple)) for w in b["win"]):
            continue
        try:
            pg = _tb.plan_bank_geom(plan_doc, k - 1)
            cg = _tb.plan_bank_geom(plan_doc, k)
            if tsz is None:
                tsz = _tb.plan_tile_size(plan_doc)
        except Exception:
            continue
        pstep = list(pg["step"])
        if not pstep[0] > 0:
            pstep[0] = pg["f_bin_hz"]
        cstep = list(cg["step"])
        if not cstep[0] > 0:
            cstep[0] = cg["f_bin_hz"]
        old = [int(w) for w in b["win"]]
        new = list(old)
        for d in range(3):
            if not cstep[d] > 0:
                continue
            if pstep[d] > 0:
                # resolved parent dim: exactly the decoded need (the translation's guess may be too narrow, or
                # too wide where it assumed an unresolved parent)
                new[d] = win_half(pstep[d] / cstep[d])
            elif tsz[d] > 0:
                new[d] = max(old[d], int(math.ceil(0.5 * float(tsz[d]) / cstep[d] + 0.5)))
        if new != old:
            b["win"] = new
            b["m_max"] = int((2 * new[0] + 1) * (2 * new[1] + 1) * (2 * new[2] + 1))
            out[k] = (old, new)
    return out


# Enclosure of A3* -> A3* children stages. "minkowski_ellipsoid" (default, unchanged plans) or
# "exact_cell" (children whose Voronoi cell meets the parent's; 1.4-1.65x fewer children, same certificate).
# Env VERNIER_CHILD_ENCLOSURE overrides the default; use_exact_cells(plan) converts one plan.
CHILD_ENCLOSURE = os.environ.get("VERNIER_CHILD_ENCLOSURE", "minkowski_ellipsoid")
CHILD_ENCLOSURES = ("minkowski_ellipsoid", "exact_cell")


@contextlib.contextmanager
def child_enclosure_set(name):
    """Temporarily select the A3* -> A3* child enclosure (planner knob child_enclosure);
    None keeps the current one (env default); restores the previous value on exit."""
    global CHILD_ENCLOSURE
    old = CHILD_ENCLOSURE
    if name is not None:
        if name not in CHILD_ENCLOSURES:
            raise ValueError(f"child_enclosure must be one of {list(CHILD_ENCLOSURES)}, got {name!r}")
        CHILD_ENCLOSURE = name
    try:
        yield
    finally:
        CHILD_ENCLOSURE = old


def use_exact_cells(plan_doc):
    """Switch every minkowski_ellipsoid children stage with A3* child and parent lattices to exact_cell (m_max is
    re-derived by conform_children from the exact bound). Returns the list of converted stage indices."""
    st_all = plan_doc["stages"]
    out = []
    for k in range(1, len(st_all)):
        b, pb = st_all[k]["bank"], st_all[k - 1]["bank"]
        plk = pb.get("lattice", pb["kind"]) if pb["kind"] == "children" else pb["kind"]
        if (b.get("enclosure") == "minkowski_ellipsoid" and b.get("lattice") == "a3star" and plk == "a3star"
                and pb.get("enclosure") != "pattern"):
            b["enclosure"] = "exact_cell"   # m_max: conform_children sets the exact-cell bound
            out.append(k)
    return out


def conform_children(plan_doc):
    """P-A: m_max of every minkowski_ellipsoid / exact_cell children stage >= the twin's bound for EVERY shift
    (twins_bank.children_bound / exact_cell_counts, max over the first, middle and last tile); the twin's expected
    child count goes to meta.children_expected[k] and is what estimate_plan_units prices.
    Returns {k: (old m_max, new m_max, expected)}."""
    from . import twins_bank as _tb
    st_all = plan_doc["stages"]
    if CHILD_ENCLOSURE == "exact_cell":
        use_exact_cells(plan_doc)
    if not any(st["bank"].get("enclosure") in ("minkowski_ellipsoid", "exact_cell") for st in st_all[1:]):
        return {}
    try:
        n_t = int(_tile_band_components(plan_doc)["n_tiles"])
        ids = sorted({0, n_t // 2, max(0, n_t - 1)})
        tiles = _tb.plan_tiles(plan_doc, ids)
    except Exception:
        return {}
    out = {}
    exp_meta = {}
    for k in range(1, len(st_all)):
        st = st_all[k]
        encl = st["bank"].get("enclosure")
        if encl not in ("minkowski_ellipsoid", "exact_cell"):
            continue
        bnd, ex = 0, 0.0
        for t in tiles:
            bt = _tb.BankTile(st, plan_doc["box"], t, **_tb.plan_bank_geom(plan_doc, k))
            if encl == "exact_cell":
                e_k, b_k = _tb.exact_cell_counts(bt, st_all[k - 1], _tb.plan_bank_geom(plan_doc, k - 1))
                bnd, ex = max(bnd, int(b_k)), max(ex, float(e_k))
                continue
            bnd = max(bnd, int(_tb.children_bound(bt, st_all[k - 1])))
            ex = max(ex, float(_tb.children_expected(bt, st_all[k - 1])))
        old = int(st["bank"].get("m_max", 0))
        if bnd > old or (encl == "exact_cell" and bnd > 0):
            st["bank"]["m_max"] = int(bnd)      # exact_cell: the twin's bound is the m_max
        exp_meta[str(k)] = round(ex, 6)
        out[k] = (old, int(st["bank"]["m_max"]), ex)
    if exp_meta:
        plan_doc.setdefault("meta", {})["children_expected"] = exp_meta
    return out


RESOLVE_SHAPES = ("ss_chain", "fdmt_subcoh_zoom")


def conform_stage_resolution(plan_doc):
    """SS-chain stage-resolution repair: SS-chain plans run their StackSlide stages (INCOH_DIRECT, fftgrid bank or fftgrid
    children, N > 1) over an sc_a provider with cols.fd = J_s > 1 (intra-segment de-chirp columns). plan.c then anchors
    the bank on the provider's columns (I4): J_s fd rows per tile instead of the design's J ~ 1e3-1e5 drift templates,
    resolution ~1e-3 of the twin, leaving no candidate near the source. The design's bank is plan.c's own
    inter-segment drift lattice for one-column providers; it is written as the stage's explicit bank.step (I7a):
    step[1] = f_bin / dt_span, step[2] = 16 f_bin / dt_span^2 where finer than the box, dt_span = (N - 1) T_seg, f_bin =
    1 / (eff_P T_seg). The executor picks the nearest provider column per template (vn_col_lookup_find), so the columns
    keep their de-chirp role. Only RESOLVE_SHAPES (h: the atlas ladders are not the H designs, fail closed via
    stage-0 resolution check until a faithful H translator exists). Idempotent: stages with an explicit step are left alone.
    Returns {k: step}."""
    from . import twins_bank as _tb
    if _plan_shape(plan_doc) not in RESOLVE_SHAPES:
        return {}
    out = {}
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    # sc_a providers with several de-chirp columns: the columns sit at fd_c +- tile_dfd / 2, i.e. up to
    # |y_c| = |fd - fd_c| T^2 ~ 37 chirp cycles (unify-0386, J_s 35); a fixed filter half-width sc_R = 2 de-chirps
    # only the central columns (noise-free stage 0: 0.86 of lambda at the fd centre, 0 at the fd edges). sc_R = 0 is
    # sc_a.c's exact per-column rule R_c = ceil(|y_c| / 2) + 1 (0.82-0.88 across the tile).
    for sp in plan_doc["spectra"]:
        if sp["kind"] == "sc_a" and (sp.get("cols") or {}).get("fd", 1) > 1 and int(sp.get("sc_R", 0)) > 0:
            sp["sc_R"] = 0
            out.setdefault("sc_R", []).append(sp["id"])
    lo, hi = _tb.box_bounds(plan_doc["box"])
    fd_span, fdd_span = hi[1] - lo[1], hi[2] - lo[2]
    for st in plan_doc["stages"]:
        spec = specs[st["spectra"]]
        b = st["bank"]
        lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
        if lk != "fftgrid" or st["combine"]["kind"] != "INCOH_DIRECT" or int(st["N"]) <= 1:
            continue
        cols = spec.get("cols", {})
        if cols.get("fd", 1) <= 1 and cols.get("fdd", 1) <= 1:
            continue
        if any(float(x) > 0 for x in b.get("step", [])):
            continue
        eff_P = 2 if spec["kind"] in ("dib", "h4", "sc_a") else spec["P"]
        f_bin = 1.0 / (eff_P * float(spec["T_seg"]))
        dt = (int(st["N"]) - 1) * float(spec["T_seg"])
        step = [0.0, 0.0, 0.0]
        if f_bin / dt < fd_span:
            step[1] = f_bin / dt
        if int(st["N"]) >= 4 and step[1] > 0 and 16.0 * f_bin / (dt * dt) < fdd_span:
            step[2] = 16.0 * f_bin / (dt * dt)
        if any(step):
            b["step"] = step
            out[int(st["k"])] = step
    if out:
        plan_doc.setdefault("meta", {})["resolved_steps"] = {str(k): v for k, v in out.items()}
    return out


def _fast_final_threshold_estimate(plan_doc, alpha=None):
    """Cheap float64 final-stage threshold estimate for ranking/RAM estimation ONLY.

    Never used for the certificate itself: certified plans always run the proven arb bisection
    `size_final_threshold` before validation and certification.
    """
    fin = plan_doc["stages"][-1]
    sel = fin.get("select") or {}
    if sel.get("kind") != "union_final":
        return
    if (fin.get("combine") or {}).get("kind") == "MAXPLUS_TRACK":
        return
    alpha = _alpha_of(plan_doc) if alpha is None else float(alpha)
    target = (1.0 - CAP_SIZE_SHARE) * alpha * (1.0 - 1e-4)
    dof = int(sel["dof"]) if "dof" in sel else 4 * int(fin["N"])
    bx = plan_doc["box"]
    B = box_bandwidth(bx)
    fd_s = box_fd_span(bx)
    fdd_s = box_fdd_span(bx)
    T, L = float(fin["T"]), float(fin["L"])
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    P = int(specs[fin["spectra"]]["P"]) if fin["spectra"] in specs else 2
    n_f = max(1.0, B * T * P)
    n_fd = max(1.0, fd_s * T * L)
    n_fdd = max(1.0, fdd_s * T * L * L / 6.0)
    trials = max(1.0, n_f * n_fd * n_fdd)
    q_est = min(0.5, max(1e-300, target / trials))
    sel["x"] = float(_chi2_threshold(dof, q_est))


def conform_a3star_orient(plan_doc):
    """Knob a3star_orient = "auto"; no-op under the default "100": re-orient an integer-stride stage-0
    a3star bank (INCOH_DIRECT bcc) to [111] when that raises kappa at a stride no larger than the current one, at the same
    mu and provider P. Covers atlas plan templates, which the planner conforms instead of rebuilding from the ladder.
    Idempotent."""
    if _A3STAR_ORIENT != "auto" or not plan_doc.get("stages"):
        return plan_doc
    st0 = plan_doc["stages"][0]
    b = st0.get("bank") or {}
    c = st0.get("combine") or {}
    if b.get("kind") != "a3star" or str(b.get("orient", "100")) == "111" or not b.get("f_stride_q0") \
            or c.get("kind") != "INCOH_DIRECT" or c.get("variant") != "bcc":
        return plan_doc
    sp0 = next((s for s in plan_doc.get("spectra", []) if s.get("id") == st0.get("spectra")), None)
    if sp0 is None:
        return plan_doc
    step0 = _a3star_f_step_hz(float(st0["T"]), float(st0["L"]), int(st0["N"]), b.get("metric") or "semi", float(b["mu"]))
    fbin0 = 1.0 / (float(sp0["P"]) * float(sp0["T_seg"]))
    q0 = int(b["f_stride_q0"])
    k0 = float(b.get("contraction") or a3star_stride(step0, fbin0)[1])
    q1, k1 = a3star_stride(step0 * _ORIENT_FSTEP["111"], fbin0)
    if 1 <= q1 <= q0 and k1 > k0 + 1e-9:
        b.update(orient="111", f_stride_q0=q1, contraction=round(k1, 9))
    return plan_doc


def conform_plan(plan_doc, alpha=None, final_share=False, yc=None, size_final=False, rank_only=False):
    """Conformance step of every translated plan: the MTF de-chirp cell, child windows and bounds,
    final-stage threshold sizing by bisection on final_size_bound, then the caps.
    size_final=True solves final_size_bound(plan, x_fin) <= (1 - CAP_SIZE_SHARE) alpha exactly (used by
    build_plan_from_ladder); final_share=True raises an unsized prebuilt union_final threshold (never lowers).
    rank_only=True performs geometry-only conformance plus a cheap float64 x_fin estimate for planner ranking only
    (never for certificates). Idempotent."""
    conform_a3star_orient(plan_doc)    # knob a3star_orient=auto (no-op by default)
    conform_s0k(plan_doc)              # knob s0k (no-op by default)
    conform_dechirp_cell(plan_doc, yc=yc)
    conform_stage_resolution(plan_doc)  # SS-chain StackSlide banks on the drift lattice, not the columns
    conform_columns(plan_doc)          # fd columns per tile (also when no RAM fit runs)
    conform_windows(plan_doc)
    conform_children(plan_doc)
    if rank_only:
        if size_final:
            _fast_final_threshold_estimate(plan_doc, alpha=alpha)
        return plan_doc
    if size_final:
        size_final_threshold(plan_doc, alpha=alpha, raise_only=False)
    elif final_share:
        size_final_threshold(plan_doc, alpha=alpha, raise_only=True)
    conform_caps(plan_doc, alpha=alpha)
    conform_dechirp_guard(plan_doc)    # after the caps (conform_caps rewrites meta.planfix)
    return plan_doc


def stage0_resolution(plan_doc, est=None):
    """Unresolved-bank check: executor stage-0 templates per Hz (decoded steps, twins_bank.plan_bank_geom =
    plan.c derive) over the twin's priced stage-0 templates per Hz (estimate_plan_units). Metric lattices (a3star /
    a2star) are resolved by construction (returns None). A ratio << 1 means the executor runs a coarser bank than the
    certificate prices (one row per tile in fd or fdd: anchored provider columns, e.g. ss_chain cols fd 2, h fdd):
    the certified depth is not delivered and the measured cost is far below the price."""
    from . import twins_bank as _tb
    st = plan_doc["stages"][0]
    b = st["bank"]
    if b.get("lattice", b["kind"]) not in ("fftgrid", "rect_fmean"):
        return None
    if st["combine"]["kind"] == "MAXPLUS_TRACK":
        return None   # the twin counts wander tracks, not bank templates (a different count; not comparable)
    # (fd, fdd) rows per frequency node only: the f axis differs by design for half-bin providers (eff_P = 2 vs the
    # twin's P), which their capture law covers; an unresolved bank is one row per tile in fd or fdd
    g = _tb.plan_bank_geom(plan_doc, 0)
    tc = _tile_band_components(plan_doc)
    rows = 1.0
    for d, ext in ((1, tc["tile_dfd"]), (2, tc["tile_dfdd"])):
        if ext > 0 and g["step"][d] > 0:
            rows *= max(1.0, ext / g["step"][d])
    T, L = float(st["T"]), float(st["L"])
    bx = _normalize_box(plan_doc["box"])
    if is_braking_per_tile(bx):
        # per-tile braking cells: rows of one (widest) cell against the twin's continuum rows of the same
        # cell (tile_dfd / tile_dfdd are the worst cell's extents, braking_cell_extents; the global braking span
        # n_hi fd_max^2 / f_lo is no cell's)
        twin_cell = max(1.0, tc["tile_dfd"] * T * L) * max(1.0, tc["tile_dfdd"] * T * L * L / 6.0)
        return rows / twin_cell
    exec_rows = rows * tc["n_fd"] * tc["n_fdd"]
    twin_rows = max(1.0, box_fd_span(bx) * T * L) * max(1.0, box_fdd_span(bx) * T * L * L / 6.0)
    return exec_rows / twin_rows


RESOLUTION_MIN = 0.1      # decoded / twin stage-0 (fd, fdd) rows below this: unresolved bank, rejected
#                           (measured: resolved designs >= 0.38, unresolved <= 4e-4)


def stage0_drift_lattice(plan_doc):
    """True when stage 0 runs the inter-segment drift lattice. The C plan
    decoder (src/exec/plan.c derive) gives a rectangular stage-0 bank (fftgrid / rect_fmean) under INCOH_TREE, or under
    multi-segment INCOH_DIRECT without provider columns, the steps step_fd = f_bin / dt_span (and step_fdd =
    16 f_bin / dt_span^2 for trees with >= 4 leaves); twins_bank.plan_bank_geom mirrors it. The continuum count
    n_fd = fd_span T L of estimate_plan_units is ~P (N - 1) / N too low for these banks (measured 1.5-10x), so
    estimate_plan_units counts their stage-0 templates exactly (stage0_exact_count) instead."""
    from . import twins_bank as _tb
    st = plan_doc["stages"][0]
    b = st["bank"]
    if b["kind"] not in ("fftgrid", "rect_fmean"):
        return False
    ck = st["combine"]["kind"]
    sp = {s["id"]: s for s in plan_doc["spectra"]}[st["spectra"]]
    cols = sp.get("cols", {}) or {}
    if not (ck == "INCOH_TREE" or (ck == "INCOH_DIRECT" and int(st["N"]) > 1 and int(cols.get("fd", 1)) <= 1
                                   and int(cols.get("fdd", 1)) <= 1)):
        return False
    # (an explicit bank.step, I7a, is counted exactly too: the exact count is never wrong)
    g = _tb.plan_bank_geom(plan_doc, 0)
    return bool(g["step"][1] > 0.0 or g["step"][2] > 0.0)


def _stage0_bank_tile(plan_doc, tile):
    from . import twins_bank as _tb
    st = plan_doc["stages"][0]
    return _tb.BankTile(st, plan_doc["box"], tile, seed=(plan_doc.get("rng") or {}).get("seed", 0),
                        **_tb.plan_bank_geom(plan_doc, 0))


_S0_TILES_CACHE = {}
PER_TILE_EXACT_MAX_TILES = 20000   # above this, per-tile stage-0 counts use the vectorised cell bound
CURVED_EXACT_MAX_COLS = 2_000_000  # curved region: above this many (c1, c2) columns per tile the polytope count bounds it


def _stage0_tile_count(plan_doc, t):
    """Stage-0 count of one tile for the planner / certificate: exact; for the curved braking region (box.fdd.region
    "curved") exact column by column when the tile has <= CURVED_EXACT_MAX_COLS columns, else the count of the same
    bank without the curved test (the polytope bank, a superset: rigorous upper bound, O(n2) fast paths)."""
    bt = _stage0_bank_tile(plan_doc, t)
    if bt.region.get("cv") is not None:
        ncol = max(0, bt.hi[1] - bt.lo[1]) * max(0, bt.hi[2] - bt.lo[2])
        if ncol > CURVED_EXACT_MAX_COLS:
            return bt.count(curved=False)
    return bt.count()


def _per_tile_cell_grid(plan_doc):
    """(g, delta, off) of the per-tile tiling (tile counts, covering f pad, per-tile offsets) for _per_tile_cell_arrays."""
    from . import twins_bank as _tb
    lo, hi = _tb.box_bounds(plan_doc["box"])
    t = plan_doc["prep"].get("tile", {})
    steps = (t.get("df_hz", 0.0), t.get("dfd", 0.0), t.get("dfdd", 0.0))
    g = [max(1, int(math.ceil((hi[d] - lo[d]) / steps[d] * (1 - 1e-12)))) if (steps[d] > 0 and hi[d] > lo[d]) else 1
         for d in range(3)]
    delta = _tb.plan_fpad(plan_doc)
    return g, delta, _tb.per_tile_offsets(plan_doc, delta)


def _per_tile_cell_arrays(plan_doc, f_range=None, _grid=None):
    """Per-tile cells (tiles.c per_tile_ranges) of every tile as numpy arrays f_lo, f_hi, fd_lo, fd_hi, fdd_lo,
    fdd_hi (float; the bound below widens them outward, so last-bit differences to the C tiler do not matter).
    f_range = (a, b): only the cells of f tiles a <= i < b (the same values, in the same order)."""
    import numpy as _np
    from . import twins_bank as _tb
    box = plan_doc["box"]
    lo, hi = _tb.box_bounds(box)
    g, delta, off = _grid or _per_tile_cell_grid(plan_doc)
    fa, fb = (0, g[0]) if f_range is None else (int(f_range[0]), min(int(f_range[1]), g[0]))
    nf = fb - fa
    i0 = _np.arange(fa, fb, dtype=float)
    wf = (hi[0] - lo[0]) / g[0]
    fl = lo[0] + wf * i0
    fh = _np.where(i0 == g[0] - 1, hi[0], lo[0] + wf * (i0 + 1))
    fe = _np.minimum(fh + delta, hi[0])
    fle = _np.maximum(fl - delta, lo[0])
    j = _np.arange(g[1], dtype=float)
    k = _np.arange(g[2], dtype=float)
    F = lambda a: _np.repeat(a, g[1] * g[2])                          # noqa: E731  f-major tile order
    if box["fd"]["rule"] == "age":
        dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(nf)
    else:
        dlo, dhi = _np.full(nf, lo[1]), _np.full(nf, hi[1])
    if off is not None:
        # variable fd cells per f tile (tiles.c): n_fd(i) = (off[i+1] - off[i]) / n_fdd
        nfd = (_np.diff(_np.array(off, dtype=_np.int64)) // g[2]).astype(_np.int64)[fa:fb]
        fi = _np.repeat(_np.arange(nf), nfd)
        jj = (_np.arange(nfd.sum()) - _np.repeat(_np.concatenate(([0], _np.cumsum(nfd)[:-1])), nfd)).astype(float)
        nn = nfd[fi].astype(float)
        wd = (dhi[fi] - dlo[fi]) / nn
        fd_lo = dlo[fi] + wd * jj
        fd_hi = _np.where(jj == nn - 1, dhi[fi], dlo[fi] + wd * (jj + 1))
        fd_lo = _np.repeat(fd_lo, g[2]); fd_hi = _np.repeat(fd_hi, g[2])
        F = lambda a: _np.repeat(_np.repeat(a, nfd), g[2])            # noqa: E731
    else:
        wd = (dhi - dlo) / g[1]
        fd_lo = (dlo[:, None] + wd[:, None] * j[None, :])
        fd_hi = _np.where(j[None, :] == g[1] - 1, dhi[:, None], dlo[:, None] + wd[:, None] * (j[None, :] + 1))
        fd_lo = _np.repeat(fd_lo.ravel(), g[2]); fd_hi = _np.repeat(fd_hi.ravel(), g[2])
    rule = box["fdd"]["rule"]
    if rule == "age":
        tf = _tb.box_tau_fdd(box)
        ddlo, ddhi = F(_np.zeros(nf)), F(box["fdd"]["k_hi"] * fe / (tf * tf))
    elif rule == "braking":
        a2, b2 = fd_lo * fd_lo, fd_hi * fd_hi
        q_min = _np.where((fd_lo <= 0) & (fd_hi >= 0), 0.0, _np.minimum(a2, b2)); q_max = _np.maximum(a2, b2)
        fle_t, fe_t = F(fle), F(fe)
        vals = [float(n) * q / ff for n in (box["fdd"]["n_lo"], box["fdd"]["n_hi"]) for q in (q_min, q_max)
                for ff in (fle_t, fe_t)]
        ddlo, ddhi = _np.min(vals, axis=0), _np.max(vals, axis=0)
        cap = _tb.braking_cap(box, 1.0) * fe_t                        # braking cap as in tiles.c per_tile_ranges
        ddlo, ddhi = _np.minimum(ddlo, cap), _np.minimum(ddhi, cap)
        ta = _tb.agecons_tau(box)
        if ta > 0:                                                    # age-consistent cap as in tiles.c per_tile_ranges
            m = _np.maximum(_np.abs(fd_lo), _np.abs(fd_hi))
            cap = (m / ta + (m * m) / fle_t) * (1.0 + 1e-12)
            ddlo, ddhi = _np.minimum(ddlo, cap), _np.minimum(ddhi, cap)
    else:
        ddlo, ddhi = F(_np.full(nf, lo[2])), F(_np.full(nf, hi[2]))
    kk = _np.tile(k, len(fd_lo) // g[2])
    wdd = (ddhi - ddlo) / g[2]
    fdd_lo = ddlo + wdd * kk
    fdd_hi = _np.where(kk == g[2] - 1, ddhi, ddlo + wdd * (kk + 1))
    return F(fl), F(fh), fd_lo, fd_hi, fdd_lo, fdd_hi, g


def _n_tiles_of(plan_doc):
    from . import twins_bank as _tb
    off = _tb.per_tile_offsets(plan_doc)
    if off is not None:
        return off[-1]
    lo, hi = _tb.box_bounds(plan_doc["box"])
    t = plan_doc["prep"].get("tile", {})
    n = 1
    for d, key in enumerate(("df_hz", "dfd", "dfdd")):
        st = float(t.get(key) or 0.0)
        if st > 0 and hi[d] > lo[d]:
            n *= max(1, int(math.ceil((hi[d] - lo[d]) / st * (1 - 1e-12))))
    return n


def _cell_f_span(fl, fh, lo, hi, pp, pm, f_reach=None, p0=(0.0, 0.0)):
    """f extent of a per-tile cell's bank region (numpy arrays of the f slices [fl, fh]). f_reach None: a stage-0 cell
    (f faces padded only at the box faces). f_reach r (stage k >= 1, per-tile cells): the children of the cell's stage-0
    points, i.e. the slice widened by the stage-0 f pads p0 = (pad(+f), pad(-f)) and r on both sides, cut to the box
    padded by the stage-k pads (children are clipped to the global box in f); r = inf gives the whole padded box."""
    import numpy as _np
    if f_reach is None:
        return _np.where(fl <= lo[0], fl - pm[0], fl), _np.where(fh >= hi[0], fh + pp[0], fh)
    r = float(f_reach)
    return _np.maximum(lo[0] - pm[0], fl - p0[1] - r), _np.minimum(hi[0] + pp[0], fh + p0[0] + r)


def _per_tile_cell_bound_by_f(plan_doc, bt, grid, lo, hi, pp, pm):
    """per_tile_cell_bound for age / range fdd rules in O(f tiles): all cells of an f tile share its f slice and are
    equal slices of the tile's fd and fdd ranges, so each cell's span is at most the slice width plus a float-rounding
    allowance (cell bounds lo + w j differ from w by a few ulp of the range ends); the per-cell bound is monotone in
    the spans, so n_cells(f tile) x bound(max spans) is an upper bound of the per-cell sum (rigorous, >= that sum)."""
    import numpy as _np
    from . import twins_bank as _tb
    box = plan_doc["box"]
    g, delta, off = grid
    eps = 4.0 * 2.220446049250313e-16
    i0 = _np.arange(g[0], dtype=float)
    wf = (hi[0] - lo[0]) / g[0]
    fl = lo[0] + wf * i0
    fh = _np.where(i0 == g[0] - 1, hi[0], lo[0] + wf * (i0 + 1))
    fe = _np.minimum(fh + delta, hi[0])
    if box["fd"]["rule"] == "age":
        dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(g[0])
    else:
        dlo, dhi = _np.full(g[0], lo[1]), _np.full(g[0], hi[1])
    nfd = (_np.diff(_np.array(off, dtype=_np.int64)) // g[2]).astype(float) if off is not None else _np.full(g[0], float(g[1]))
    if box["fdd"]["rule"] == "age":
        tf = _tb.box_tau_fdd(box)
        ddlo, ddhi = _np.zeros(g[0]), box["fdd"]["k_hi"] * fe / (tf * tf)
    else:
        ddlo, ddhi = _np.full(g[0], lo[2]), _np.full(g[0], hi[2])
    def wmax(a, b, n):
        return (b - a) / n * (1.0 + 1e-12) + eps * (_np.abs(a) + _np.abs(b))
    flo = _np.where(fl <= lo[0], fl - pm[0], fl)
    fhi = _np.where(fh >= hi[0], fh + pp[0], fh)
    spans = [fhi - flo,
             wmax(dlo, dhi, nfd) + pp[1] + pm[1] + eps * (_np.abs(dlo) + _np.abs(dhi) + pp[1] + pm[1]),
             wmax(ddlo, ddhi, g[2]) + pp[2] + pm[2] + eps * (_np.abs(ddlo) + _np.abs(ddhi) + pp[2] + pm[2])]
    ncell = nfd * g[2]
    gen = bt.gen
    if bt.kind in (0, 3):
        cnt = _np.ones(g[0])
        for d in range(3):
            if bt.active[d]:
                cnt = cnt * (_np.floor(_np.maximum(spans[d], 0.0) / abs(gen[d][d]) * (1 + 1e-9)) + 2.0)
        return float(math.fsum((ncell * cnt).tolist()) * (1 + 1e-12))
    nd = 3 if bt.kind == 1 else 2
    G = _np.array([[gen[i][j] for j in range(nd)] for i in range(nd)])
    det = abs(_np.linalg.det(G))
    vol = _np.ones(g[0])
    for d in range(nd):
        row = sorted((abs(gen[d][j]) for j in range(nd)), reverse=True)
        h = row[0] + row[1] / 2 if nd == 3 else row[0]
        vol = vol * (_np.maximum(spans[d], 0.0) + 2 * h)
    cvol = 4.0 if nd == 3 else 2.0
    return float(math.fsum((ncell * (_np.floor(vol / (cvol * det) * (1 + 1e-9)) + 1.0)).tolist()))


def per_tile_cell_bound(plan_doc, k=0):
    """Rigorous upper bound on the stage-k bank points summed over all per-tile cells, vectorised (millions of
    cells in seconds). Region of a cell: its f slice (outer box faces padded), its fd / fdd ranges padded on both sides
    (each cell is padded, tiles.c / bank.c), polytope faces ignored (superset). Rectangular banks with a diagonal
    generator: prod_d (floor(span_d / |g_dd| (1 + 1e-9)) + 2); A3* / A2*: the Voronoi packing bound of stage_box_count,
    vol(region (+) V) / (c_vol |det G|) (1 + 1e-9) + 1. Returns inf where no bound is implemented."""
    import numpy as _np
    from . import twins_bank as _tb
    st = plan_doc["stages"][k]
    t = _tb.plan_tiles(plan_doc, [0])[0]
    try:
        bt = _tb.BankTile(st, plan_doc["box"], t, seed=(plan_doc.get("rng") or {}).get("seed", 0),
                          **_tb.plan_bank_geom(plan_doc, k))
    except ValueError:
        return math.inf
    lo, hi = _tb.box_bounds(plan_doc["box"])
    pad = plan_doc["box"].get("pad", "R2") == "R2"
    E = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
    M = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    pp = [bt.pad(E[d]) if pad else 0.0 for d in range(3)]
    pm = [bt.pad(M[d]) if pad else 0.0 for d in range(3)]
    gen = bt.gen
    if bt.kind in (0, 3):
        if any(gen[i][j] != 0.0 for i in range(3) for j in range(3) if i != j):
            return math.inf
    elif bt.kind in (1, 2):
        nd = 3 if bt.kind == 1 else 2
        G = _np.array([[gen[i][j] for j in range(nd)] for i in range(nd)])
        det = abs(_np.linalg.det(G))
        if not det > 0:
            return math.inf
    else:
        return math.inf
    grid = _per_tile_cell_grid(plan_doc)
    if plan_doc["box"]["fdd"]["rule"] != "braking":
        return _per_tile_cell_bound_by_f(plan_doc, bt, grid, lo, hi, pp, pm)
    # braking (fdd range per fd cell): f-tile chunks of about 2^21 cells (memory-bounded), chunk sums added with fsum
    n_f = grid[0][0]
    n_cells = grid[2][-1] if grid[2] is not None else grid[0][0] * grid[0][1] * grid[0][2]
    step = max(1, int((1 << 21) * n_f // max(1, n_cells)))
    parts = []
    for a in range(0, n_f, step):
        fl, fh, dl, dh, ddl, ddh, g = _per_tile_cell_arrays(plan_doc, (a, a + step), _grid=grid)
        flo = _np.where(fl <= lo[0], fl - pm[0], fl)
        fhi = _np.where(fh >= hi[0], fh + pp[0], fh)
        spans = [fhi - flo, (dh + pp[1]) - (dl - pm[1]), (ddh + pp[2]) - (ddl - pm[2])]
        if bt.kind in (0, 3):
            cnt = _np.ones(len(fl))
            for d in range(3):
                if bt.active[d]:
                    cnt = cnt * (_np.floor(_np.maximum(spans[d], 0.0) / abs(gen[d][d]) * (1 + 1e-9)) + 2.0)
            parts.append(float(cnt.sum()))
        else:
            vol = _np.ones(len(fl))
            for d in range(nd):
                row = sorted((abs(gen[d][j]) for j in range(nd)), reverse=True)
                h = row[0] + row[1] / 2 if nd == 3 else row[0]
                vol = vol * (_np.maximum(spans[d], 0.0) + 2 * h)
            cvol = 4.0 if nd == 3 else 2.0
            parts.append(float((_np.floor(vol / (cvol * det) * (1 + 1e-9)) + 1.0).sum()))
    total = math.fsum(parts)
    return float(total * (1 + 1e-12)) if bt.kind in (0, 3) else float(total)


# -------------------------------------------------------------------------------------- braking wedges
# Per-tile braking wedges (box.fdd.rule "braking", box.rect_at_fmax "per_tile") cut every f tile into fd x fdd cells
# (tiles.c per_tile_ranges); each cell is its own padded bank region. The executor's stage-0 count is the sum of the cell
# counts (exec.c evaluated[0] = vn_bank_count per tile), and the children of stage k >= 1 are clipped to the cell's own
# fd / fdd ranges (children.c children_impl: vn__region_make(tile_faces=0); only f is the global box). The functions
# below give (a) the planner's stage-0 price count = the executed count (exact <= PER_TILE_EXACT_MAX_TILES tiles, else a
# rigorous cell bound) and (b) a rigorous per-cell union bound on the distinct stage-k lattice points (k >= 1) the
# executor can emit, replacing the global bounding rectangle (L_box) in the size certificate.
WEDGE_PRICE_EXACT_MAX = 64            # cells: the planner's price count is the exact twin sum up to this many tiles
_WEDGE_K0_CACHE = {}


def is_braking_per_tile(box):
    from . import twins_bank as _tb
    return _tb.box_mode(box) == "per_tile" and box.get("fdd", {}).get("rule") == "braking"


def _closed_form_ok(box):
    """The closed-form cell sums need n_lo >= 0, no age cap (k_hi) and fd <= 0 (age rule or a non-positive range)."""
    fdd, fd = box["fdd"], box["fd"]
    if fdd.get("rule") != "braking" or fdd.get("k_hi") or not float(fdd["n_lo"]) >= 0.0:
        return False
    if fdd.get("region", "polytope") not in ("polytope", "curved"):
        return False
    return fd["rule"] == "age" or (fd["rule"] == "range" and float(fd["hi"]) <= 0.0)


def per_tile_cell_bound_fast(plan_doc, k=0, f_reach=None):
    """Closed-form O(f tiles) rigorous upper bound on the stage-k bank points summed over all per-tile cells of
    a braking wedge (per_tile_cell_bound's per-cell bound summed analytically over the fd and fdd cells of every f tile;
    floor(x) <= x; outward margins: relative 1e-9 on the fd^2 sums, eps (|a| + |b|) on every span, 1e-9 on the total).

    f_reach None: stage-0 tile regions (f faces padded only at the box faces, as per_tile_cell_bound).
    f_reach r >= 0 (stage k >= 1): region of the children of the cell's stage-0 points: f within the cell's f range padded by
    the stage-0 bank's f pads and r on both sides, cut to the box padded by the stage-k pads (children are clipped to the
    global box in f, tile_faces=0); fd / fdd = the cell's ranges padded by the stage-k pads (polytope faces ignored:
    superset). Returns inf where the closed form does not apply (_closed_form_ok) or the bank has no bound."""
    import numpy as _np
    from . import twins_bank as _tb
    box = plan_doc["box"]
    if not (is_braking_per_tile(box) and _closed_form_ok(box)):
        return math.inf
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t0 = _tb.plan_tiles(plan_doc, [0])[0]
    try:
        bt = _tb.BankTile(plan_doc["stages"][k], box, t0, seed=seed, **_tb.plan_bank_geom(plan_doc, k))
        bt0 = bt if k == 0 else _tb.BankTile(plan_doc["stages"][0], box, t0, seed=seed, **_tb.plan_bank_geom(plan_doc, 0))
    except ValueError:
        return math.inf
    lo, hi = _tb.box_bounds(box)
    padded = box.get("pad", "R2") == "R2"
    E = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
    M = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    pp = [bt.pad(E[d]) if padded else 0.0 for d in range(3)]
    pm = [bt.pad(M[d]) if padded else 0.0 for d in range(3)]
    gen = bt.gen
    if bt.kind in (0, 3):
        if any(gen[i][j] != 0.0 for i in range(3) for j in range(3) if i != j):
            return math.inf
        nd = 0
    elif bt.kind in (1, 2):
        nd = 3 if bt.kind == 1 else 2
        G = _np.array([[gen[i][j] for j in range(nd)] for i in range(nd)])
        det = abs(float(_np.linalg.det(G)))
        if not det > 0:
            return math.inf
        h = []
        for d in range(nd):
            row = sorted((abs(gen[d][j]) for j in range(nd)), reverse=True)
            h.append(row[0] + row[1] / 2 if nd == 3 else row[0])
    else:
        return math.inf
    g, delta, off = _per_tile_cell_grid(plan_doc)
    eps = 4.0 * 2.220446049250313e-16
    nf = g[0]
    i0 = _np.arange(nf, dtype=float)
    wf = (hi[0] - lo[0]) / nf
    fl = lo[0] + wf * i0
    fh = _np.where(i0 == nf - 1, hi[0], lo[0] + wf * (i0 + 1))
    fe = _np.minimum(fh + delta, hi[0])
    fle = _np.maximum(fl - delta, lo[0])
    if box["fd"]["rule"] == "age":
        dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(nf)
    else:
        dlo, dhi = _np.full(nf, lo[1]), _np.full(nf, hi[1])
    nfd = ((_np.diff(_np.array(off, dtype=_np.int64)) // g[2]).astype(float) if off is not None
           else _np.full(nf, float(g[1])))
    w = (dhi - dlo) / nfd
    # sum over the fd cells [A - w (j+1), A - w j] (A = -dlo >= 0) of q_max = (A - w j)^2 and q_min = (A - w (j+1))^2
    A = -dlo
    S1 = nfd * (nfd - 1.0) / 2.0
    S2 = (nfd - 1.0) * nfd * (2.0 * nfd - 1.0) / 6.0
    sq_max = _np.maximum(0.0, nfd * A * A - 2.0 * A * w * S1 + w * w * S2) * (1.0 + 1e-9)
    sq_min = _np.maximum(0.0, nfd * A * A - 2.0 * A * w * (S1 + nfd) + w * w * (S2 + 2.0 * S1 + nfd)) * (1.0 - 1e-9)
    n_lo, n_hi = float(box["fdd"]["n_lo"]), float(box["fdd"]["n_hi"])
    s_hi = n_hi * sq_max / fle                                      # sum_j fdd_hi(j)
    s_lo = n_lo * sq_min / fe                                       # sum_j fdd_lo(j)  (n_lo >= 0: n_lo q_min / f_eff)
    ncell = nfd * g[2]
    # f spans
    if f_reach is None:
        flo = _np.where(fl <= lo[0], fl - pm[0], fl)
        fhi = _np.where(fh >= hi[0], fh + pp[0], fh)
    else:
        p0p, p0m = (bt0.pad(E[0]), bt0.pad(M[0])) if padded else (0.0, 0.0)
        flo = _np.maximum(lo[0] - pm[0], fl - p0m - float(f_reach))
        fhi = _np.minimum(hi[0] + pp[0], fh + p0p + float(f_reach))
    span_f = _np.maximum(fhi - flo, 0.0) + eps * (_np.abs(flo) + _np.abs(fhi))
    span_fd = w * (1.0 + 1e-12) + eps * (_np.abs(dlo) + _np.abs(dhi)) + pp[1] + pm[1]
    # sum over the cells of one f tile of the fdd spans: sum_j (fdd_hi(j) - fdd_lo(j)) + rounding + pads
    sum_fdd = (s_hi - s_lo) * (1.0 + 1e-12) + 2.0 * g[2] * eps * (s_hi + s_lo) + ncell * (pp[2] + pm[2])
    sum_fdd = _np.maximum(sum_fdd, ncell * (pp[2] + pm[2]))
    if nd == 0:
        cnt = ncell.copy()
        fac = _np.ones(nf)
        spans = (span_f, span_fd)
        for d in range(2):
            if bt.active[d]:
                fac = fac * (spans[d] / abs(gen[d][d]) * (1.0 + 1e-9) + 2.0)
        if bt.active[2]:
            cnt = sum_fdd / abs(gen[2][2]) * (1.0 + 1e-9) + 2.0 * ncell
        tot = fac * cnt
    elif nd == 3:
        tot = ((span_f + 2 * h[0]) * (span_fd + 2 * h[1]) * (sum_fdd + 2 * h[2] * ncell) / (4.0 * det) * (1.0 + 1e-9)
               + ncell)
    else:
        tot = (span_f + 2 * h[0]) * (span_fd + 2 * h[1]) * ncell / (2.0 * det) * (1.0 + 1e-9) + ncell
    return float(math.fsum(tot.tolist()) * (1.0 + 1e-9))


def _n_cells_of(plan_doc):
    return _n_tiles_of(plan_doc)


def stage0_price_count(plan_doc):
    """The planner's stage-0 count of a per-tile braking wedge = the executed bank, exact or a proven upper
    bound: the exact per-tile twin sum for <= WEDGE_PRICE_EXACT_MAX tiles, else the closed-form cell bound (O(f tiles);
    A3*: equal to the vectorised cell bound to 1e-6, drift lattices 1.02-1.06x the exact sum; the planner prices
    thousands of tilings per call), else (closed form not applicable) the vectorised cell bound / exact sum. The
    certificate keeps its own K_0 (stage0_exact_count). Memoised on the geometry."""
    import hashlib
    import json as _json
    key = hashlib.sha256(_json.dumps([plan_doc.get(k) for k in ("box", "data", "prep", "spectra", "rng")] +
                                     [{k: v for k, v in st.items() if k != "select"} for st in plan_doc["stages"]],
                                     sort_keys=True, default=str).encode()).hexdigest()
    hit = _WEDGE_K0_CACHE.get(key)
    if hit is not None:
        return hit
    # the planner prices thousands of tilings per call (RAM fit of every atlas row): the closed-form bound (O(f tiles),
    # A3*: = the cell bound to 1e-6; drift lattices: 1.02-1.06x the exact sum) first; tiny tilings exactly
    n = _n_cells_of(plan_doc)
    v = float(stage0_exact_count_tiles(plan_doc)) if n <= WEDGE_PRICE_EXACT_MAX else per_tile_cell_bound_fast(plan_doc, 0)
    if not math.isfinite(v):
        v = float(per_tile_cell_bound(plan_doc, 0)) if n > PER_TILE_EXACT_MAX_TILES else float(stage0_exact_count_tiles(plan_doc))
    if len(_WEDGE_K0_CACHE) > 4096:
        _WEDGE_K0_CACHE.clear()
    _WEDGE_K0_CACHE[key] = v
    return v


def children_f_reach(plan_doc, k):
    """Rigorous bound on |f(stage-k child) - f(its stage-0 ancestor)| through minkowski_ellipsoid or exact_cell
    children stages 1..k (children.c enum_parent: child c within [y_d - h_d, y_d + h_d] around the parent's position y in
    the child's c space, h_d = sqrt(E_c[d][d]) of enclosure_c; |df| <= sum_j |gen[0][j]| h_j), with a relative 1e-6 and
    a two-f-step margin per stage. exact_cell: a child's Voronoi cell meets the parent's, c - y in K V (+) V_c,
    and K V (parent cell) lies in the parent cover, V_c in the child covering ellipsoid, so c - y lies in the same
    outer ellipsoid E_c (exact_cell children are a subset of the minkowski_ellipsoid children; for orient '111' parents the
    cell is (gen_p S^-1) V, the same set). inf for other enclosures (no bound implemented)."""
    from . import twins_bank as _tb
    box = plan_doc["box"]
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t0 = _tb.plan_tiles(plan_doc, [0])[0]
    r = 0.0
    for i in range(1, k + 1):
        st = plan_doc["stages"][i]
        b = st["bank"]
        if b["kind"] != "children" or b.get("enclosure", "rect_window") not in ("minkowski_ellipsoid", "exact_cell", "pattern"):
            return math.inf
        try:
            bti = _tb.BankTile(st, box, t0, seed=seed, **_tb.plan_bank_geom(plan_doc, i))
            if b.get("enclosure") == "pattern":
                pat = b["pattern"]
                M_pat = float(pat["M"])
                # child = p + gen_coarse @ o_j + gen_fine @ e_j, |e_j| <= 0.5
                max_df = max(abs(bti.gen[0][0] * M_pat * o[0] + bti.gen[0][1] * M_pat * o[1] + bti.gen[0][2] * M_pat * o[2])
                             for o in pat["offsets"])
                r += (max_df + 0.5 * sum(abs(bti.gen[0][j]) for j in range(3))) * (1.0 + 1e-6) + 2.0 * abs(bti.gen[0][0])
                continue
            Ec, nd, _ = _tb.enclosure_c(bti, plan_doc["stages"][i - 1])
        except (ValueError, ZeroDivisionError):
            return math.inf
        hh = [math.sqrt(max(0.0, Ec[d][d])) for d in range(nd)]
        r += sum(abs(bti.gen[0][j]) * hh[j] for j in range(nd)) * (1.0 + 1e-6) + 2.0 * abs(bti.gen[0][0])
    return r


def per_tile_union_bound(plan_doc, k):
    """Rigorous upper bound on the distinct stage-k (k >= 1) lattice points the executor can emit for a per-tile
    braking wedge: sum over the cells of the children region bound (per_tile_cell_bound_fast with the children f reach).
    inf where it does not apply (other boxes / enclosures)."""
    if k < 1 or not is_braking_per_tile(plan_doc["box"]):
        return math.inf
    r = children_f_reach(plan_doc, k)
    if not math.isfinite(r):
        return math.inf
    return per_tile_cell_bound_fast(plan_doc, k, f_reach=r)


def per_tile_has_cells(plan_doc):
    """True for a per-tile box with an f tile cut into more than one fd / fdd cell. Its cells' bank
    regions overlap by the stage pads at every stage, every cell evaluates its own region, and the run merge keeps the
    union of the final-stage copies (run.merge_candidates), so a lattice point near a cell face is evaluated once per
    cell holding it (up to 4 at corners)."""
    import numpy as _np
    from . import twins_bank as _tb
    if _tb.box_mode(plan_doc["box"]) != "per_tile":
        return False
    g, _, off = _per_tile_cell_grid(plan_doc)
    if off is not None:
        return bool((_np.diff(_np.asarray(off, dtype=_np.int64)) > 1).any())
    return g[1] * g[2] > 1


def _children_f_reach_any(plan_doc, k):
    """f reach of stage-k children around their stage-0 ancestor: children_f_reach (minkowski enclosures), else the
    accumulated rect-window reach (fftgrid / rect_fmean rect_window stages), else inf."""
    r = children_f_reach(plan_doc, k)
    if not math.isfinite(r) and all(
            (st["bank"].get("lattice", st["bank"]["kind"]) in ("fftgrid", "rect_fmean")
             and st["bank"].get("enclosure", "rect_window") == "rect_window" and st["bank"].get("win"))
            for st in plan_doc["stages"][1:k + 1]):
        r = _rect_reach_rho(plan_doc, k)[0]
    return r


def _children_reach_dims(plan_doc, k):
    """Per-dimension bound [r_f, r_fd, r_fdd] on |theta_d(stage-k child) - theta_d(its stage-0 ancestor)|
    through children stages 1..k. Minkowski-ellipsoid stages: the child's c within [y - h, y + h] of the parent's
    position y in the child's c space (twins_bank.enclosure_c), |d theta_d| <= sum_j |gen[d][j]| h_j (relative 1e-6 and
    two child steps of margin per stage, as children_f_reach). Rect-window stages (fftgrid / rect_fmean): the largest
    window offset + 1 child step (children.c places the window at the rounded parent lam; every stage's lam is relative
    to the same tile centre track, so no frame drift). inf where neither applies.""" 
    from . import twins_bank as _tb
    box = plan_doc["box"]
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t0 = _tb.plan_tiles(plan_doc, [0])[0]
    r = [0.0, 0.0, 0.0]
    for i in range(1, k + 1):
        st = plan_doc["stages"][i]
        b = st["bank"]
        enc = b.get("enclosure", "rect_window")
        if b["kind"] == "children" and enc in ("minkowski_ellipsoid", "exact_cell"):
            # exact_cell: c - y in K V (+) V_c (the child's Voronoi cell meets the parent's), inside the same
            # outer ellipsoid E_c as the minkowski_ellipsoid children (a subset), so the same reach
            try:
                bti = _tb.BankTile(st, box, t0, seed=seed, **_tb.plan_bank_geom(plan_doc, i))
                Ec, nd, _ = _tb.enclosure_c(bti, plan_doc["stages"][i - 1])
            except (ValueError, ZeroDivisionError):
                return [math.inf] * 3
            hh = [math.sqrt(max(0.0, Ec[d][d])) for d in range(nd)]
            for d in range(3):
                if d < nd:
                    r[d] += sum(abs(bti.gen[d][j]) * hh[j] for j in range(nd)) * (1.0 + 1e-6) + 2.0 * abs(bti.gen[d][d])
            continue
        if (b.get("lattice", b["kind"]) in ("fftgrid", "rect_fmean") and enc == "rect_window" and b.get("win")):
            # children.c (vn__children_rect_geom): child index = round((lam_d - o_d) / g_d - s_d) + w, w in [wlo, whi],
            # lam of every stage relative to the same tile centre track (no frame drift between stages):
            # |d theta_d| <= (max(|wlo|, |whi|) + 1/2) g_d; + 1/2 cell margin
            s_i, _ = _inst_steps(plan_doc, i)
            win = list(b.get("win") or [])[:3] + [0] * (3 - len(b.get("win") or []))
            for d in range(3):
                w = win[d]
                reach_cells = max(abs(int(w[0])), abs(int(w[1]))) if isinstance(w, (list, tuple)) else abs(int(w))
                r[d] += (reach_cells + 1.0) * s_i[d] if s_i[d] > 0 else 0.0
            continue
        return [math.inf] * 3
    return r


_TFX_CACHE = {}


def tile_face_overlap_extra(plan_doc, k):
    """Memoised _tile_face_overlap_extra (independent of the thresholds)."""
    import json as _json
    key = _json.dumps([plan_doc.get(x) for x in ("box", "data", "prep", "spectra", "rng")] +
                      [[{a: v for a, v in st.items() if a != "select"} for st in plan_doc.get("stages", ())], k],
                      sort_keys=True, default=str)
    hit = _TFX_CACHE.get(key)
    if hit is None:
        if len(_TFX_CACHE) > 8192:
            _TFX_CACHE.clear()
        hit = _tile_face_overlap_extra(plan_doc, k)
        _TFX_CACHE[key] = hit
    return hit


def _tile_face_overlap_extra(plan_doc, k):
    """Tile-face copies: rigorous upper bound on the EXTRA evaluations (copies beyond the first) of stage-k lattice points across
    the tile faces of stage 0, for 1 <= k < K - 1. Stage 0 is partitioned by the tile faces (rectangle boxes: f, fd and
    fdd faces; per-tile boxes: f faces, the fd / fdd cells are padded boxes of their own), but the children of every
    later stage are clipped to the global box (per-tile: in f), so a point within the children reach of a face can be
    evaluated by the tiles on both sides (each de-duplicates only its own survivors). The final stage is partitioned
    again (I5), so k = K - 1 has no tile-face copies (0 is returned).
    Bound: a tile's stage-k points lie in its slice widened by the children reach r (_children_reach_dims; the
    widened slices of one dimension are consecutive intervals), so for a point p the tiles holding it along a
    dimension are consecutive and copies(p) - 1 <= #'upper strips' containing p, the strip of a tile along d being
    its region cut to theta_d in [face - r_d, face + r_d] (map each tile but the lowest to the strip of the tile
    below it; lexicographically over the dimensions). Rectangle tiles are a Cartesian product of per-dimension
    slices, so the strip sums factorise; per-tile boxes sum their f strips over the cells of the f tile below the
    face. Counting: rect lattices <= floor(span / g) + 1 rows per closed interval; parity lattices the Voronoi bound
    vol(region (+) V) / (c_vol |det G|) + 1 per region (the +1 summed over the regions). inf where no bound exists."""
    import numpy as _np
    from . import twins_bank as _tb
    n_st = len(plan_doc["stages"])
    if k < 1 or k >= n_st - 1:
        return 0.0
    box = plan_doc["box"]
    per_tile = _tb.box_mode(box) == "per_tile"
    ivs = _tile_dim_intervals(plan_doc)
    g = [len(iv) for iv in ivs]
    if per_tile:
        g_f = _per_tile_cell_grid(plan_doc)[0][0]
        if g_f < 2:
            return 0.0
    elif g[0] * g[1] * g[2] < 2:
        return 0.0
    st = plan_doc["stages"][k]
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t = _tb.plan_tiles(plan_doc, [0])[0]
    try:
        bt = _tb.BankTile(st, box, t, seed=seed, **_tb.plan_bank_geom(plan_doc, k))
    except ValueError:
        return math.inf
    r = _children_reach_dims(plan_doc, k)
    lo, hi = _tb.box_bounds(box)
    pad = box.get("pad", "R2") == "R2"
    E = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
    M = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    pp = [bt.pad(E[d]) if pad else 0.0 for d in range(3)]
    pm = [bt.pad(M[d]) if pad else 0.0 for d in range(3)]
    gen = bt.gen
    eps = 4.0 * 2.220446049250313e-16
    if bt.kind in (0, 3):
        if any(gen[i][j] != 0.0 for i in range(3) for j in range(3) if i != j):
            return math.inf
        parity = False
        hh = [0.0, 0.0, 0.0]
    elif bt.kind in (1, 2):
        nd = 3 if bt.kind == 1 else 2
        G = _np.array([[gen[i][j] for j in range(nd)] for i in range(nd)])
        det = abs(float(_np.linalg.det(G)))
        if not det > 0:
            return math.inf
        parity = True
        hh = [0.0, 0.0, 0.0]
        for d in range(nd):
            row = sorted((abs(gen[d][j]) for j in range(nd)), reverse=True)
            hh[d] = row[0] + row[1] / 2 if nd == 3 else row[0]
        cvol = 4.0 if nd == 3 else 2.0
    else:
        return math.inf

    def active(d):
        return bt.active[d] if not parity else d < nd

    def clip(d, a, b):
        return max(a, lo[d] - pm[d]), min(b, hi[d] + pp[d])

    def rows(d, a, b, extra_rows=1.0):
        """lattice rows of dimension d in the closed interval [a, b] (rect lattices)"""
        if not active(d):
            return 1.0
        return math.floor(max(0.0, b - a) * (1 + 1e-12) / abs(gen[d][d]) * (1 + 1e-9)) + extra_rows

    def vspan(d, a, b):
        """Voronoi-padded span of dimension d (parity lattices)"""
        return (max(0.0, b - a) * (1 + 1e-12) + eps * (abs(a) + abs(b)) + 2.0 * hh[d]) if active(d) else 1.0

    if not per_tile:
        if not all(math.isfinite(r[d]) for d in range(3) if g[d] > 1):
            return math.inf
        wid = [[clip(d, a - r[d], b + r[d]) for a, b in ivs[d]] for d in range(3)]
        strips = [[clip(d, ivs[d][i][1] - r[d], ivs[d][i][1] + r[d]) for i in range(g[d] - 1)] for d in range(3)]
        tot = []
        for d in range(3):
            if g[d] < 2:
                continue
            others = [e for e in range(3) if e != d]
            if not parity:
                S = math.fsum(rows(d, a, b) for a, b in strips[d])
                W = 1.0
                for e in others:
                    W *= math.fsum(rows(e, a, b) for a, b in wid[e])
                tot.append(S * W * (1 + 1e-12))
            else:
                S = math.fsum(vspan(d, a, b) for a, b in strips[d])
                W = 1.0
                n_strips = float(g[d] - 1)
                for e in others:
                    W *= math.fsum(vspan(e, a, b) for a, b in wid[e])
                    n_strips *= g[e]
                tot.append(math.floor(S * W / (cvol * det) * (1 + 1e-9)) + n_strips)
        return float(math.fsum(tot))

    # per-tile boxes: f faces only; strips summed over the cells of the f tile below each interior f face
    if not math.isfinite(r[0]):
        return math.inf
    grid = _per_tile_cell_grid(plan_doc)
    gg, delta, off = grid
    nf = gg[0]
    nfd_all = ((_np.diff(_np.asarray(off, dtype=_np.int64)) // gg[2]) if off is not None
               else _np.full(nf, gg[1], dtype=_np.int64))
    wf = (hi[0] - lo[0]) / nf
    i0 = _np.arange(nf, dtype=float)
    fh_all = _np.where(i0 == nf - 1, hi[0], lo[0] + wf * (i0 + 1))
    # f strip rows below each f tile's upper face (f tiles 0 .. nf-2); vectorised
    sa = _np.maximum(fh_all - r[0], lo[0] - pm[0])
    sb = _np.minimum(fh_all + r[0], hi[0] + pp[0])
    if not parity:
        frows = (_np.floor(_np.maximum(sb - sa, 0.0) * (1 + 1e-12) / abs(gen[0][0]) * (1 + 1e-9)) + 1.0) if active(0) \
            else _np.ones(nf)
    else:
        fspan = _np.maximum(sb - sa, 0.0) * (1 + 1e-12) + eps * (_np.abs(sa) + _np.abs(sb)) + 2.0 * hh[0]
    has_up = i0 < nf - 1
    if box["fdd"]["rule"] != "braking":
        fe = _np.minimum(fh_all + delta, hi[0])
        if box["fd"]["rule"] == "age":
            dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(nf)
        else:
            dlo, dhi = _np.full(nf, lo[1]), _np.full(nf, hi[1])
        if box["fdd"]["rule"] == "age":
            tf = _tb.box_tau_fdd(box)
            ddlo, ddhi = _np.zeros(nf), box["fdd"]["k_hi"] * fe / (tf * tf)
        else:
            ddlo, ddhi = _np.full(nf, lo[2]), _np.full(nf, hi[2])
        nfd = nfd_all.astype(float)
        sfd = (dhi - dlo) / nfd * (1 + 1e-12) + eps * (_np.abs(dlo) + _np.abs(dhi)) + pp[1] + pm[1]
        sfdd = (ddhi - ddlo) / gg[2] * (1 + 1e-12) + eps * (_np.abs(ddlo) + _np.abs(ddhi)) + pp[2] + pm[2]
        ncell = nfd * gg[2]
        if not parity:
            c = _np.ones(nf)
            if active(1):
                c = c * (_np.floor(_np.maximum(sfd, 0.0) / abs(gen[1][1]) * (1 + 1e-9)) + 2.0)
            if active(2):
                c = c * (_np.floor(_np.maximum(sfdd, 0.0) / abs(gen[2][2]) * (1 + 1e-9)) + 2.0)
            v = frows * ncell * c
        else:
            vol = fspan * (sfd + 2 * hh[1] if active(1) else 1.0) * (sfdd + 2 * hh[2] if active(2) else 1.0)
            v = ncell * (_np.floor(vol / (cvol * det) * (1 + 1e-9)) + 1.0)
        return float(math.fsum(v[has_up].tolist()) * (1 + 1e-12))
    # braking: fdd ranges per fd cell; cell arrays in chunks of f tiles, each cell weighted by its f tile's strip
    n_cells = int(nfd_all.sum()) * gg[2]
    step = max(1, int((1 << 21) * nf // max(1, n_cells)))
    tot = []
    for a0 in range(0, nf - 1, step):
        b0 = min(nf - 1, a0 + step)
        if b0 <= a0:
            break
        fl, fh, dl, dh, ddl, ddh, _ = _per_tile_cell_arrays(plan_doc, (a0, b0), _grid=grid)
        fi = _np.repeat(_np.arange(a0, b0), nfd_all[a0:b0] * gg[2])
        sfd = (dh + pp[1]) - (dl - pm[1]) + eps * (_np.abs(dl) + _np.abs(dh) + pp[1] + pm[1])
        sfdd = (ddh + pp[2]) - (ddl - pm[2]) + eps * (_np.abs(ddl) + _np.abs(ddh) + pp[2] + pm[2])
        if not parity:
            c = _np.ones(len(fl))
            if active(1):
                c = c * (_np.floor(_np.maximum(sfd, 0.0) / abs(gen[1][1]) * (1 + 1e-9)) + 2.0)
            if active(2):
                c = c * (_np.floor(_np.maximum(sfdd, 0.0) / abs(gen[2][2]) * (1 + 1e-9)) + 2.0)
            tot.append(float(math.fsum((frows[fi] * c).tolist())))
        else:
            vol = fspan[fi] * (sfd + 2 * hh[1] if active(1) else 1.0) * (sfdd + 2 * hh[2] if active(2) else 1.0)
            tot.append(float(math.fsum((_np.floor(vol / (cvol * det) * (1 + 1e-9)) + 1.0).tolist())))
    return float(math.fsum(tot) * (1 + 1e-12))


_OVX_CACHE = {}
_OVX_CACHE = {}


def per_tile_cell_overlap_extra(plan_doc, k):
    """Memoised _per_tile_cell_overlap_extra (the bound does not depend on the thresholds)."""
    import json as _json
    key = _json.dumps([plan_doc.get(x) for x in ("box", "data", "prep", "spectra", "rng")] +
                      [[{a: v for a, v in st.items() if a != "select"} for st in plan_doc.get("stages", ())], k],
                      sort_keys=True, default=str)
    hit = _OVX_CACHE.get(key)
    if hit is None:
        if len(_OVX_CACHE) > 8192:
            _OVX_CACHE.clear()
        hit = _per_tile_cell_overlap_extra(plan_doc, k)
        _OVX_CACHE[key] = hit
    return hit


def _per_tile_cell_overlap_extra(plan_doc, k):
    """Per-tile cell copies: rigorous upper bound on the EXTRA evaluations (copies beyond the first) of stage-k (k >= 1) lattice
    points of a per-tile design with fd / fdd cells. Cells of one f tile overlap by the stage-k covering pads at their
    interior faces (each is a padded box of its own) and every cell evaluates its region; the run merge keeps the
    union of the final-stage copies, so the false-alarm terms must count every copy (up to 4 at corners).
    For a point p held by the cells C: copies(p) - 1 <= the number of 'upper strips' containing p, where each cell
    with an upper fd (fdd) neighbour has the strip {fd in [face - pad(-fd), face + pad(+fd)]} (resp. fdd) of its own
    region (map every cell of C that is not lowest in its fd column to the upper-fdd strip of the cell below it, and
    the lowest cell of every column but the lowest column to an upper-fd strip of a cell in the column below: an
    injection). So the sum over cells of the lattice points in their strips bounds the extra copies. Strip regions:
    f = the cell's children f extent (_cell_f_span), the other dimension = the cell's own range padded (the strip lies
    in the cell's region); counted with per_tile_cell_bound's per-region formulas. Overlaps across f tiles (children
    near f tile faces) are not counted here (as for every multi-tile design, see the MR). inf where no bound exists."""
    import numpy as _np
    from . import twins_bank as _tb
    if k < 1 or not per_tile_has_cells(plan_doc):
        return 0.0
    box = plan_doc["box"]
    st = plan_doc["stages"][k]
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t = _tb.plan_tiles(plan_doc, [0])[0]
    try:
        bt = _tb.BankTile(st, box, t, seed=seed, **_tb.plan_bank_geom(plan_doc, k))
        bt0 = _tb.BankTile(plan_doc["stages"][0], box, t, seed=seed, **_tb.plan_bank_geom(plan_doc, 0))
    except ValueError:
        return math.inf
    lo, hi = _tb.box_bounds(box)
    pad = box.get("pad", "R2") == "R2"
    E = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
    M = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    pp = [bt.pad(E[d]) if pad else 0.0 for d in range(3)]
    pm = [bt.pad(M[d]) if pad else 0.0 for d in range(3)]
    p0 = (bt0.pad(E[0]), bt0.pad(M[0])) if pad else (0.0, 0.0)
    gen = bt.gen
    if bt.kind in (0, 3):
        if any(gen[i][j] != 0.0 for i in range(3) for j in range(3) if i != j):
            return math.inf
        nd = 0
    elif bt.kind in (1, 2):
        nd = 3 if bt.kind == 1 else 2
        G = _np.array([[gen[i][j] for j in range(nd)] for i in range(nd)])
        det = abs(float(_np.linalg.det(G)))
        if not det > 0:
            return math.inf
        hh = []
        for d in range(nd):
            row = sorted((abs(gen[d][j]) for j in range(nd)), reverse=True)
            hh.append(row[0] + row[1] / 2 if nd == 3 else row[0])
    else:
        return math.inf

    def count(spans, strip_dim, mult=None):
        if mult is not None:   # strips per entry (O(f tiles) path): entries without strips contribute nothing
            keep = mult > 0
            if not keep.any():
                return 0.0
            spans = [sp[keep] for sp in spans]
            mult = mult[keep]
        else:
            mult = _np.ones(len(spans[0]))
        if bt.kind in (0, 3):
            # rect lattice rows at spacing |g_dd|: a closed interval of width w holds <= floor(w / g) + 1 of them (the
            # strip's interval [face - pad(-), face + pad(+)]); the other spans keep per_tile_cell_bound's + 2
            c = _np.ones(len(spans[0]))
            for d in range(3):
                if bt.active[d]:
                    c = c * (_np.floor(_np.maximum(spans[d], 0.0) / abs(gen[d][d]) * (1 + 1e-9))
                             + (1.0 if d == strip_dim else 2.0))
            return float(math.fsum((mult * c).tolist()) * (1 + 1e-12))
        vol = _np.ones(len(spans[0]))
        for d in range(nd):
            vol = vol * (_np.maximum(spans[d], 0.0) + 2 * hh[d])
        cvol = 4.0 if nd == 3 else 2.0
        return float(math.fsum((mult * (_np.floor(vol / (cvol * det) * (1 + 1e-9)) + 1.0)).tolist()))

    r = _children_f_reach_any(plan_doc, k)
    grid = _per_tile_cell_grid(plan_doc)
    g, delta, off = grid
    nf = g[0]
    nfd_all = ((_np.diff(_np.asarray(off, dtype=_np.int64)) // g[2]) if off is not None
               else _np.full(nf, g[1], dtype=_np.int64))
    eps = 4.0 * 2.220446049250313e-16
    if box["fdd"]["rule"] != "braking":
        # age / range fdd rules: the cells of an f tile are equal slices of its fd and fdd ranges, so every strip of
        # an f tile has the same spans up to float rounding (the per-strip bound is monotone in the spans): O(f tiles),
        # n_fd(i) - 1 upper-fd strips and n_fd(i) (n_fdd - 1) upper-fdd strips per fdd row / f tile
        i0 = _np.arange(nf, dtype=float)
        wf = (hi[0] - lo[0]) / nf
        fl = lo[0] + wf * i0
        fh = _np.where(i0 == nf - 1, hi[0], lo[0] + wf * (i0 + 1))
        fe = _np.minimum(fh + delta, hi[0])
        if box["fd"]["rule"] == "age":
            dlo, dhi = -fe / _tb.box_tau(box), _np.zeros(nf)
        else:
            dlo, dhi = _np.full(nf, lo[1]), _np.full(nf, hi[1])
        if box["fdd"]["rule"] == "age":
            tf = _tb.box_tau_fdd(box)
            ddlo, ddhi = _np.zeros(nf), box["fdd"]["k_hi"] * fe / (tf * tf)
        else:
            ddlo, ddhi = _np.full(nf, lo[2]), _np.full(nf, hi[2])
        nfd = nfd_all.astype(float)

        def wmax(a_, b_, n_):
            return (b_ - a_) / n_ * (1.0 + 1e-12) + eps * (_np.abs(a_) + _np.abs(b_))
        flo, fhi = _cell_f_span(fl, fh, lo, hi, pp, pm, r, p0)
        sf = _np.maximum(fhi - flo, 0.0) + eps * (_np.abs(flo) + _np.abs(fhi))
        sfd = wmax(dlo, dhi, nfd) + pp[1] + pm[1] + eps * (_np.abs(dlo) + _np.abs(dhi) + pp[1] + pm[1])
        sfdd = wmax(ddlo, ddhi, g[2]) + pp[2] + pm[2] + eps * (_np.abs(ddlo) + _np.abs(ddhi) + pp[2] + pm[2])
        w1 = (pp[1] + pm[1]) * (1 + 1e-12) + eps * (_np.abs(dlo) + _np.abs(dhi) + pp[1] + pm[1])
        w2 = (pp[2] + pm[2]) * (1 + 1e-12) + eps * (_np.abs(ddlo) + _np.abs(ddhi) + pp[2] + pm[2])
        n_up_fd = _np.maximum(nfd - 1.0, 0.0) * g[2]
        n_up_fdd = nfd * max(g[2] - 1, 0)
        return float(math.fsum([count([sf, w1, sfdd], 1, n_up_fd), count([sf, sfd, w2], 2, n_up_fdd)]))
    n_cells = int(nfd_all.sum()) * g[2]
    step = max(1, int((1 << 21) * nf // max(1, n_cells)))
    total = []
    for a in range(0, nf, step):
        b = min(nf, a + step)
        fl, fh, dl, dh, ddl, ddh, _ = _per_tile_cell_arrays(plan_doc, (a, b), _grid=grid)
        nfd = nfd_all[a:b]
        jj = _np.concatenate([_np.arange(n) for n in nfd]) if len(nfd) else _np.zeros(0)
        i_fd = _np.repeat(jj, g[2])
        n_fd = _np.repeat(_np.repeat(nfd, nfd), g[2])
        i_fdd = _np.tile(_np.arange(g[2]), int(nfd.sum()))
        flo, fhi = _cell_f_span(fl, fh, lo, hi, pp, pm, r, p0)
        sf = _np.maximum(fhi - flo, 0.0) + eps * (_np.abs(flo) + _np.abs(fhi))
        sfd = (dh + pp[1]) - (dl - pm[1]) + eps * (_np.abs(dl) + _np.abs(dh) + pp[1] + pm[1])
        sfdd = (ddh + pp[2]) - (ddl - pm[2]) + eps * (_np.abs(ddl) + _np.abs(ddh) + pp[2] + pm[2])
        up_fd = i_fd < n_fd - 1
        if up_fd.any():
            w = (pp[1] + pm[1]) * (1 + 1e-12) + eps * (_np.abs(dh) + pp[1] + pm[1])
            total.append(count([sf[up_fd], w[up_fd], sfdd[up_fd]], 1))
        up_fdd = i_fdd < g[2] - 1
        if up_fdd.any():
            w = (pp[2] + pm[2]) * (1 + 1e-12) + eps * (_np.abs(ddh) + pp[2] + pm[2])
            total.append(count([sf[up_fdd], sfd[up_fdd], w[up_fdd]], 2))
    return float(math.fsum(total))


def stage0_exact_count_tiles(plan_doc):
    """Sum over the plan's tiles (twins_bank.plan_tiles = vn_plan_tile) of the stage-0 bank twin's count
    (twins_bank.BankTile.count = vn_bank_count on the bank vn_bank_realise builds from the decoded geometry). The
    executor evaluates exactly these templates at stage 0 (exec.c: evaluated[0] = max(counted, vn_bank_count); counted
    == vn_bank_count on all 180 verification slices). O(tiles): reference for stage0_exact_count."""
    import hashlib
    import json as _json
    from . import twins_bank as _tb
    # memo (per-tile boxes count every tile; the planner certifies many candidates)
    # (all stages: the per-tile f pad of tiles.c is a max over every stage's bank; thresholds do not enter)
    key = hashlib.sha256(_json.dumps([plan_doc.get(k) for k in ("box", "data", "prep", "spectra", "rng")] +
                                     [{k: v for k, v in st.items() if k != "select"} for st in plan_doc["stages"]],
                                     sort_keys=True, default=str).encode()).hexdigest()
    if key not in _S0_TILES_CACHE:
        if len(_S0_TILES_CACHE) > 4096:
            _S0_TILES_CACHE.clear()
        _S0_TILES_CACHE[key] = int(sum(_stage0_tile_count(plan_doc, t) for t in _tb.plan_tiles(plan_doc)))
    return _S0_TILES_CACHE[key]


STAGE0_PARITY_EXACT = os.environ.get("VERNIER_STAGE0_PARITY_EXACT", "1") != "0"   # degenerate-box price-model switch
_S0_EXACT_CACHE = {}


def _stage0_exact_count_cached(plan_doc):
    """stage0_exact_count memoised on the plan fields it reads (planner searches price many candidates)."""
    import hashlib
    import json as _json
    key = hashlib.sha256(_json.dumps([plan_doc.get(k) for k in ("box", "data", "prep", "spectra", "rng")] +
                                     [{k: v for k, v in st.items() if k != "select"} for st in plan_doc["stages"]],
                                     sort_keys=True, default=str).encode()).hexdigest()
    if key not in _S0_EXACT_CACHE:
        if len(_S0_EXACT_CACHE) > 4096:
            _S0_EXACT_CACHE.clear()
        _S0_EXACT_CACHE[key] = stage0_exact_count(plan_doc)
    return _S0_EXACT_CACHE[key]


THIN_PAD_MIN = 2.0   # stage-0 pad factor (exact / continuum count) above which a box counts as thin


def stage0_continuum_count(plan_doc):
    """Continuum stage-0 template count of the price model (box volume / cell volume, no covering pad): the A3*
    volume count for A3* banks with mu, else the per-tile / rectangle continuum product (estimate_plan_units)."""
    box = plan_doc["box"]
    st = plan_doc["stages"][0]
    bank = st["bank"]
    T, L, N = float(st["T"]), float(st["L"]), int(st["N"])
    sp = {s["id"]: s for s in plan_doc["spectra"]}[st["spectra"]]
    P = int(sp["P"])
    f_bin_hz = 1.0 / (float(P) * float(sp["T_seg"]))
    tile_df = _tile_band_components(plan_doc)["tile_df"]
    if bank.get("lattice", bank["kind"]) == "a3star" and bank.get("mu"):
        return _a3star_bank_count(box, T, L, N, bank.get("metric") or ("coh" if N == 1 else "semi"), float(bank["mu"]),
                                  contraction=float(bank.get("contraction", 1.0) or 1.0),
                                  f_stride_q0=int(bank.get("f_stride_q0", 0) or 0), f_bin_hz=f_bin_hz,
                                  tile_df_hz=tile_df, orient=bank.get("orient", "100"))
    if box.get("rect_at_fmax") == "per_tile":
        w_, a_, c_ = box_tile_spans_np(box, tile_df)
        return float((_np_max(w_ * T * P, 1.0) * _np_max(a_ * T * L, 1.0) * _np_max(c_ * T * L * L / 6.0, 1.0)).sum())
    return (max(1.0, box_bandwidth(box) * T * P) * max(1.0, box_fd_span(box) * T * L)
            * max(1.0, box_fdd_span(box) * T * L * L / 6.0))


def stage0_pad_factor(plan_doc):
    """Executed stage-0 bank (exact twin count) / continuum count: 1.00-1.66 on the 9 standard budgets and the production
    picks, 7.5 on a kernel-benchmark box with fdd in [0, 1e-18], 3.4e10 with fdd = 0. 1.0 if a count is unavailable."""
    try:
        ex = float(_stage0_exact_count_cached(plan_doc))
        co = float(stage0_continuum_count(plan_doc))
    except Exception:  # noqa: BLE001
        return 1.0
    if not (math.isfinite(ex) and math.isfinite(co) and co > 0.0):
        return 1.0
    return max(1.0, ex / co)


def _stage0_pad_estimate(plan_doc):
    """Cheap closed-form pad estimate of an A3* stage-0 bank: sum over the f tiles of prod_i (span_i + e_i) over
    prod_i span_i, with e_i = 2 sqrt(mu (G^-1)_ii) the covering-ellipsoid extent along axis i (f, fd, fdd). inf for a
    zero-width range. Gate for stage0_pad_factor (exact counts are slow on curved braking boxes)."""
    import numpy as _np
    st = plan_doc["stages"][0]
    bank = st["bank"]
    N = int(st["N"])
    g00, g02, g11, g22 = _stage_metric_3x3(float(st["T"]), float(st["L"]), N, bank.get("metric") or ("coh" if N == 1 else "semi"))
    det = g00 * g22 - g02 * g02
    if not (det > 0.0 and g11 > 0.0):
        return math.inf
    mu = max(1e-9, float(bank.get("mu") or 0.3))
    e = (2.0 * math.sqrt(mu * g22 / det), 2.0 * math.sqrt(mu / g11), 2.0 * math.sqrt(mu * g00 / det))
    w, a, c = box_tile_spans_np(plan_doc["box"], _tile_band_components(plan_doc)["tile_df"])
    v = float(_np.sum(w * a * c))
    if not v > 0.0:
        return math.inf
    return float(_np.sum((w + e[0]) * (a + e[1]) * (c + e[2]))) / v


def _stage0_thin(plan_doc):
    """Thin box for the A3* stage-0 price model: the cheap pad estimate exceeds THIN_PAD_MIN and the exact pad factor
    confirms it (the exact count only runs on boxes the estimate flags)."""
    try:
        if not _stage0_pad_estimate(plan_doc) > THIN_PAD_MIN:
            return False
    except Exception:  # noqa: BLE001
        pass
    return stage0_pad_factor(plan_doc) > THIN_PAD_MIN


def box_is_degenerate(box, vol=None):
    """Degenerate box: a zero-width fd or fdd range, or a volume ratio at the 1e-12 floor of box_volume_ratio."""
    if vol is None:
        vol = box_volume_ratio(box)
    return box_fd_span(box) <= 0.0 or box_fdd_span(box) <= 0.0 or vol <= 1e-12 * (1.0 + 1e-9)


def degenerate_box_count_ratio(plan_doc, vol=None):
    """On a degenerate box (box_is_degenerate) the stage-0 template-count ratio of the realised plan: its
    exact stage-0 bank on its box over the same plan's bank on ATLAS_BOX (the box the atlas rows are priced on);
    None on other boxes or when a count fails."""
    box = plan_doc["box"]
    if not box_is_degenerate(box, vol):
        return None
    try:
        k_box = float(_stage0_exact_count_cached(plan_doc))
        k_ref = float(_stage0_exact_count_cached(dict(plan_doc, box=dict(ATLAS_BOX))))
    except Exception:  # noqa: BLE001
        return None
    if not (math.isfinite(k_box) and math.isfinite(k_ref) and k_ref > 0.0):
        return None
    return k_box / k_ref


def stage0_exact_count(plan_doc):
    """Exact stage-0 template count of the whole box (= stage0_exact_count_tiles, in O(1) tiles). The drift
    lattice is not anchored to the tile: its nodes O + gen (n + shift) are the same global lattice in every tile (O the
    box centre, shift drawn from the TILE_BOX stream), the region tests are made in that global index space, and the
    tiles partition it (shared faces: lower closed, upper open, the same float bound on both sides; box faces with the
    R2 pad only on the outer tiles). The sum over tiles is therefore the count of one tile spanning the whole box (no
    tile faces). Checked equal to the per-tile sum on 20 reference plans and to the C
    vn_bank_count sum in tests/unit/test_sb21_exact.py."""
    from . import twins_bank as _tb
    if _tb.box_mode(plan_doc["box"]) == "per_tile":
        # per-tile boxes: each tile (cell) has its own region: sum them (exact twin counts), or the vectorised rigorous bound
        # for large tilings (millions of fd cells)
        if _n_tiles_of(plan_doc) > PER_TILE_EXACT_MAX_TILES:
            b = per_tile_cell_bound(plan_doc, 0)
            if math.isfinite(b):
                return int(math.ceil(b))
        return stage0_exact_count_tiles(plan_doc)
    lo, hi = _tb.box_bounds(plan_doc["box"])
    t = {"id": 0}
    for d, key in enumerate(("f", "fd", "fdd")):
        t[key] = [lo[d], hi[d]]
        t[key + "_c"] = 0.5 * (lo[d] + hi[d])
    return int(_stage0_bank_tile(plan_doc, t).count())



# ---------------------------------------------------------------------------
# Restricted caps from survivor bounds: cap_markov terms
# ---------------------------------------------------------------------------
CAP_SIZE_SHARE = 0.05     # share of alpha reserved for the caps' Markov size terms (all capped stages together)
CAP_MAX = 1 << 62         # caps are int64 in the C decoder (plan.c opt_int)
SURV_BYTES = 224          # bytes per live survivor at a stage peak: stage arena (68) + A_surv copy (68) + select
#                           scratch (keep 1, index/tmp/sort 24, size/head/cid 24, union-find ~39); src/exec/exec.c
SURV_MARGIN = 2.0         # planning margin on E0 #surv per tile (measured stage-0 counts: 0.95-1.1 x E0)
SURV_FLOOR = 10000        # survivors always provisioned per tile (loud-signal clusters)


def _alpha_of(plan_doc, default=0.01):
    return float(plan_doc["stages"][-1]["select"].get("alpha", default))


def _guarded_tail(sel, stage=None):
    from . import twins_select as _ts
    if stage is not None and (stage.get("combine") or {}).get("stat", "2f") == "lmax2" and "x" in sel:
        from . import lmax_law as _lm
        return _lm.sf(_ts.guarded(float(sel["x"])), int(stage["N"]))
    if sel.get("kind") in ("chi2_tail", "fixed", "union_final") and "x" in sel and "dof" in sel:
        return _ts.chi2_sf(_ts.guarded(float(sel["x"])), int(sel["dof"]))
    return float(sel.get("q", 1.0))


def conform_caps(plan_doc, alpha=None, est=None):
    """Size the cap of every capped stage k from survivor_bounds,
    cap_k = ceil(E0 #surv_box_k / eps), eps = CAP_SIZE_SHARE alpha / #capped stages, so that the certificate's
    Markov terms P0(some tile overflows cap_k) <= E0 #surv_box_k / cap_k sum to <= CAP_SIZE_SHARE alpha.
    Overflow stays 'declare' (declared clusters are flagged candidates).

    FIX-PLAN B4: when a declaring cap would require need > CAP_MAX (int64, e.g. sc_bcc >= 1e21), omit 'cap' on
    that stage instead of refusing the plan as measured-only (plan.c already supports cap-less stages with an
    unbounded survivor buffer, loud VN_ENOMEM on OOM, and zero cap Markov FA term; survivor_ram_bytes accounts
    for the unbounded buffer so RAM constraints still fail closed). Iteratively recomputes eps across any
    remaining capped stages. Never lowers a remaining cap."""
    alpha = _alpha_of(plan_doc) if alpha is None else float(alpha)
    sb = survivor_bounds(plan_doc, est)
    capped = [st for st in plan_doc["stages"] if st["select"].get("cap")]
    meta = plan_doc.setdefault("meta", {})
    info = {"version": 2, "cap_size_share": CAP_SIZE_SHARE, "basis": [b["basis"] for b in sb]}
    if not capped:
        meta["planfix"] = info
        return {}
    out, dropped = {}, []
    active = [st for st in capped if st["select"]["cap"].get("overflow", "declare") == "declare"]
    while active:
        eps = CAP_SIZE_SHARE * alpha / len(active)
        too_big = [st for st in active if math.ceil(float(sb[int(st["k"])]["E_surv"]) / eps) > CAP_MAX]
        if not too_big:
            break
        for st in too_big:
            k = int(st["k"])
            cap = st["select"].pop("cap", None) or {}
            key = "per_tile" if "per_tile" in cap else "per_cluster"
            old = int(cap.get(key, 0))
            out[k] = (old, None, float(sb[k]["E_surv"]), sb[k]["basis"])
            dropped.append(k)
        active = [st for st in active if st not in too_big]
    if active:
        eps = CAP_SIZE_SHARE * alpha / len(active)
        info["cap_eps"] = eps
        for st in active:
            cap = st["select"]["cap"]
            k = int(st["k"])
            e_box = float(sb[k]["E_surv"])
            need = math.ceil(e_box / eps)
            key = "per_tile" if "per_tile" in cap else "per_cluster"
            old = int(cap.get(key, 0))
            cap[key] = int(max(old, need))
            out[k] = (old, cap[key], e_box, sb[k]["basis"])
    if dropped:
        info["caps_omitted"] = sorted(dropped)
    meta["planfix"] = info
    return out


def survivor_ram_bytes(plan_doc, est=None):
    """Peak survivor memory of one tile (planning quantity, not certified): SURV_BYTES x (SURV_MARGIN x max_k
    E0 #surv_tile_k + SURV_FLOOR) from the planner's expectation, plus the children batches (2^18 x 64 B, 8 threads).
    Beyond it a tile fails loudly with VN_ENOMEM (never a silent loss)."""
    est = est or estimate_plan_units(plan_doc)
    n_t = max(1, int(_tile_band_components(plan_doc)["n_tiles"]))
    e_tile = max(float(ps["expected_survivors"]) for ps in est["per_stage"]) / n_t
    return int(SURV_BYTES * (SURV_MARGIN * e_tile + SURV_FLOOR)) + 8 * (1 << 18) * 64


RESOLUTION_MIN = 0.1      # decoded / twin stage-0 (fd, fdd) rows below this: unresolved bank, rejected
#                           (measured: resolved designs >= 0.38, unresolved <= 4e-4)


# ---------------------------------------------------------------------------
# Family-specific translators (N1, N2, N3, N4 -> vernier-plan/1)
# ---------------------------------------------------------------------------

def n1_to_plan(rec, box=None, data_layout=None, alpha=0.01, price_set="paper-V2", objective="b_incl", budget=None, validate=True, rank_only=False):
    """Translate an N1 (AZF / HYBRID-FDMT / SHORT-INC) design record to vernier-plan/1."""
    B = box_bandwidth(box or REF_BOX)
    fam = rec.get("family", "LEAN-AZF-ZOOM")
    T0 = float(rec.get("T0") or (rec.get("N0", rec.get("N_s", 131072)) / B))
    Tr = float(rec.get("T_read") or T0)
    r_fin = float(rec.get("r_fin") or rec.get("r_zoom") or 1.0)
    if "AZF" in fam:
        r_fin = max(r_fin, 2.0)
        ladder = [(T0, T0), (r_fin * T0, r_fin * T0)]
        shape = "azf_zoom"
    else:
        M = max(1, int(round(Tr / T0)))
        ladder = [(T0, M * T0)]
        if M > 1:
            ladder.append((M * T0, M * T0))
        if r_fin > 1.01:
            ladder.append((r_fin * M * T0, r_fin * M * T0))
        shape = "fdmt_subcoh_zoom"
    meta_n1 = {"family": fam, "source": "N1_adapter"}
    if shape == "fdmt_subcoh_zoom":
        meta_n1["Js"] = 1
        meta_n1["dechirp_yc"] = float(0.5 * box_fd_span(_normalize_box(box or REF_BOX)) * T0 * T0)
    return build_plan_from_ladder(
        shape, ladder, Tr, box=box, data_layout=data_layout,
        alpha=alpha, price_set=price_set, objective=objective, budget=budget,
        meta=meta_n1, validate=validate, rank_only=rank_only,
    )


N2_ZOOM_P_Z = 4.0   # n2_design.build_and_eval: zoom_stage_spec(..., P_z=4.0)


def n2_cell_chain(spec):
    """Per-stage worst-case residual boxes (df_e, dfd_e, dfdd_e) of the N2 certifier, cells only (table-free port of
    the N2 family certifier's design evaluation (child / sub-coherent stage specs and the zoom stage spec); REF_BOX constants B = 1480 Hz, tau = 330 yr, k_hi = 5).  The last entry (kind 'zoom',
    r_zoom > 1) carries the zoom FFT bin d_f and the refinement ratios r_f, r_fd, r_fdd the certifier prices."""
    Bc = 1480.0
    tau = 330.0 * 365.25 * DAY
    fdmax, fddmax = 1500.0 / tau, 5.0 * 1500.0 / tau ** 2
    Ns = int(spec["Ns"]); h = Ns / Bc; mode = str(spec.get("mode", "IB_RAND"))
    L_tree = int(spec["L_tree"]); G_inc = int(spec.get("G_inc", 1)); L_fdd = int(spec.get("L_fdd", 1))
    M_tot = int(spec["M_tot"]); M_tree = 1 << L_tree; M_0 = G_inc * M_tree
    T_tot = M_tot * h
    delta_0 = 1.0 / ((1.0 if mode == "P2_DET" else 2.0) * h)
    o0 = (M_tot - M_0) // 2
    ts0 = [(o0 + j - 0.5 * (M_tot - 1)) * h for j in range(M_0)]
    t2_mean_0 = sum(t * t for t in ts0) / len(ts0)
    t_bar_0 = sum(ts0) / len(ts0)
    dfdd_p = (0.5 * fddmax / float(L_fdd)) if L_fdd > 1 else (0.5 * fddmax)
    dfd_p = 0.5 * delta_0 / max(h, (M_tree - 1) * G_inc * h) + fddmax * abs(t_bar_0)
    df_p = 0.5 * delta_0 + abs(t_bar_0) * dfd_p
    out = [dict(kind="stage0", df_e=df_p, dfd_e=dfd_p, dfdd_e=dfdd_p)]
    for st in spec.get("ss_stages", []):
        d_f = 1.0 / (float(st["gam"]) * h)
        r_f = max(1, int(math.floor((2.0 * df_p) / d_f)) + 2)
        r_fd, r_fdd = max(1, int(st["r_fd"])), max(1, int(st["r_fdd"]))
        df_p, dfd_p, dfdd_p = 0.5 * d_f, dfd_p / r_fd, dfdd_p / r_fdd
        out.append(dict(kind="ss_child", df_e=df_p, dfd_e=dfd_p, dfdd_e=dfdd_p, r_f=r_f, r_fd=r_fd, r_fdd=r_fdd))
    for st in spec.get("subcoh_stages", []):
        G_blk = int(st["G"]); P_f = float(st.get("P_f", 4.0)); use_xfft = bool(st.get("use_xfft", True))
        T_use = M_tot * h; h_blk = G_blk * h
        d1 = 1.0 / (P_f * h_blk)
        r_fd, Dfd1 = 1, 0.0
        if dfd_p > 0.0:
            t_ = min(2.0 * dfd_p, 1.0 / (P_f * h_blk * T_use), 0.45 / (h_blk ** 2))
            r_fd = max(1, int(math.ceil((2.0 * dfd_p) / t_))); Dfd1 = (2.0 * dfd_p) / float(r_fd)
        r_fdd, Dfdd1 = 1, 0.0
        if dfdd_p > 0.0:
            t_ = min(2.0 * dfdd_p, 4.0 / (P_f * h_blk * (T_use ** 2)), 0.45 / (h_blk ** 3))
            r_fdd = max(1, int(math.ceil((2.0 * dfdd_p) / t_))); Dfdd1 = (2.0 * dfdd_p) / float(r_fdd)
        r_f = int(math.floor((2.0 * df_p) / d1)) + 2
        df_e = 0.5 * d1
        if use_xfft and r_f > 4:
            Nx = 1 << int(math.ceil(math.log2(max(8.0, P_f * G_blk))))
            r_f = int(math.floor((2.0 * df_p) * Nx * h)) + 2
            df_e = 0.5 / (Nx * h)
        df_p, dfd_p, dfdd_p = df_e, 0.5 * Dfd1, 0.5 * Dfdd1
        out.append(dict(kind="subcoh", T=T_use, df_e=df_p, dfd_e=dfd_p, dfdd_e=dfdd_p, r_f=r_f, r_fd=r_fd, r_fdd=r_fdd))
    r_zoom = float(spec.get("r_zoom", 1.0))
    if r_zoom > 1.0:
        T_fin = r_zoom * T_tot
        df_sweep = 2.0 * df_p + dfd_p * T_fin + 0.5 * dfdd_p * max(T_fin ** 2, 2.0 * t2_mean_0)
        D_dec = max(1, int(math.floor(Bc / max(12.0 * df_sweep, 4.0 / T_fin))))
        M_dec = max(16, int(math.ceil(int(math.ceil(Bc * T_fin)) / float(D_dec))))
        N_fft = 1 << int(math.ceil(math.log2(max(16.0, N2_ZOOM_P_Z * M_dec))))
        d_f = Bc / (D_dec * N_fft)
        r_f = int(math.floor((2.0 * df_p) / d_f)) + 2
        r_fd = max(1, int(math.ceil((2.0 * dfd_p) / min(2.0 * dfd_p, 0.35 / T_fin ** 2)))) if dfd_p > 0 else 1
        r_fdd = max(1, int(math.ceil((2.0 * dfdd_p) / min(2.0 * dfdd_p, 0.35 / T_fin ** 3)))) if dfdd_p > 0 else 1
        out.append(dict(kind="zoom", T=T_fin, d_f=d_f, df_e=0.5 * d_f, dfd_e=dfd_p / r_fd, dfdd_e=dfdd_p / r_fdd,
                        r_f=r_f, r_fd=r_fd, r_fdd=r_fdd))
    return out


def coherent_cell_worst_retained(a_f, a_fd, a_fdd, n_grid=8):
    """Zoom-cell law helper: worst-case retained fraction of a rectangular (f, fd, fdd) node grid for a coherent N = 1
    stage of length T (uniform weight, centred), steps in reduced units a_f = s_f T, a_fd = s_fd T^2,
    a_fdd = s_fdd T^3 (0 = unresolved, offset 0).  R(d) = |<exp(2 pi i (d_f t + d_fd t^2 / 2 + d_fdd t^3 / 6))>|^2,
    t / T uniform on [-1/2, 1/2]; a source keeps the best of its 4 x 4 x 4 surrounding nodes; the minimum over source
    offsets (grid n_grid^3 + two refinements) is the deep hole.  P = 2 plan.c default cell (0.5, 3.873, 18.330): 0.670
    (noise-free executor runs: 0.666-0.672); numerical, not a rigorous bound."""
    import itertools
    import numpy as np
    x, w = np.polynomial.legendre.leggauss(64)
    t, w = 0.5 * x, 0.5 * w
    a = np.array([a_f, a_fd, a_fdd], float)
    nb = np.array(list(itertools.product(range(-1, 3), repeat=3)), float) * (a > 0)
    nb = np.unique(nb, axis=0)

    def worst_of(U):                                   # U: (n, 3) offsets in steps -> retained per offset
        d = (U[:, None, :] - nb[None, :, :]) * a       # (n, m, 3)
        ph = 2 * np.pi * (d[..., 0:1] * t + 0.5 * d[..., 1:2] * t ** 2 + d[..., 2:3] * t ** 3 / 6.0)
        return (np.abs((np.exp(1j * ph) * w).sum(-1)) ** 2).max(1)

    g = (np.arange(n_grid) + 0.0) / n_grid
    U = np.array(list(itertools.product(g, g, g)))
    r = worst_of(U)
    best_u, best_r, h = U[np.argmin(r)], float(r.min()), 1.0 / n_grid
    for _ in range(2):
        loc = np.linspace(-h, h, 9)
        U = best_u + np.array(list(itertools.product(loc, loc, loc)))
        r = worst_of(U)
        if float(r.min()) < best_r:
            best_u, best_r = U[np.argmin(r)], float(r.min())
        h /= 4.0
    return best_r


def _zoom_cell_P(cell, T):
    """Smallest power of 2 P (<= 64) with zoom bin 1 / (P T) <= cell['d_f']."""
    P = 1
    while 1.0 / (P * float(T)) > float(cell["d_f"]) * (1.0 + 1e-12) and P < 64:
        P *= 2
    return P


def n2_zoom_cell(spec):
    """Final zoom cell at least as fine as the N2 certifier's (n2_cell_chain): {"d_f", "step_fd" = 2 dfd_e,
    "step_fdd" = 2 dfdd_e, "cert": zoom entry}; None without a zoom stage.  The zoom evaluates f at its nearest FFT
    bin, so build_plan_from_ladder sets the provider P with 1 / (P T) <= d_f and the bank f step 1 / (P T)."""
    z = n2_cell_chain(spec)[-1]
    if z["kind"] != "zoom":
        return None
    return {"d_f": z["d_f"], "step_fd": 2.0 * z["dfd_e"], "step_fdd": 2.0 * z["dfdd_e"], "cert": z}


def n2_to_plan(spec, box=None, data_layout=None, alpha=0.01, price_set="paper-V2", objective="b_incl", budget=None, validate=True, rank_only=False, price_rows_doc=None, zoom_cell=None):
    """Translate an N2 (FDMT/CS-FDMT-SS-SUBCOH-xFFT-ZOOM) spec dict to vernier-plan/1.
    When spec['Js'] > 1, emit coarse = sc_a with cols.fd = Js, sc_R = 0 and stage-0 combine
    variant cs_fdmt so stage-0/1 intra-segment chirp matches the N2 certificate's yc_design = 0.5 fd_span h^2 / Js.
    zoom_cell: None = legacy final zoom cell (plan.c coherent default, P = 2, per-dimension mismatch 0.206 --
    coarser than the certifier's zoom cell); "certifier" = n2_zoom_cell(spec) (P_z = 4 bins or finer, steps 2 dfd_e,
    2 dfdd_e, window over the parent's whole cell); or an explicit final_zoom_cell dict.  "certifier" is opt-in: the
    executed parent (COH_SEGCOMB) cell is itself much coarser than the certifier's subcoh cell, so the window grows
    (n2-cert-020: 225 -> 145,899 children per survivor, zoom_sample units 2.9e11 -> 1.0e13).  The atlas rows keep the
    legacy cell and are re-certified with it instead (zoom a2 <= 0.60)."""
    bx = _normalize_box(box or REF_BOX)
    B = box_bandwidth(bx)
    h = float(spec["Ns"]) / B
    Js = max(1, int(spec.get("Js", 1)))
    yc_design = 0.5 * box_fd_span(bx) * h * h / float(Js)
    M0 = int(spec.get("G_inc", 1)) * (1 << int(spec["L_tree"]))
    Mt = int(spec["M_tot"])
    Tr = Mt * h
    ladder = [(h, M0 * h)]
    p_list = [float(spec.get("p0", 1e-3))]
    xf_list = [None]
    for ss in spec.get("ss_stages", []):
        ms = int(ss["M"])
        if ms >= M0:
            ladder.append((h, ms * h))
            p_list.append(float(ss["p"]) if ss.get("p") is not None else 1e-4)
            xf_list.append(None)
    for sc in spec.get("subcoh_stages", []):
        g = int(sc["G"])
        ladder.append((g * h, Mt * h))
        p_list.append(float(sc["p"]) if sc.get("p") is not None else 1e-12)
        xf_flag = sc.get("use_xfft") if "use_xfft" in sc else sc.get("xf")
        xf_list.append(None if xf_flag is None else bool(xf_flag))
    rz = float(spec.get("r_zoom", 1.0))
    zcell = None
    if rz > 1.01:
        ladder.append((rz * Tr, rz * Tr))
        xf_list.append(None)
        if zoom_cell == "certifier":
            zcell = n2_zoom_cell(spec)
        elif isinstance(zoom_cell, dict):
            zcell = zoom_cell
    pdoc = build_plan_from_ladder(
        "fdmt_subcoh_zoom", ladder, Tr, box=box, data_layout=data_layout,
        alpha=alpha, price_set=price_set, objective=objective, budget=budget,
        p_stages=p_list, xf_stages=xf_list, price_rows_doc=price_rows_doc, G_inc=int(spec.get("G_inc", 1)), L_tree=int(spec["L_tree"]),
        coarse_cols_fd=(Js if Js > 1 else None),
        sc_R=(0 if Js > 1 else 2),
        meta={"family": "N2", "source": "N2_adapter", "Ns": int(spec["Ns"]), "M_tot": Mt,
              "Js": Js, "dechirp_yc": float(yc_design),
              # 2-dof antenna: spec['ab'] (N2 family law with dominant-response stages 0/1) -> coarse antenna 'ab'
              **({"antenna_ab": dict(spec["ab"])} if spec.get("ab") else {}),
              **({"zoom_cell": "certifier"} if zcell is not None else {})},
        validate=validate, rank_only=rank_only, final_zoom_cell=zcell,
    )
    return pdoc


def _int_divisors(n):
    n = max(1, int(n))
    out = []
    for d in range(1, int(math.isqrt(n)) + 1):
        if n % d == 0:
            out.append(d)
            if d * d != n:
                out.append(n // d)
    return sorted(out)


def n3_to_plan(params, box=None, data_layout=None, alpha=0.01, price_set="paper-V2", objective="b_incl", budget=None, validate=True, rank_only=False, price_rows_doc=None):
    """Translate an N3 MTF parameter dict to vernier-plan/1 (faithful to opt_mtf.py fex/st/M_s)."""
    B = box_bandwidth(box or REF_BOX)
    h0 = float(int(params["r0"]) * (1 << int(params["m0"]))) / B
    M0 = int(params["G_inc"]) * (1 << int(params["L_tree"]))
    T0_span = M0 * h0
    T_d = float(params["T_d"]) * DAY
    Tr = min(YEAR, max(T0_span, T_d))
    nseg = int(params.get("nseg", 4096))
    hF = T_d / max(1, nseg)
    ladder = [(h0, T0_span)]
    p_list = [float(params.get("p0", 1e-6))]
    xf_list = [None]

    # Match opt_mtf.py: fex Mf interpolates between M0 and M_max_fft = floor(Tr / h0), deduplicated
    M_max_fft = int(math.floor(Tr / h0 + 1e-9))
    prev_M = M0
    for fx in sorted(params.get("fex", []), key=lambda q: float(q.get("Mf", 1.0))):
        Mi = int(round(M0 + float(fx.get("Mf", 1.0)) * max(0, M_max_fft - M0)))
        if Mi <= prev_M or Mi > M_max_fft:
            continue
        ladder.append((h0, min(Tr, Mi * h0)))
        p_list.append(float(fx.get("p", 1e-8)))
        xf_list.append(None)
        prev_M = Mi

    # Match opt_mtf.py: sort sf ascending & Gf descending, snap nk to multiples of nseg//16 and G to divisors of nk
    st_list = params.get("st", [])
    if st_list and not params.get("pure_ss", False):
        sfs = sorted([min(1.0, max(0.15, float(x.get("sf", 1.0)))) for x in st_list[:-1]]) + [1.0]
        Gfs = sorted([min(1.0, max(1e-4, float(x.get("Gf", 0.01)))) for x in st_list[:-1]], reverse=True) + [0.0]
        prev_nk = 0
        for idx, (st, sf, Gf) in enumerate(zip(st_list, sfs, Gfs)):
            is_last = (idx == len(st_list) - 1)
            if is_last:
                nk, G_k = nseg, 1
            else:
                step = max(2, nseg // 16)
                nk = max(step, min(nseg, int(round(sf * nseg / step)) * step))
                if (nseg - nk) % 2 != 0:
                    nk = min(nseg, nk + 1)
                nk = max(nk, prev_nk)
                divs = _int_divisors(nk)
                Gr = max(2, min(nk, int(round(nk * Gf))))
                G_k = min(divs, key=lambda d: abs(math.log(max(1, d) / float(Gr))))
                if G_k == 1:
                    G_k = 2 if 2 in divs else divs[min(1, len(divs) - 1)]
            L_k = min(Tr, max(T0_span, nk * hF))
            T_k = L_k / float(G_k)
            ladder.append((T_k, L_k))
            p_list.append(float(st.get("p", 1e-9)) if st.get("p") is not None else 1e-12)
            xf_flag = st.get("xf")
            xf_list.append(None if xf_flag is None else bool(xf_flag))
            prev_nk = nk
    # Ensure final coherent stage
    if ladder[-1][0] < ladder[-1][1] * 0.99 and not params.get("pure_ss", False):
        ladder.append((Tr, Tr))
        xf_list.append(None)
    tree_ms = max(0, min(3, int(params.get("M_s", 0))))
    p_coarse = _snap_P(min(16, 2 * max(1, int(params.get("S_sub", 1)))))
    p_fine = _snap_P(min(64, max(4, int(params.get("Ps", 4)))))
    pdoc = build_plan_from_ladder(
        "mtf", ladder, Tr, box=box, data_layout=data_layout,
        alpha=alpha, price_set=price_set, objective=objective, budget=budget,
        p_stages=p_list, xf_stages=xf_list, price_rows_doc=price_rows_doc, P_spec=p_coarse, P_fine_spec=p_fine,
        G_inc=int(params["G_inc"]), L_tree=int(params["L_tree"]),
        tree_Ms=tree_ms, T_fine_target=hF,
        meta={"family": "N3:MTF", "source": "N3_adapter", "m0": int(params["m0"]), "r0": int(params["r0"]),
              **({"dechirp_yc": float(params["yc"])} if params.get("yc") else {})},
        validate=False, rank_only=rank_only,
    )
    if mtf_geom_mode() == "family":
        # family geometry: the SC stages follow the family design stage by stage (blocks, progressive spans, steps, thresholds);
        # _clean_ladder's non-decreasing L had stretched every SC stage after the full-span fex stage to the whole read
        # window. Windows, final threshold and caps are re-conformed below; the depth is the executed-geometry certificate.
        from . import mtf_fidelity as _mf
        ch = _mf.conform_family_geometry(pdoc, params)
        if ch and ch.get("applied"):
            conform_plan(pdoc, alpha=alpha, size_final=True, rank_only=rank_only)
    if mtf_s0_mode() != "native":
        from . import mtf_fidelity as _mf
        if _mf.conform_stage0(pdoc, params, mtf_s0_mode()):
            conform_plan(pdoc, alpha=alpha, size_final=True, rank_only=rank_only)
    # De-chirp cell: the N3 design de-chirps every incoherent segment h0 within a drift cell of width
    # Dc = 2 yc / h0^2 (yc = Dc h0^2 / 2: residual intra-segment drift in bins, label "Dc*h0^2/2"); the translation
    # dropped it, so a source at the tile's fd edge smeared over ~fd_span h0^2 / 2 bins (g1e14: ~20) and was lost at
    # stage 0 (noise-free trace: 8 % of the centre statistic). Tile in fd with cells <= Dc, de-chirped at the centre.
    if conform_dechirp_cell(pdoc, yc=params.get("yc")):
        conform_plan(pdoc, alpha=alpha, rank_only=rank_only)
    apply_strip_shift(pdoc, params)
    per_tile_fallback(pdoc)              # anchored designs keep the rectangle
    if validate and not rank_only:
        _plan.validate(pdoc)
    return pdoc


def apply_strip_shift(pdoc, params):
    """An N3 atlas row certified with the random strip offset (params.strip_shift, certificate averaged
    over Brady residues, cert_n3_joint mode avg) runs its INCOH_TREE stage-0 bank with shift "strip" (bank.c: fd shift
    uniform on [0, M_tree - 1)); without the flag the plan is unchanged (bit-identical)."""
    if not (isinstance(params, dict) and params.get("strip_shift")):
        return pdoc
    st0 = pdoc["stages"][0]
    if st0["combine"]["kind"] == "INCOH_TREE" and st0["bank"]["kind"] in ("fftgrid", "rect_fmean"):
        st0["bank"]["shift"] = "strip"
    return pdoc


def n4_to_plan(params, box=None, data_layout=None, alpha=0.01, price_set="paper-M2", objective="b_incl", budget=None, validate=True, rank_only=False):
    """Translate an N4 SC-BCC parameter dict to vernier-plan/1 (faithful to scbcc.py h_ss_d / k0_ss / shared_ss)."""
    Tp = float(params["Tp_d"]) * DAY
    nseg = int(params["nseg"])
    Ts = Tp / float(max(1, nseg))
    st_list = params["stages"]
    g0 = max(1, int(st_list[0]["G"]))
    k0_ss = -1 if g0 == 1 else int(params.get("k0_ss", 0))
    shared_ss = False if g0 == 1 else bool(params.get("shared_ss", False))
    h_ss = None
    if k0_ss >= 0 and not shared_ss and params.get("h_ss_d") is not None:
        h_ss = float(params["h_ss_d"]) * DAY
        gmax_ss = max(max(1, int(st_list[j]["G"])) for j in range(min(k0_ss + 1, len(st_list))))
        if gmax_ss * h_ss > Tp * (1.0 + 1e-9):
            h_ss = Tp / float(gmax_ss)
    elif k0_ss >= 0:
        m0 = max(1, int(st_list[0].get("m", 1)))
        h_ss = float(m0) * Ts

    ladder = []
    p_list = []
    mu_list = []
    for idx, st in enumerate(st_list):
        G = max(1, int(st["G"]))
        if idx <= k0_ss and not shared_ss and h_ss is not None:
            T_k = h_ss
            L_k = min(Tp, float(G) * h_ss)
        else:
            m = max(1, int(st.get("m", max(1, nseg // G))))
            L_k = min(Tp, float(G * m) * Ts)
            T_k = L_k / float(G)
        ladder.append((T_k, L_k))
        p_list.append(float(st["p"]) if st.get("p") is not None else 1e-12)
        mu_list.append(float(st.get("mu", 0.25)))
    return build_plan_from_ladder(
        "sc_bcc", ladder, Tp, box=box, data_layout=data_layout,
        alpha=alpha, price_set=price_set, objective=objective, budget=budget,
        p_stages=p_list, mu_stages=mu_list, T_fine_target=Ts, k0_ss=k0_ss,
        meta={"family": "N4:SC-BCC", "source": "N4_adapter", "Tp_d": float(params["Tp_d"]), "nseg": nseg},
        validate=validate, rank_only=rank_only,
    )


# ---------------------------------------------------------------------------
# Peak RAM estimator and analytical unit-count estimator (for any plan)
# ---------------------------------------------------------------------------

def estimate_ram_bytes(plan_doc):
    """Estimate peak arena RAM/VRAM bytes on one tile for a vernier-plan/1 document.

    Includes the exact Doppler/spin-down halo bandwidth (`src/exec/tiles.c`) and the full band-series
    storage layout (`include/vernier.h`: unmerged 16 B/samp/det incl. weights; merged 28 B/samp).
    """
    tc = _tile_band_components(plan_doc)
    prep = plan_doc["prep"]
    read_bw = tc["read_bw"]
    fs = read_bw * float(prep["fs_over_band"])
    T_read = float(plan_doc["data"]["T_read"])
    n_det = len(plan_doc["data"]["detectors"])
    merge = bool(prep.get("merge_detectors", True))

    # Band series on one tile: unmerged [n_det][1](re,im) + [n_det][2](weight) = 16*n_det B/samp;
    # merged [1][2](re,im) + [3](weight) = 28 B/samp.
    bs_bps = 28.0 if merge else (16.0 * n_det)
    series_bytes = int(math.ceil(bs_bps * fs * T_read))

    # Peak spectra buffer across non-lazy providers (over full tile read_bw)
    s0k_stage = {}   # provider id -> (active segments, q0) of an s0k stage reading it (code copy)
    for st in plan_doc.get("stages", []):
        q0_s = _impls.s0k_stage_q0(st)
        if q0_s:
            s0k_stage[st["spectra"]] = (int(st["N"]), q0_s)
    spec_bytes = 0
    for sp in plan_doc["spectra"]:
        if sp.get("lazy", False):
            continue
        T_seg = float(sp["T_seg"])
        n_seg = int(sp["segments"].get("count", len(sp["segments"].get("list", [1]))))
        P = int(sp["P"])
        cols = sp.get("cols", {})
        n_cols = int(cols.get("fd", 1)) * int(cols.get("fdd", 1))
        n_bins = int(math.ceil(read_bw * T_seg * P)) + 2 * int(sp.get("pad_bins", 0))
        if sp["emit"] == "power":
            bpe = 2 if sp.get("storage") == "f16c" else 4
            buf = n_seg * n_cols * n_bins * bpe
            if sp.get("id") in s0k_stage:
                n_act, q0 = s0k_stage[sp["id"]]
                buf += s0k_code_bytes(min(n_act, n_seg), n_cols, n_bins, q0)
        else:
            # complex Fa, Fb interleaved: 16 bytes per bin x n_det (or 1 merged pseudo-detector)
            buf = (1 if merge else n_det) * n_seg * n_cols * n_bins * 16
        spec_bytes = max(spec_bytes, int(buf))

    # Survivor buffers (from the expected survivors per tile with a margin, not from the cap)
    surv_bytes = survivor_ram_bytes(plan_doc)
    return series_bytes + spec_bytes + surv_bytes


# fd column spacing y / T_seg^2 of fstat_seg providers. A source between two columns keeps a quadratic phase error
# pi dfd t^2 over the segment: mean power loss (pi y)^2 / 2160, worst (pi y / 2)^2 / 180. Fine (complex,
# coherently recombined) 2.7 -> 1.0: at 2.7 the N4 final coherent stage kept 0.937 (8 noise-free sources, g1e18) vs
# the certificate's 0.968 (mu 0.032, sigma_e 0.056), at 1.0 0.96. Coarse (power, stage 0) 2.0: within the model.
# Long fine segments (sc_bcc, coherent_prefix: 1.6-11 d, certified with sigma_e 0.04-0.08 from the design's own fd grid)
# use 1.0; the short-segment shapes (fdmt, mtf, h: <= 3 h, own certificates) keep 2.7.
FD_COL_SPACING = {"fine": 2.7, "fine_long": 1.0, "coarse_bcc": 2.0}
LONG_FINE_SHAPES = ("sc_bcc", "coherent_prefix")


def _fine_col_spacing(shape):
    return FD_COL_SPACING["fine_long"] if canonical_shape(shape or "") in LONG_FINE_SHAPES else FD_COL_SPACING["fine"]


def _plan_shape(plan_doc):
    meta = plan_doc.get("meta") or {}
    sh = meta.get("shape")
    if not sh:
        fam = str(meta.get("family", ""))
        if "SC-BCC" in fam or any(st.get("combine", {}).get("variant") == "bcc" for st in plan_doc.get("stages", [])):
            sh = "sc_bcc"
        elif "coherent_prefix" in fam or fam.startswith("C"):
            sh = "coherent_prefix"
    return sh


def _exec_res_col_mult(plan_doc, sp):
    """fd-column multiplier of a managed provider from the plan's exec_res (planner_execres: coarse 'cc',
    fine 'cf'; meta.exec_res is a dict or its repr). 1 when absent."""
    er = (plan_doc.get("meta") or {}).get("exec_res")
    if not er:
        return 1
    if isinstance(er, str):
        import ast
        try:
            er = ast.literal_eval(er)
        except (ValueError, SyntaxError):
            return 1
    key = "cf" if (sp.get("id") == "fine" and sp.get("emit") == "complex") else "cc"
    m = int(er.get(key, 1) or 1)
    if m < 1:
        raise ValueError(f"exec_res {key} must be >= 1, got {m}")
    return m


def _managed_col_spacing(plan_doc, sp, bcc_ids=None):
    """Column spacing y of a provider whose fd columns follow the translation rules (None for label-specified ones).
    The exec_res column multiplier (cc / cf) divides the rule spacing, so conform_columns keeps an
    exec_res plan's finer columns on derived tile / sub-box plans (injection geometry) instead of resetting them to
    cc = 1 (the plans were built with cc x the rule count; a 'cc 2 -> 1' change sets exec_res cc = 1)."""
    if sp.get("kind") != "fstat_seg":
        return None
    y = _managed_col_spacing_rule(plan_doc, sp, bcc_ids)
    if y is not None:
        y = y / _exec_res_col_mult(plan_doc, sp)
    return y


def _managed_col_spacing_rule(plan_doc, sp, bcc_ids=None):
    if bcc_ids is None:
        bcc_ids = {st.get("spectra") for st in plan_doc.get("stages", [])
                   if st.get("combine", {}).get("kind") == "INCOH_DIRECT" and st.get("combine", {}).get("variant") == "bcc"}
    if sp.get("id") == "fine" and sp.get("emit") == "complex":
        return _fine_col_spacing(_plan_shape(plan_doc))
    if sp.get("id") in bcc_ids and sp.get("emit", "power") == "power":
        return FD_COL_SPACING["coarse_bcc"]
    return None


def _col_need(sp, y, tile_dfd, tile_dfdd):
    """fd columns for spacing y / T^2 over the tile's fd width widened by the fdd drift of the provider's segments
    (spectra.c fill_columns: +- max|fdd - fdd_c| max|t_mid|; max|t_mid| <= count T_seg / 2)."""
    T = float(sp["T_seg"])
    tmax = 0.5 * float(sp.get("segments", {}).get("count", 1)) * T
    width = float(tile_dfd) + float(tile_dfdd) * tmax
    need = max(1, int(math.ceil(width * T * T / y * (1.0 - 1e-12))))
    if need == 1 and tile_dfdd * tmax * T * T > 0.5 * y:
        need = 2          # one column is never widened (C): use two so the fdd drift is covered
    return need


def conform_columns(plan_doc, exact=False):
    """Size fstat_seg cols.fd so the columns keep the spacing of the translation rules over the tile's
    ACTUAL fd width plus the fdd drift (fill_columns widens the column range by max|fdd - fdd_c| max|t_mid|): the
    fine complex provider of segment-combination ladders (_fine_col_spacing), the coarse power provider of an sc_bcc
    (INCOH_DIRECT bcc) stage 0 2.0 / T^2. Plans translated before the fix (and the prebuilt atlas plans) carry
    64 / 4096-per-box clamps divided by the fd tiles: 1-2 fine columns per tile for N4's 1.6-2.3-d segments.
    Label-specified column counts (mtf J_s, h Lz, ss_chain) are not touched. exact=False only raises counts.
    Returns [(spectra id, old, new)]."""
    tc = _tile_band_components(plan_doc)
    cell = float(tc["tile_dfd"]) if tc["tile_dfd"] > 0.0 else float(tc["fd_s"])
    if not cell > 0.0:
        return []
    out = []
    for sp in plan_doc.get("spectra", []):
        y = _managed_col_spacing(plan_doc, sp)
        if y is None:
            continue
        need = _col_need(sp, y, cell, float(tc.get("tile_dfdd", 0.0) or 0.0))
        old = int((sp.get("cols") or {}).get("fd", 1))
        if need > old or (exact and need != old):
            out.append((sp["id"], old, need))
            sp.setdefault("cols", {"fd": 1, "fdd": 1})["fd"] = need   # coherent_prefix plans may omit cols
    return out


# Candidate fd / fdd splits for plans the first-fit loop cannot fit (e.g.
# D >= 124 sc_bcc / coherent_prefix designs need > 256 fd cells); each candidate gets the widest df that fits.
TILE_SEARCH_N_FD = (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096)
TILE_SEARCH_N_FDD = (1, 2, 4, 8, 16, 32, 64)


def _tiling_cost_s(plan_doc, cost_table=None):
    """Predicted single-core wall-clock seconds of a fitted plan, used to rank tilings. With a wall-clock rows table the
    per-tile fixed cost and stage-0 working-set factor are in price_rows.plan_cost; scalar /
    probe-only tables get the same calibrated terms here."""
    from . import price_rows as _pr
    tab = cost_table
    if tab is None:
        try:   # the plan's price set when it is a resolvable table, else the paper-M2 default (ranking only)
            tab = _prices.resolve_table(((plan_doc.get("cost") or {}).get("price_set")) or "paper-M2")
        except Exception:  # noqa: BLE001
            tab = _prices.resolve_table("paper-M2")
    wc = _prices.plan_wall_cost(plan_doc, tab, objective="core_s", pick_variants=False, best_exact=True)
    s = float(wc["core_s_raw"])
    if not wc.get("price_rows"):
        tc = _tile_band_components(plan_doc)
        s += _pr.TILE_FIXED_A_S * float(tc["n_tiles"])
        tw = _pr.tile_working_set(plan_doc, tc=tc)
        if tw is not None and tw["mult"] != 1.0:
            est = wc.get("est") or {}
            st0_u = ((est.get("per_stage") or [{}])[0]).get("units") or {}
            st0_s = 0.0
            if _prices.table_has_kernels(tab):
                kidx, _ = _prices.kernels_index(tab, threads=1, device=None)
                for g in _prices._fast_kernel_calls(plan_doc, est, tc, _prices.table_device(tab)):
                    if g.get("stage") == 0 and g.get("kernel") == "INCOH_DIRECT":
                        ns, unit, _ = _prices._lookup_kernel_ns(kidx, g, scalar_table=tab)
                        if ns is not None and unit:
                            st0_s += float(g["units"].get(unit, 0.0)) * float(ns) * 1e-9
            else:
                b_per_ns = _prices.table_b_per_ns(tab)
                u_tab = tab.get("units") or {}
                st0_b = sum(float(n) * float((u_tab.get(u) or {}).get("b", 0.0)) for u, n in st0_u.items())
                st0_s = st0_b / (b_per_ns * 1e9) if b_per_ns > 0.0 else 0.0
            s += st0_s * (tw["mult"] - 1.0)
    return s


def _l3_target_df(plan_doc, min_df, max_df):
    """Optional L3-resident tile df targeting W_act <= 0.5 * L3_eff when max_df spills toward L3/DRAM."""
    from . import price_rows as _pr
    stages = plan_doc.get("stages") or []
    if not stages or (stages[0].get("combine") or {}).get("kind") != "INCOH_DIRECT":
        return None
    sp0 = next((s for s in plan_doc.get("spectra", []) if s.get("id") == stages[0].get("spectra")), None)
    if sp0 is None or sp0.get("T_seg") is None:
        return None
    n_seg = int((sp0.get("segments") or {}).get("count", len((sp0.get("segments") or {}).get("list", [1]))))
    bpe = (2 if sp0.get("storage") == "f16c" else 4) if sp0.get("emit", "power") == "power" else 16
    denom = float(max(1, n_seg)) * float(sp0["T_seg"]) * float(sp0.get("P", 1)) * float(bpe)
    if denom <= 0.0:
        return None
    target_df = 0.5 * _pr.TILE_WS_L3_EFF_B / denom
    if target_df >= max_df * 0.95:
        return None
    df_c = max(float(min_df), min(float(max_df), target_df))
    df_c = math.floor(df_c * 1e4) / 1e4 if df_c >= 1e-3 else df_c
    df_c = float(max(min_df, df_c))
    return df_c if df_c < max_df * 0.95 else None


def _reconform_after_tile_fit(plan_doc, rank_only=False):
    """Re-check child windows, final threshold, caps, and de-chirp guard after tile fitting.
    Tile narrowing can increase anchored stage-0 counts and distinct-survivor bounds even when
    child windows do not change. Called only when fit_tile_to_ram actually modified the tiling,
    so plans that already fit max_ram_bytes stay bit-identical."""
    conform_windows(plan_doc)
    if not rank_only:
        fin = plan_doc["stages"][-1]
        if (fin.get("select") or {}).get("kind") == "union_final":
            size_final_threshold(plan_doc, raise_only=True)
        conform_caps(plan_doc)
        conform_dechirp_guard(plan_doc)
    return estimate_ram_bytes(plan_doc)


def _fit_tiling_search(plan_doc, max_ram_bytes, rank_only=False, cost_table=None):
    """Cheapest (predicted wall-clock) tiling under max_ram_bytes among TILE_SEARCH_N_FD x TILE_SEARCH_N_FDD splits with
    the widest tile width df that fits (bisection on estimate_ram_bytes); no candidate fits -> plan unchanged and the
    (too large) RAM estimate is returned (fail-closed). Ties keep the smaller n_fd, then n_fdd."""
    tc0 = _tile_band_components(plan_doc)
    fd_s, fdd_s = float(tc0["fd_s"]), float(tc0.get("fdd_s", 0.0) or 0.0)
    B = float(tc0["B"])
    min_df = max(0.01, B / 150000.0)
    orig_df = float(plan_doc["prep"]["tile"]["df_hz"])
    orig_dfd = plan_doc["prep"]["tile"].get("dfd")
    ref_cell = float(tc0["tile_dfd"]) if tc0["tile_dfd"] > 0.0 else fd_s
    best = None
    for n_fd in TILE_SEARCH_N_FD:
        if n_fd > 1 and fd_s <= 0.0:
            continue
        for n_fdd in TILE_SEARCH_N_FDD:
            if n_fdd > 1 and fdd_s <= 0.0:
                continue
            q = copy.deepcopy(plan_doc)
            q["prep"]["dechirp"] = "tile_centre"
            orig_cols = [(i, int(sp["cols"]["fd"])) for i, sp in enumerate(q.get("spectra", []))
                         if isinstance(sp.get("cols"), dict) and int(sp["cols"].get("fd", 1)) > 1]
            cell = fd_s / float(n_fd)
            if orig_dfd:
                cell = min(cell, float(orig_dfd))   # never widen a design's de-chirp cell
            q["prep"]["tile"]["dfd"] = cell
            new_cell = float(_tile_band_components(q)["tile_dfd"])
            for idx, cfd in orig_cols:
                if _managed_col_spacing(q, q["spectra"][idx]) is None:
                    q["spectra"][idx]["cols"]["fd"] = max(1, int(math.ceil(float(cfd) * new_cell / ref_cell * (1.0 - 1e-12))))
            if n_fdd > 1:
                q["prep"]["tile"]["dfdd"] = fdd_s / float(n_fdd) * (1.0 + 1e-9)
            conform_columns(q, exact=True)
            q["prep"]["tile"]["df_hz"] = float(min_df)
            if estimate_ram_bytes(q) > max_ram_bytes:
                continue
            lo, hi = float(min_df), float(max(min_df, orig_df))
            q["prep"]["tile"]["df_hz"] = hi
            if estimate_ram_bytes(q) > max_ram_bytes:
                for _ in range(40):
                    if hi <= lo * 1.002:
                        break
                    mid = math.sqrt(lo * hi)
                    q["prep"]["tile"]["df_hz"] = mid
                    if estimate_ram_bytes(q) <= max_ram_bytes:
                        lo = mid
                    else:
                        hi = mid
                df = math.floor(lo * 1e4) / 1e4 if lo >= 1e-3 else lo
                q["prep"]["tile"]["df_hz"] = float(max(min_df, df))
            if estimate_ram_bytes(q) > max_ram_bytes:
                continue
            df_max = float(q["prep"]["tile"]["df_hz"])
            df_cands = [df_max]
            df_l3 = _l3_target_df(q, min_df, df_max)
            if df_l3 is not None:
                df_cands.append(df_l3)
            for df_try in df_cands:
                qc = q if df_try == df_max else copy.deepcopy(q)
                qc["prep"]["tile"]["df_hz"] = float(df_try)
                if df_try != df_max and estimate_ram_bytes(qc) > max_ram_bytes:
                    continue
                c = _tiling_cost_s(qc, cost_table)
                if best is None or c < best[0] * (1.0 - 1e-9):
                    best = (c, n_fd, n_fdd, qc)
    if best is None:
        return estimate_ram_bytes(plan_doc)
    q = best[3]
    plan_doc.clear()
    plan_doc.update(q)
    plan_doc.setdefault("cost", {})["max_ram_bytes"] = int(max_ram_bytes)
    return _reconform_after_tile_fit(plan_doc, rank_only=rank_only)


def fit_tile_to_ram(plan_doc, max_ram_bytes, rank_only=False, cost_table=None):
    """RAM fit (see _fit_tile_to_ram_rect). A per-tile box is fitted as its rectangle (the top tile, the largest,
    is the rectangle's tile, so the rectangle's fit bounds every per-tile tile and cell) and then carries the fitted prep
    (tile widths, fd / fdd cell counts), caps and thresholds (sized for the rectangle: conservative)."""
    if (plan_doc.get("box") or {}).get("rect_at_fmax") != "per_tile":
        return _fit_tile_to_ram_rect(plan_doc, max_ram_bytes, rank_only=rank_only, cost_table=cost_table)
    if is_braking_per_tile(plan_doc["box"]):
        # a braking wedge's rectangle (fdd up to n_hi fd_max^2 / f_lo) is ~75x wider than its widest cell
        # and forced 10-100x more cells; the per-tile band model is the worst cell's (braking_cell_extents), so the
        # per-tile plan is fitted directly (same tile steps: the executor cuts every f tile with the global cell counts)
        return _fit_tile_to_ram_rect(plan_doc, max_ram_bytes, rank_only=rank_only, cost_table=cost_table)
    rect = copy.deepcopy(plan_doc)
    rect["box"]["rect_at_fmax"] = True
    _fit_tile_to_ram_rect(rect, max_ram_bytes, rank_only=rank_only, cost_table=cost_table)
    box = plan_doc["box"]
    plan_doc.clear()
    plan_doc.update(rect)
    plan_doc["box"] = box
    # final threshold: the rectangle's re-conform sized the final threshold for the rectangle's bank, which has no per-tile
    # fd / fdd cell copies (per_tile_has_cells is False there). With cells added by the fit, the per-tile final bank
    # counts those copies (stage_instance_counts), so re-size the final threshold for the per-tile plan (raise only:
    # a plan that already fits or already covers its copies is unchanged).
    if not rank_only and (plan_doc["stages"][-1].get("select") or {}).get("kind") == "union_final":
        size_final_threshold(plan_doc, raise_only=True)
    return estimate_ram_bytes(plan_doc)


def _fit_tile_to_ram_rect(plan_doc, max_ram_bytes, rank_only=False, cost_table=None):
    """EXACT RAM-fit tile narrowing: if `plan_doc` exceeds `max_ram_bytes`, shrink `prep.tile.df_hz`
    (and `prep.tile.dfd` when the fixed Doppler halo alone exceeds the cap, with `dechirp = 'tile_centre'`)
    so per-tile arena RAM/VRAM fits under `max_ram_bytes` without changing certified depth `D_cert` or
    thresholds. Returns updated `estimate_ram_bytes(plan_doc)`."""
    conform_columns(plan_doc)     # prebuilt / earlier-fitted plans get the per-tile column spacing first
    ram = estimate_ram_bytes(plan_doc)
    if max_ram_bytes is None or max_ram_bytes <= 0 or ram <= max_ram_bytes:
        return ram
    surv_bytes = 0  # survivor memory shrinks with the tile (survivor_ram_bytes); handled by the loops below

    # Enabling tile_centre dechirping immediately halves the Doppler/spin-down halo bandwidth
    if plan_doc["prep"].get("dechirp") != "tile_centre":
        plan_doc["prep"]["dechirp"] = "tile_centre"
        ram = estimate_ram_bytes(plan_doc)
        if ram <= max_ram_bytes:
            plan_doc.setdefault("cost", {})["max_ram_bytes"] = int(max_ram_bytes)
            return _reconform_after_tile_fit(plan_doc, rank_only=rank_only)

    tc = _tile_band_components(plan_doc)
    B, fd_s = tc["B"], tc["fd_s"]
    ref_cell = float(tc["tile_dfd"]) if tc["tile_dfd"] > 0.0 else float(fd_s)   # the cell the cols counts are for
    min_df = max(0.01, B / 150000.0)
    orig_df = float(plan_doc["prep"]["tile"]["df_hz"])
    orig_dfd = plan_doc["prep"]["tile"].get("dfd")
    orig_cols_fd = [
        (i, int(sp["cols"]["fd"]))
        for i, sp in enumerate(plan_doc.get("spectra", []))
        if isinstance(sp.get("cols"), dict) and int(sp["cols"].get("fd", 1)) > 1
    ]

    orig_dfdd = plan_doc["prep"]["tile"].get("dfdd")

    def _revert_tile():
        plan_doc["prep"]["tile"]["df_hz"] = orig_df
        if orig_dfdd is None:
            plan_doc["prep"]["tile"].pop("dfdd", None)
        else:
            plan_doc["prep"]["tile"]["dfdd"] = orig_dfdd
        if orig_dfd is None:
            plan_doc["prep"]["tile"].pop("dfd", None)
        else:
            plan_doc["prep"]["tile"]["dfd"] = orig_dfd
        for idx, cfd in orig_cols_fd:
            plan_doc["spectra"][idx]["cols"]["fd"] = cfd

    def _apply_n_fd(n_fd):
        if n_fd <= 1:
            if orig_dfd is None:
                plan_doc["prep"]["tile"].pop("dfd", None)
            else:
                plan_doc["prep"]["tile"]["dfd"] = orig_dfd
            for idx, cfd in orig_cols_fd:
                plan_doc["spectra"][idx]["cols"]["fd"] = cfd
            return
        cell = float(fd_s / float(n_fd))
        if orig_dfd:
            cell = min(cell, float(orig_dfd))   # never widen a design's de-chirp cell
        plan_doc["prep"]["tile"]["dfd"] = cell
        # C spectra.c:fill_columns places cols.fd across [tile.fd_lo, tile.fd_hi]: scale cols.fd by the ACTUAL tile
        # cell ratio (new tile fd width / the width the counts were made for) so the per-column drift spacing is kept.
        # Dividing by n_fd was wrong when min(.., orig_dfd) kept the cell (cols shrank, cell did not).
        new_cell = float(_tile_band_components(plan_doc)["tile_dfd"])
        for idx, cfd in orig_cols_fd:
            if _managed_col_spacing(plan_doc, plan_doc["spectra"][idx]) is None:
                plan_doc["spectra"][idx]["cols"]["fd"] = max(1, int(math.ceil(float(cfd) * new_cell / ref_cell * (1.0 - 1e-12))))
        conform_columns(plan_doc, exact=True)    # managed providers: exact count for the new cell (+ fdd drift)

    # Compute RAM per Hz of read_bw (both bandseries and spectra scale linearly with read_bw = tile_df + halo_bw)
    bytes_per_hz = float(max(1, ram - surv_bytes)) / max(1e-9, tc["read_bw"])
    target_bw = 0.90 * float(max_ram_bytes - surv_bytes) / bytes_per_hz

    # If the fixed Doppler halo alone leaves < min_df (or spectra cols.fd dominates RAM), tile in fd
    if tc["halo_bw"] + min_df > target_bw and fd_s > 0.0 and (tc["tile_dfd"] * tc["tm"] > 1e-3 or orig_cols_fd):
        for cand_n in (2, 4, 8, 16, 32, 64, 128, 256):   # larger splits go through _fit_tiling_search
            _apply_n_fd(cand_n)
            tc = _tile_band_components(plan_doc)
            ram = estimate_ram_bytes(plan_doc)
            bytes_per_hz = float(max(1, ram - surv_bytes)) / max(1e-9, tc["read_bw"])
            target_bw = 0.90 * float(max_ram_bytes - surv_bytes) / bytes_per_hz
            need_df = max(min_df, min(0.5, 0.35 * target_bw))
            if tc["halo_bw"] + need_df <= target_bw:
                break
        # The fd columns also cover the fdd drift (max|fdd - fdd_c| max|t_mid|), a floor that fd tiling
        # cannot lower (1-yr sc_bcc: >= 63 coarse / 39 fine columns per tile): tile in fdd as well
        fdd_s = float(tc.get("fdd_s", 0.0) or 0.0)
        if tc["halo_bw"] + max(min_df, min(0.5, 0.35 * target_bw)) > target_bw and fdd_s > 0.0:
            for cand_m in (2, 4, 8, 16, 32, 64):
                plan_doc["prep"]["tile"]["dfdd"] = fdd_s / float(cand_m) * (1.0 + 1e-9)
                plan_doc["prep"]["dechirp"] = "tile_centre"
                conform_columns(plan_doc, exact=True)
                tc = _tile_band_components(plan_doc)
                ram = estimate_ram_bytes(plan_doc)
                bytes_per_hz = float(max(1, ram - surv_bytes)) / max(1e-9, tc["read_bw"])
                target_bw = 0.90 * float(max_ram_bytes - surv_bytes) / bytes_per_hz
                need_df = max(min_df, min(0.5, 0.35 * target_bw))
                if tc["halo_bw"] + need_df <= target_bw:
                    break

    avail_df = target_bw - tc["halo_bw"]
    if avail_df < min_df:
        # the first-fit splits above do not fit -> cheapest (n_fd, n_fdd, df) under the limit, or fail closed
        _revert_tile()
        return _fit_tiling_search(plan_doc, max_ram_bytes, rank_only=rank_only, cost_table=cost_table)

    new_df = round(max(min_df, min(orig_df, avail_df)), 4)
    plan_doc["prep"]["tile"]["df_hz"] = float(new_df)
    if new_df < B * 0.999:
        plan_doc["prep"]["dechirp"] = "tile_centre"
    new_ram = estimate_ram_bytes(plan_doc)
    # Narrow further until the survivors fit too (survivor memory ~ tile width); min_df is the floor
    while new_ram > max_ram_bytes and new_df > min_df * (1.0 + 1e-9):
        new_df = max(min_df, new_df * 0.7)
        plan_doc["prep"]["tile"]["df_hz"] = float(round(new_df, 6))
        plan_doc["prep"]["dechirp"] = "tile_centre"
        new_ram = estimate_ram_bytes(plan_doc)
    # At the minimum f width, tile in fd as well (survivors per tile ~ 1 / n_fd); then infeasible
    n_fd_try = max(1, int(tc["n_fd"]))
    while new_ram > max_ram_bytes and n_fd_try < 1 << 14 and fd_s > 0.0:
        n_fd_try *= 2
        _apply_n_fd(n_fd_try)
        new_ram = estimate_ram_bytes(plan_doc)
    if new_ram > max_ram_bytes:
        # cannot hold its survivors at the minimum tile size of this split: tiling search, else infeasible
        _revert_tile()
        return _fit_tiling_search(plan_doc, max_ram_bytes, rank_only=rank_only, cost_table=cost_table)
    plan_doc.setdefault("cost", {})["max_ram_bytes"] = int(max_ram_bytes)
    return _reconform_after_tile_fit(plan_doc, rank_only=rank_only)


def keep_terms(sp, n_seg, n_det):
    """Summed (segment, detector) terms of a provider: n_seg x n_det, or the kept count of its keep_mask (mask
    indices past n_seg x n_det are kept, as the executor's vn_x_term_kept). Without a mask: n_seg * n_det exactly."""
    km = sp.get("keep_mask")
    if not km:
        return n_det * n_seg
    n = n_seg * n_det
    return int(sum(1 for v in km[:n] if v)) + max(0, n - len(km))


def estimate_plan_units(plan_doc, surv_model="correlated"):
    """Analytical unit-count twin estimator for a vernier-plan/1 document.

    Returns {'units': {unit_name: count}, 'fft_calls': {fft_cls: count}, 'per_stage': [...],
    'tiling_overhead': float, 'surv_model': str}.

    surv_model:
      - 'correlated' (default): correlation-aware SVD survivor model (twins_survivor) for
        multi-stage ladders where children re-test overlapping data.
      - 'independent': legacy independence product E_k = E_{k-1} m_k q_k.
    """
    box = plan_doc["box"]
    data = plan_doc["data"]
    prep = plan_doc["prep"]
    B = box_bandwidth(box)
    fd_span = box_fd_span(box)
    fdd_span = box_fdd_span(box)
    T_read = float(data["T_read"])
    n_det = len(data["detectors"])
    fs_ratio = float(prep["fs_over_band"])

    # Pass samples & tiling overhead (accounts for f, fd, fdd tiling and Doppler halo when fd/fdd tiled)
    conv_samples = 2.0 * B * T_read
    tc = _tile_band_components(plan_doc)
    tile_df = tc["tile_df"]
    n_tiles = tc["n_tiles"]
    halo = 1e-4 * float(box["f"][1]) if prep["tile"].get("halo_hz") == "auto" else float(prep["tile"].get("halo_hz", 0.0))
    eff_tile_bw = (tc["read_bw"] if (tc["n_fd"] > 1 or tc["n_fdd"] > 1) else tile_df) + 2.0 * halo
    tiling_overhead = max(1.0, (n_tiles * eff_tile_bw) / B)
    pass_samples = conv_samples * tiling_overhead

    units_tot = {
        "pass_sample": pass_samples,
        "sft_bin_read": pass_samples,
        "series_in": pass_samples * 0.75,
        "resample_out": pass_samples,
        "dechirp_sample": pass_samples,
    }
    fft_calls = {}

    def add_u(name, val):
        if val > 0:
            units_tot[name] = units_tot.get(name, 0.0) + float(val)

    def add_fft(n_fft, count):
        if count <= 0:
            return
        n_valid = _prices.nearest_fft_size(n_fft)
        cls = _prices.fft_class_index(n_valid)
        fft_calls[cls] = fft_calls.get(cls, 0.0) + float(count)

    # Spectra precomputation
    specs = {s["id"]: s for s in plan_doc["spectra"]}
    for sp in plan_doc["spectra"]:
        if sp.get("lazy", False):
            continue
        T_seg = float(sp["T_seg"])
        n_seg = int(sp["segments"].get("count", len(sp["segments"].get("list", [1]))))
        P = int(sp["P"])
        cols = sp.get("cols", {})
        n_fd_tiles = tc["n_fd"] * tc["n_fdd"] if box.get("rect_at_fmax") == "per_tile" else int(tc["n_fd"]) * int(tc["n_fdd"])
        n_cols = int(cols.get("fd", 1)) * int(cols.get("fdd", 1)) * n_fd_tiles
        n_fft = max(16, int(round(B * T_seg * P)))
        n_terms = keep_terms(sp, n_seg, n_det)        # keep_mask drops (segment, detector) terms (no FFT, no taps)
        if sp["kind"] == "sc_a":
            add_fft(n_fft, n_terms * n_fd_tiles)
            R = int(sp.get("sc_R", 2))
            if R <= 0:      # sc_a.c per-column rule over columns spread uniformly across the fd tile
                ncf = max(1, int(cols.get("fd", 1)))
                ymax = 0.5 * float(tc["tile_dfd"]) * T_seg * T_seg
                ys = [abs(-ymax + (i + 0.5) * 2.0 * ymax / ncf) if ncf > 1 else 0.0 for i in range(ncf)]
                # y = 0 column: its neighbours' R (twins_spectra.sc_a_r_rule)
                r0 = math.ceil(0.5 * 2.0 * ymax / ncf) + 1
                R = sum((math.ceil(0.5 * y) + 1) if y >= 1e-12 else r0 for y in ys) / float(ncf)
            add_u("sc_tap", (2 * R + 1) * n_cols * n_terms * (B * T_seg * P))
        elif sp["kind"] in ("fft_seg", "dib", "h4"):
            add_fft(n_fft, n_terms * n_cols)
            if sp["kind"] in ("dib", "h4"):
                taps = 4 if sp["kind"] == "h4" else 2
                add_u("sc_tap", taps * n_cols * n_seg * n_det * (B * T_seg * P))
        elif sp["kind"] in ("fstat_seg", "coh_span"):
            add_fft(n_fft, 2 * n_det * n_seg * n_cols)
            add_u("demod_sample", n_det * n_seg * n_cols * (B * T_seg * fs_ratio))
            if sp["emit"] == "power":
                add_u("fstat_bin", n_seg * n_cols * (B * T_seg * P))

    # Stage combiners
    per_tile_box = box.get("rect_at_fmax") == "per_tile"
    per_stage = []
    expected_surv = 1.0
    expected_surv_indep = 1.0
    prev_K_full = 1.0
    stages_list = plan_doc["stages"]
    _tsurv = None
    if surv_model == "correlated" and len(stages_list) > 1:
        from . import twins_survivor as _tsurv
    for st in stages_list:
        k = int(st["k"])
        T = float(st["T"])
        L = float(st["L"])
        N = int(st["N"])
        sp = specs[st["spectra"]]
        P = int(sp["P"])
        f_bin_hz = 1.0 / (float(P) * float(sp["T_seg"]))
        comb = st["combine"]
        ck = comb["kind"]
        bank = st["bank"]
        lat_kind = bank.get("lattice", bank["kind"])
        st_u = {}
        st_fft = {}

        n_f = max(1.0, B * T * P)
        n_fd = max(1.0, fd_span * T * L)
        n_fdd = max(1.0, fdd_span * T * L * L / 6.0)
        if k == 0 and per_tile_box and box["fdd"]["rule"] == "braking" and (
                stage0_drift_lattice(plan_doc) or lat_kind in ("a3star", "a2star")):
            # per-tile braking wedge: the executed stage-0 bank (sum over the fd x fdd cells, each padded);
            # the rectangle x area factor / the A3* continuum model were 0.37-5.8x off on the production wedges
            K_full = float(max(1.0, stage0_price_count(plan_doc)))
        elif k == 0 and stage0_drift_lattice(plan_doc) and per_tile_box:
            # per-tile boxes: price model only (planner search): the exact whole-box rectangle count times the per-tile area
            # factor (pads left out: ~2 % below the exact per-tile sum, which certificates use via stage0_exact_count)
            rect_doc = dict(plan_doc, box=dict(box, rect_at_fmax=True))
            K_full = float(max(1, stage0_exact_count(rect_doc))) * box_area_factor(box, tile_df)
        elif k == 0 and stage0_drift_lattice(plan_doc):
            # exact count of the executor's stage-0 drift-lattice bank (not the continuum n_f n_fd n_fdd)
            K_full = float(max(1, stage0_exact_count(plan_doc)))
        elif k == 0 and lat_kind == "a3star" and bank.get("mu") and STAGE0_PARITY_EXACT and _stage0_thin(plan_doc):
            # degenerate boxes: exact count of the executor's stage-0 parity-lattice bank (bank twin = vn_bank_count) where the
            # continuum count below is off by > THIN_PAD_MIN: it leaves out the covering pad, so a box thinner than
            # the lattice undercounts without limit (kernel-benchmark box: fdd = 0 -> K = 1 for a 3.4e10-template bank, fdd in
            # [0, 1e-18] -> 7.5x low). Boxes many cells wide (pad 1.00-1.66: the standard budgets, production picks) keep the
            # continuum count (price / RAM model; their certificate bank bound is q14_bank_bounds either way).
            K_full = float(max(1, _stage0_exact_count_cached(plan_doc)))
        elif lat_kind == "a3star" and bank.get("mu"):
            metric_k = bank.get("metric") or ("coh" if N == 1 else "semi")
            K_full = _a3star_bank_count(
                box, T, L, N, metric_k, float(bank["mu"]),
                contraction=float(bank.get("contraction", 1.0) or 1.0),
                f_stride_q0=int(bank.get("f_stride_q0", 0) or 0),
                f_bin_hz=f_bin_hz, tile_df_hz=tile_df, orient=bank.get("orient", "100"),
            )
        elif per_tile_box:
            # per-tile boxes: continuum count summed over the per-tile boxes
            w_, a_, c_ = box_tile_spans_np(box, tile_df)
            K_full = float((_np_max(w_ * T * P, 1.0) * _np_max(a_ * T * L, 1.0) * _np_max(c_ * T * L * L / 6.0, 1.0)).sum())
        else:
            K_full = n_f * n_fd * n_fdd

        m_k = 1.0
        if k == 0:
            n_eval = K_full
        else:
            prev_st = stages_list[k - 1]
            prev_bank = prev_st["bank"]
            prev_lat = prev_bank.get("lattice", prev_bank["kind"])
            encl = bank.get("enclosure", "rect_window")
            m_cap = float(bank.get("m_max", 4096))
            m_exact = (plan_doc.get("meta", {}).get("children_expected") or {}).get(str(k))
            if encl == "pattern":
                m_k = float(len(bank["pattern"]["offsets"]))      # pattern enclosure: k children per parent
            elif encl == "exact_cell" and m_exact:
                m_k = min(m_cap, max(1.0, float(m_exact)))   # the twin's exact-cell count
            elif encl == "minkowski_ellipsoid" and lat_kind == "a3star" and prev_lat == "a3star" and bank.get("mu") and prev_bank.get("mu"):
                c_metric = bank.get("metric") or ("coh" if N == 1 else "semi")
                p_metric = prev_bank.get("metric") or ("coh" if int(prev_st["N"]) == 1 else "semi")
                m_est = _minkowski_children_a3star(
                    float(prev_st["T"]), float(prev_st["L"]), int(prev_st["N"]), p_metric, float(prev_bank["mu"]),
                    T, L, N, c_metric, float(bank["mu"]),
                    c_kappa=float(bank.get("contraction", 1.0) or 1.0),
                )
                m_twin = (plan_doc.get("meta", {}).get("children_expected") or {}).get(str(k))
                if m_twin:  # the executor enumerates the twin's enclosure, not the Minkowski estimate
                    m_est = max(float(m_est), float(m_twin))
                m_k = min(m_cap, max(1.0, m_est))
            elif encl == "rect_window" and bank.get("win"):
                win = bank["win"]
                widths = []
                for w in win:
                    if isinstance(w, (list, tuple)) and len(w) == 2:
                        widths.append(max(1, int(w[1]) - int(w[0]) + 1))
                    else:
                        widths.append(2 * max(0, int(w)) + 1)
                dims = [n_f, n_fd, n_fdd]
                m_win = 1.0
                for idx_d, wd in enumerate(widths[:3]):
                    m_win *= min(float(wd), max(1.0, dims[idx_d]))
                m_k = min(m_cap, max(1.0, m_win))
            else:
                m_k = min(m_cap, max(4.0, (L / max(1.0, float(prev_st["L"]))) ** 3))
            n_eval = expected_surv * m_k
            st_u["child"] = n_eval
            add_u("child", n_eval)

        if ck == "INCOH_DIRECT":
            st_u["sum_term"] = n_eval * N
            add_u("sum_term", n_eval * N)
        elif ck == "INCOH_TREE":
            L_tr = int(comb.get("tree", {}).get("L", max(1, int(round(math.log2(max(2, N)))))))
            # P4 alignment: C incoh_tree kernel updates ~(L + 1) tree nodes per evaluated template
            nodes = n_eval * float(max(1, L_tr + 1))
            st_u["tree_node"] = nodes
            add_u("tree_node", nodes)
        elif ck == "COH_SEGCOMB":
            G = int(comb.get("G", 1))
            st_u["child_term"] = n_eval * N * G
            st_u["segcomb_flop"] = n_eval * (300.0 + 52.0 * N * G)
            add_u("child_term", st_u["child_term"])
            add_u("segcomb_flop", st_u["segcomb_flop"])
        elif ck == "COH_DIRECT":
            if comb.get("variant") == "zoom":
                st_u["zoom_sample"] = n_eval * (L * fs_ratio)
                add_u("zoom_sample", st_u["zoom_sample"])
                add_fft(max(64, int(round(L * fs_ratio))), n_eval)
                if n_eval > 0:
                    st_fft[_prices.fft_class_index(_prices.nearest_fft_size(max(64, int(round(L * fs_ratio)))))] = \
                        float(n_eval)
            else:
                st_u["child_term"] = n_eval * N
                add_u("child_term", st_u["child_term"])
        elif ck == "MAXPLUS_TRACK":
            wnd = st.get("wander", {})
            d0 = max(1, int(wnd.get("delta", [1, 1])[0]))
            J = int(wnd.get("J", 0))
            W = 2.0 * d0 / (P * T * T)
            nb = max(1.0, fd_span / W) * max(1.0, fdd_span * L / W)
            n_eval = n_f * nb
            K_full = n_eval
            # P4 alignment: C maxplus kernel counts (1 + J) * templates * (N - 1) cells
            cells = float(1 + J) * n_eval * max(1, N - 1)
            st_u["maxplus_cell"] = cells
            add_u("maxplus_cell", cells)

        q_k = float(st["select"].get("q", st["select"].get("alpha", 0.01) / max(1.0, n_eval)))
        if k == 0:
            expected_surv_indep = max(1.0, n_eval * q_k)
            expected_surv = expected_surv_indep
        else:
            expected_surv_indep = max(1.0, expected_surv_indep * m_k * q_k)
            if _tsurv is not None and _tsurv.stage_is_refinement(plan_doc, k):
                cs = _tsurv.conditional_stage_survival(
                    plan_doc, k, K_prev=prev_K_full, K_cur=K_full, prev_surv=expected_surv,
                )
                expected_surv = max(1e-12, float(cs["E_surv"]))
            else:
                expected_surv = max(1.0, n_eval * q_k)
        prev_K_full = K_full
        per_stage.append({
            "k": k, "K_full": K_full, "evaluated": n_eval,
            "expected_survivors": expected_surv,
            "expected_survivors_indep": expected_surv_indep,
            "units": st_u,
            "fft_calls": st_fft,
        })

    return {
        "units": units_tot,
        "fft_calls": fft_calls,
        "per_stage": per_stage,
        "tiling_overhead": tiling_overhead,
        "surv_model": surv_model,
    }


def stage_tests_new_data(plan_doc, k):
    """True at stage 0 or when stage k adds at least as much new span as its parent without coherent recombination
    (L_k >= 2 L_{k-1} and T_k <= T_{k-1}). False for refinement stages where child and parent share data."""
    if k == 0:
        return True
    from . import twins_survivor as _tsurv
    return not _tsurv.stage_is_refinement(plan_doc, k)


# ---------------------------------------------------------------------------
# Rigorous survivor bounds on the executor's instance basis
# ---------------------------------------------------------------------------
# The executor (src/exec/exec.c children_stage) evaluates a list stage k >= 1 in parent batches of 2^18 / m_max parents;
# bank/children.c de-duplicates children inside one batch only (first parent wins) and the batch outputs are
# concatenated, so a stage-k survivor is an INSTANCE (batch, lattice point c):
#     E0 #surv_k = sum_c E0[mu(c) 1{S_c >= x_k}] <= q_k sum_c mu_max(c) <= q_k L_k mu_k.
# L_k bounds the stage-k lattice points the tiles' children can occupy (tile widened by the accumulated reach, cut to
# the R2-padded box, summed over tiles), mu_k the batches that can hold one point (mu_k <= mu_{k-1} P_k, P_k = parents
# whose rect window can contain a child). Stage 0 evaluates each tile bank once: K_0 = exact count (vn_bank_count twin).
# All Q14 / SVD pair / Ky Fan bounds of twins_survivor.certify_survivor_bounds_arb hold with these instance bank sizes
# (a stage-j instance has <= prod_{i>j} m_i descendant instances; m_max is enforced by the executor's conformance check).
# The planner's continuum K_full (fd step 1/(T L)) is NOT such a bound: the drift lattice of incoherent list stages is
# P times finer (measured 1.7-2.6x above the continuum bound at stage 1), ss_chain stage-0 banks 2-3x larger;
# a new-data stage re-tests its parent's data, so E_eval q_k (independence) is no bound either (measured 6-14x).
# With mu = 1 the same bounds bound DISTINCT survivors (any executor): used for the final-stage false-alarm term.
EXEC_GLOBAL_SURV_DEDUP = True    # True when the executor globally de-duplicates stage survivors across batches


def effective_global_surv_dedup(dedup=None, lib=None):
    """Effective global survivor de-duplication flag for certificate bounds.
    When `dedup` is explicitly bool, honours it. Otherwise requires both `EXEC_GLOBAL_SURV_DEDUP` and the active
    executor library's `vn_x_exec_global_surv_dedup()` capability probe (fails closed to False for old executors,
    missing libraries, or VERNIER_SURV_DEDUP=0)."""
    if dedup is not None:
        return bool(dedup)
    if not EXEC_GLOBAL_SURV_DEDUP:
        return False
    if os.environ.get("VERNIER_SURV_DEDUP") == "0":
        return False
    from . import lowlevel as _ll
    return bool(_ll.exec_global_surv_dedup(lib))


def _inst_steps(plan_doc, k):
    from . import twins_bank as _tb
    g = _tb.plan_bank_geom(plan_doc, k)
    s = list(g["step"])
    if not s[0] > 0:
        s[0] = g["f_bin_hz"]
    return s, g["t_centre"]


def _inst_win_widths(bank):
    out = []
    for w in (bank.get("win") or [0, 0, 0])[:3]:
        out.append(int(w[1]) - int(w[0]) + 1 if isinstance(w, (list, tuple)) else 2 * max(0, int(w)) + 1)
    return out + [1] * (3 - len(out))


def _tile_dim_intervals(plan_doc):
    """Per dimension the tile intervals of the plan's tiling (= twins_bank.plan_tiles: equal slices of the bounding
    rectangle, edge tiles carrying the exact box bounds); the tiles are their Cartesian product."""
    from . import twins_bank as _tb
    lo, hi = _tb.box_bounds(plan_doc["box"])
    t = plan_doc["prep"].get("tile", {})
    steps = (t.get("df_hz", 0.0), t.get("dfd", 0.0), t.get("dfdd", 0.0))
    out = []
    for d in range(3):
        ext, st = hi[d] - lo[d], steps[d]
        g = max(1, int(math.ceil(ext / st * (1 - 1e-12)))) if (st > 0 and ext > 0) else 1
        w = ext / g
        out.append([(lo[d] + w * i, hi[d] if i == g - 1 else lo[d] + w * (i + 1)) for i in range(g)])
    return out


def _sum_tile_products(plan_doc, per_dim_count):
    """sum over tiles of prod_d per_dim_count(d, a, b) = prod_d sum_i per_dim_count(d, interval_i) (tiles = grid)."""
    tot = 1.0
    for d, ivs in enumerate(_tile_dim_intervals(plan_doc)):
        tot *= sum(per_dim_count(d, a, b) for a, b in ivs)
    return tot


def _rect_reach_rho(plan_doc, k):
    """Accumulated reach rho_k (per dimension) of stage-k children of rect-window lattices around their stage-0
    ancestor: window half-width + 1 cell per stage plus the f / fd drift between stage reference times
    (stage_lattice_reach)."""
    from . import twins_bank as _tb
    lo, hi = _tb.box_bounds(plan_doc["box"])
    fd_abs, fdd_abs = max(abs(lo[1]), abs(hi[1])), max(abs(lo[2]), abs(hi[2]))
    rho = [0.0, 0.0, 0.0]
    for i in range(1, k + 1):
        s_i, t_i = _inst_steps(plan_doc, i)
        _, t_p = _inst_steps(plan_doc, i - 1)
        dt = abs(t_i - t_p)
        ww = _inst_win_widths(plan_doc["stages"][i]["bank"])
        rho[0] += fd_abs * dt + 0.5 * fdd_abs * dt * dt + (0.5 * (ww[0] - 1) + 1.0) * s_i[0]
        rho[1] += fdd_abs * dt + ((0.5 * (ww[1] - 1) + 1.0) * s_i[1] if s_i[1] > 0 else 0.0)
        rho[2] += (0.5 * (ww[2] - 1) + 1.0) * s_i[2] if s_i[2] > 0 else 0.0
    return rho


def stage_lattice_reach(plan_doc, k):
    """Upper bound on sum over tiles of the stage-k lattice points the tile's stage-k children can occupy (rect
    lattices: fftgrid / rect_fmean). Per tile and dimension: the tile interval widened by the accumulated reach
    rho_k (window half-width + 1 cell per stage, plus the f / fd drift between stage reference times), cut to the
    box padded by half a child cell, counted as floor(len / step) + 1; a dimension without a step counts 1.
    Returns inf for other lattices (no rigorous count implemented)."""
    from . import twins_bank as _tb
    b = plan_doc["stages"][k]["bank"]
    if b.get("lattice", b["kind"]) not in ("fftgrid", "rect_fmean"):
        return math.inf
    lo, hi = _tb.box_bounds(plan_doc["box"])
    s_k, _ = _inst_steps(plan_doc, k)
    rho = _rect_reach_rho(plan_doc, k)
    pad = [0.5 * s if s > 0 else 0.0 for s in s_k]

    def cnt(d, ta, tb_):
        if not s_k[d] > 0:
            return 1.0
        a = max(ta - rho[d], lo[d] - pad[d])
        c = min(tb_ + rho[d], hi[d] + pad[d])
        return math.floor(max(0.0, c - a) / s_k[d] * (1.0 + 1e-12)) + 1.0
    return _sum_tile_products(plan_doc, cnt)


def stage_multiplicity(plan_doc, dedup=None):
    """mu_k: bound on the instances of one stage-k lattice point (1 at stage 0, or with global de-dup)."""
    from . import twins_bank as _tb
    dedup = effective_global_surv_dedup(dedup)
    mu = [1.0]
    for k in range(1, len(plan_doc["stages"])):
        b = plan_doc["stages"][k]["bank"]
        if dedup:
            mu.append(1.0)
            continue
        if b.get("enclosure", "rect_window") != "rect_window" or not b.get("win"):
            mu.append(math.inf)
            continue
        s_k, _ = _inst_steps(plan_doc, k)
        s_p, _ = _inst_steps(plan_doc, k - 1)
        ww = _inst_win_widths(b)
        lo, hi = _tb.box_bounds(plan_doc["box"])
        P = 1.0
        for d in range(3):
            if s_p[d] > 0 and s_k[d] > 0:
                P *= math.ceil(ww[d] * s_k[d] / s_p[d] * (1.0 - 1e-12))
            elif s_p[d] > 0:      # one child value in d: every parent along d reaches it
                P *= math.floor((hi[d] - lo[d] + s_p[d]) / s_p[d] * (1.0 + 1e-12)) + 1.0
        mu.append(mu[-1] * P)
    return mu


def _whole_box_tile(plan_doc):
    from . import twins_bank as _tb
    lo, hi = _tb.box_bounds(plan_doc["box"])
    t = {"id": 0}
    for d, key in enumerate(("f", "fd", "fdd")):
        t[key] = [lo[d], hi[d]]
        t[key + "_c"] = 0.5 * (lo[d] + hi[d])
    return t


_SBC_CACHE = {}


def stage_box_count(plan_doc, k):
    """Memoised _stage_box_count: the bound depends only on the box, data, prep, spectra, rng and the stages without
    their selectors (thresholds do not enter; per-tile boxes also use the covering pad of every stage's bank), so
    re-conformations that change thresholds (planner re-balancing) reuse it."""
    import json as _json
    key = _json.dumps([plan_doc.get(x) for x in ("box", "data", "prep", "spectra", "rng")] +
                      [[{a: v for a, v in st.items() if a != "select"} for st in plan_doc.get("stages", ())], k],
                      sort_keys=True, default=str)
    hit = _SBC_CACHE.get(key)
    if hit is None:
        if len(_SBC_CACHE) > 8192:
            _SBC_CACHE.clear()
        hit = _stage_box_count(plan_doc, k)
        _SBC_CACHE[key] = hit
    return hit[0], (copy.deepcopy(hit[1]) if hit[1] is not None else None)


def _stage_box_count(plan_doc, k):
    """Rigorous shift-uniform upper bound on |Lambda_k cap R_box|, the number of distinct global
    lattice points of stage k inside the R2-padded global box region (bank.c vn__region_make with tile_faces=0).

    Returns (L_box, per_dim_or_None).
    - Global non-anchored rectangular banks (fftgrid / rect_fmean): upper-triangular gen gives per-dim bound
      floor((bhi[d] - blo[d]) / |gen[d][d]|) + 1 (exact in arb, valid for every shift). Anchored rect banks are
      tile-local and return (inf, None).
    - Parity lattices (a3star / a2star, never anchored by bank.c:400): exact Voronoi-cell packing bound
      floor(vol(R_box (+) G V_0) / (c_vol * |det G|)) in arb, where V_0 is the c-space Voronoi cell of the parity
      sublattice (A3* truncated octahedron: c_vol = 4, h(g_d) = |g_d|_(1) + 0.5 |g_d|_(2); A2* diamond: c_vol = 2,
      h(g_d) = max(|g_{d,0}|, |g_{d,1}|)). Unrealisable banks (BankTile ValueError) fail closed with (inf, None).

    Justification at final stage k = K - 1 (decision I5, src/exec/exec.c:742-759 & 1398-1405): final-stage children
    are clipped with tile_faces=1 (half-open interior faces [lo, hi)), partitioning Lambda_{K-1} cap R_box across
    tiles so no two tiles emit the same final cell. For distinct survivors (dedup=True) at any stage k >= 1,
    children.c:1953/2256 clips every emitted child to R_box (tile_faces=0).
    """
    from . import twins_bank as _tb
    if "box" not in plan_doc or "spectra" not in plan_doc:
        return math.inf, None
    st = plan_doc["stages"][k]
    g = _tb.plan_bank_geom(plan_doc, k)
    b = st["bank"]
    lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
    if lk in ("fftgrid", "rect_fmean") and g["anchored"]:
        return math.inf, None
    seed = (plan_doc.get("rng") or {}).get("seed", 0)
    t_box = _whole_box_tile(plan_doc)
    try:
        bt = _tb.BankTile(st, plan_doc["box"], t_box, seed=seed, **g)
    except ValueError:
        return math.inf, None
    if k == 0 and _tb.box_mode(plan_doc["box"]) == "per_tile":
        # per-tile boxes: stage-0 tiles partition the per-tile union (f faces closed / open); sum the per-tile bounds of the
        # tile regions (tile_faces=True). Per-dim counts: the rectangle's (an upper bound for every tile).
        _, dims = _region_box_bound(bt, bt._region(tile_faces=False))
        if _n_tiles_of(plan_doc) > PER_TILE_EXACT_MAX_TILES:
            b = per_tile_cell_bound(plan_doc, 0)
            if math.isfinite(b):
                return b, dims
        tot = 0.0
        for t in _tb.plan_tiles(plan_doc):
            bti = _tb.BankTile(st, plan_doc["box"], t, seed=seed, **g)
            v, _ = _region_box_bound(bti, bti.region)
            tot += v
        return tot, dims
    res = _region_box_bound(bt, bt._region(tile_faces=False))
    if k >= 1 and bt.kind in (1, 2) and is_braking_per_tile(plan_doc["box"]):
        # children of a per-tile braking wedge stay in their cell's fd / fdd region (children.c clips to the
        # tile region): the per-cell union bound replaces the global bounding rectangle when smaller
        u = per_tile_union_bound(plan_doc, k)
        if u < res[0]:
            return float(math.ceil(u)), res[1]
    return res


def _region_box_bound(bt, r):
    """stage_box_count on one bank region r of BankTile bt: (bound, per-dim counts or None)."""
    from . import cert as _cert
    fl = _cert._flint()
    arb = fl.arb
    blo = [arb(float(r["blo"][d])) for d in range(3)]
    bhi = [arb(float(r["bhi"][d])) for d in range(3)]
    if bt.kind in (0, 3):  # fftgrid / rect_fmean (upper-triangular gen)
        dims = []
        tot = arb(1)
        for d in range(3):
            if not bt.active[d]:
                dims.append(1.0)
                continue
            gd = abs(arb(float(bt.gen[d][d])))
            span = bhi[d] - blo[d]
            if _cert.arb_hi(span) < 0.0:
                dims.append(0.0)
                tot = arb(0)
            else:
                ratio = span / gd
                cnt = float(math.floor(_cert.arb_hi(ratio)) + 1)
                dims.append(cnt)
                tot = tot * arb(cnt)
        return float(_cert.arb_hi(tot)), dims
    if bt.kind == 1:  # a3star (BCC parity sublattice in Z^3, covolume 4)
        G = [[arb(float(bt.gen[i][j])) for j in range(3)] for i in range(3)]
        det = abs(
            G[0][0] * (G[1][1] * G[2][2] - G[1][2] * G[2][1])
            - G[0][1] * (G[1][0] * G[2][2] - G[1][2] * G[2][0])
            + G[0][2] * (G[1][0] * G[2][1] - G[1][1] * G[2][0])
        )
        if _cert.arb_lo(det) <= 0.0:
            return math.inf, None
        vol = arb(1)
        for d in range(3):
            row = sorted((abs(G[d][0]), abs(G[d][1]), abs(G[d][2])), key=lambda v: -_cert.arb_hi(v))
            h_d = row[0] + row[1] / 2
            span = bhi[d] - blo[d] + 2 * h_d
            if _cert.arb_hi(span) <= 0.0:
                return 0.0, None
            vol = vol * span
        bound = float(math.floor(_cert.arb_hi(vol / (4 * det))))
        return max(1.0, bound), None
    if bt.kind == 2:  # a2star (2D hex parity sublattice in Z^2, covolume 2)
        G = [[arb(float(bt.gen[i][j])) for j in range(2)] for i in range(2)]
        det2 = abs(G[0][0] * G[1][1] - G[0][1] * G[1][0])
        if _cert.arb_lo(det2) <= 0.0:
            return math.inf, None
        area = arb(1)
        for d in range(2):
            h_d = abs(G[d][0]) if _cert.arb_hi(abs(G[d][0])) >= _cert.arb_hi(abs(G[d][1])) else abs(G[d][1])
            span = bhi[d] - blo[d] + 2 * h_d
            if _cert.arb_hi(span) <= 0.0:
                return 0.0, None
            area = area * span
        bound = float(math.floor(_cert.arb_hi(area / (2 * det2))))
        return max(1.0, bound), None
    return math.inf, None


def _arb_floor_hi(a):
    """Exact outward-rounded integer >= floor(upper(a)) for a nonnegative arb ball `a`.
    Computed via arb.upper() -> Decimal in a 50-digit local context (pure integer/decimal arithmetic,
    no float64 subnormal comparisons or hardware FP rounding), so it is invariant to MXCSR FTZ/DAZ
    and hardware rounding modes."""
    from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
    with localcontext() as ctx:
        ctx.prec = 50
        d = Decimal(a.upper().str(40, radius=False))
        if d <= 0:
            return 0
        q = Decimal(1).scaleb(d.adjusted() - 34)
        d_up = d.quantize(q, rounding=ROUND_CEILING) + q
        return int(d_up.to_integral_value(rounding=ROUND_FLOOR))


def _win_lo_hi(bank, d):
    w_all = bank.get("win") or [0, 0, 0]
    w = w_all[d] if d < len(w_all) else 0
    if isinstance(w, (list, tuple)) and len(w) == 2:
        return int(w[0]), int(w[1])
    h = max(0, int(w))
    return -h, h


def stage_rect_descendant_bound(plan_doc, j, k, L_box_dims_k=None):
    """Rigorous shift-uniform upper bound D_max(j -> k) on the number of DISTINCT stage-k lattice points
    reachable from a single stage-j lattice point through diagonal fftgrid + rect_window stages j+1..k.

    At each intermediate stage i in {j+1, ..., k-1} with step s_{i,d} > 0, children.c emits c_{i,d} in
    [round(y_{i,d}) + wlo, round(y_{i,d}) + whi], so theta_{i,d} - theta_{i-1,d} in [(wlo - 0.5) s_{i,d},
    (whi + 0.5) s_{i,d}] (and if s_{i,d} == 0, every template in the tile shares the single coordinate O_d, resetting
    accumulated spread to 0). At stage k, y_{k,d} spans an interval of length L_y = (Delta^- + Delta^+) / s_{k,d}, so
    floor(y_{k,d} + 0.5) takes at most 1 (if L_y == 0) else floor(L_y) + 2 distinct integer values, giving at most
    W_{k,d} + (0 if L_y == 0 else floor(L_y) + 1) distinct stage-k indices along axis d, capped by L_box_dims_k[d].
    Returns inf if any stage in j+1..k is not diagonal fftgrid + rect_window.
    """
    from . import cert as _cert
    stages = plan_doc["stages"]
    if k <= j:
        return 1.0
    for i in range(j + 1, k + 1):
        b = stages[i]["bank"]
        lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
        if lk != "fftgrid" or b.get("enclosure", "rect_window") != "rect_window" or not b.get("win"):
            return math.inf
    fl = _cert._flint()
    arb = fl.arb
    sk, _ = _inst_steps(plan_doc, k)
    if L_box_dims_k is None:
        _, L_box_dims_k = stage_box_count(plan_doc, k)
    prod = arb(1)
    for d in range(3):
        if not sk[d] > 0.0:
            continue
        dm = arb(0)
        dp = arb(0)
        for i in range(j + 1, k):
            si, _ = _inst_steps(plan_doc, i)
            if not si[d] > 0.0:
                dm = arb(0)
                dp = arb(0)
                continue
            wlo, whi = _win_lo_hi(stages[i]["bank"], d)
            sid = arb(float(si[d]))
            dm = dm + (arb(0.5) - arb(wlo)) * sid
            dp = dp + (arb(whi) + arb(0.5)) * sid
        wk_lo, wk_hi = _win_lo_hi(stages[k]["bank"], d)
        Wk = wk_hi - wk_lo + 1
        span = dm + dp
        Ly = span / arb(float(sk[d]))
        cnt = float(Wk + _arb_floor_hi(Ly) + 1)
        if L_box_dims_k is not None and d < len(L_box_dims_k):
            cnt = min(cnt, float(L_box_dims_k[d]))
        prod = prod * arb(cnt)
    return float(_cert.arb_hi(prod))


def stage_rect_ancestor_bound(plan_doc, j, k, L_box_dims_j=None):
    """Rigorous shift-uniform upper bound A_max(j <- k) on the number of distinct stage-j lattice points that can reach
    a FIXED stage-k lattice point through diagonal fftgrid + rect_window stages j+1..k."""
    from . import cert as _cert
    stages = plan_doc["stages"]
    if k <= j:
        return 1.0
    for i in range(j + 1, k + 1):
        b = stages[i]["bank"]
        lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
        if lk != "fftgrid" or b.get("enclosure", "rect_window") != "rect_window" or not b.get("win"):
            return math.inf
    fl = _cert._flint()
    arb = fl.arb
    sj, _ = _inst_steps(plan_doc, j)
    if L_box_dims_j is None:
        _, L_box_dims_j = stage_box_count(plan_doc, j)
    prod = arb(1)
    for d in range(3):
        if not sj[d] > 0.0:
            continue
        dm = arb(0)
        dp = arb(0)
        ok = True
        for i in range(j + 1, k + 1):
            si, _ = _inst_steps(plan_doc, i)
            if not si[d] > 0.0:
                ok = False
                break
            wlo, whi = _win_lo_hi(stages[i]["bank"], d)
            sid = arb(float(si[d]))
            dm = dm + (arb(0.5) - arb(wlo)) * sid
            dp = dp + (arb(whi) + arb(0.5)) * sid
        if not ok:
            if L_box_dims_j is not None and d < len(L_box_dims_j):
                cnt = float(L_box_dims_j[d])
            else:
                return math.inf
        else:
            cnt = float(_arb_floor_hi((dm + dp) / arb(float(sj[d]))) + 1)
            if L_box_dims_j is not None and d < len(L_box_dims_j):
                cnt = min(cnt, float(L_box_dims_j[d]))
        prod = prod * arb(cnt)
    return float(_cert.arb_hi(prod))


def _stage0_instances(plan_doc):
    """Exact stage-0 count summed over tiles. Global (non-anchored) rectangular banks: the whole-box count, which equals
    the per-tile sum (same global lattice, tiles partition it; stage0_exact_count; checked equal on 79 multi-tile
    atlas plans). Anchored rect banks: closed-form per-tile bound. A3*/A2* banks: exact Voronoi packing
    bound over the global padded box (4x sharper than the Z^3 superlattice bound)."""
    from . import twins_bank as _tb
    st = plan_doc["stages"][0]
    g = _tb.plan_bank_geom(plan_doc, 0)
    if st["bank"]["kind"] in ("fftgrid", "rect_fmean"):
        if not g["anchored"]:
            return stage0_exact_count(plan_doc)
        # anchored (I4: on the provider's bins / columns, tile-local): rigorous per-tile product bound, per dimension
        # floor(len / step) + 1 over the tile interval widened by half a cell on each side (covers the R2 pad and the
        # half-open faces), O(tiles) arithmetic instead of one exact count per tile
        lo, hi = _tb.box_bounds(plan_doc["box"])
        stp = list(g["step"])
        if not stp[0] > 0:
            stp[0] = g["f_bin_hz"]
        def cnt(d, ta, tb_):
            if not stp[d] > 0:
                return 1.0
            return math.floor(max(0.0, (min(tb_, hi[d]) - max(ta, lo[d]) + stp[d])) / stp[d] * (1.0 + 1e-12)) + 1.0
        return _sum_tile_products(plan_doc, cnt)
    # Parity lattices (a3star / a2star): never anchored (bank.c:400), global Voronoi packing bound (fails closed -> inf)
    lb, _ = stage_box_count(plan_doc, 0)
    return lb


_SB_CACHE = {}


def _sb_key(plan_doc, dedup, global_distinct=False):
    import hashlib
    import json as _json
    red = {k: plan_doc.get(k) for k in ("box", "data", "prep", "spectra", "rng")}
    red["stages"] = [{k: (v if k != "select" else {kk: vv for kk, vv in v.items() if kk != "cap"})
                      for k, v in st.items()} for st in plan_doc["stages"]]
    h = hashlib.sha256(_json.dumps(red, sort_keys=True, default=str).encode()).hexdigest()
    return (h, effective_global_surv_dedup(dedup), bool(global_distinct))


def _tb_box_mode(plan_doc):
    from . import twins_bank as _tb
    return _tb.box_mode(plan_doc["box"])


def stage_instance_counts(plan_doc, dedup=None, global_distinct=False):
    """(K_inst, L, mu) per stage: K_0 = exact stage-0 count summed over tiles; K_k = L_k mu_k (1e300 if unknown).

    Distinct-bank and global survivor-deduplication bounds:
    - At the final stage k = K - 1 (decision I5: tile-face clipping partitions the global lattice across tiles) and
      for global distinct survivors (`global_distinct=True`, every stage k >= 1 clipped to R_box by children.c),
      L_k = min(L_reach, L_box), where L_box covers both global rectangular banks and A3*/A2* parity lattices via
      exact Voronoi packing.
    - Per-tile boxes with fd / fdd cells (per_tile_has_cells): every stage k >= 1 counts evaluations,
      L_k = L_box + per_tile_cell_overlap_extra (the cells overlap by the pads and each evaluates its region;
      the final-stage copies are merged into their union, so the false-alarm terms must count every copy).
    - For per-tile de-duplicated instance sums across multiple tiles (`global_distinct=False`, `is_dedup=True`,
      `n_tiles > 1`) at intermediate stages 1 <= k < K - 1, tiles can overlap on their boundary halo, so
      L_k = min(L_reach, n_tiles * L_box) with mu_k = 1. When n_tiles == 1, per-tile and global distinct agree.
    """
    is_dedup = effective_global_surv_dedup(dedup)
    K0 = float(_stage0_instances(plan_doc))
    mu = stage_multiplicity(plan_doc, dedup=is_dedup)
    K, L = [K0], [K0]
    n_st = len(plan_doc["stages"])
    n_tiles = max(1, int(_tile_band_components(plan_doc)["n_tiles"])) if (is_dedup and not global_distinct and n_st > 2) else 1
    cells = per_tile_has_cells(plan_doc)
    for k in range(1, n_st):
        Lr = stage_lattice_reach(plan_doc, k)
        if global_distinct or k == n_st - 1 or (is_dedup and n_tiles == 1):
            Lb, _ = stage_box_count(plan_doc, k)
            ext_t = tile_face_overlap_extra(plan_doc, k)   # copies across stage-0 tile faces (k < K - 1)
            if cells:
                # per-tile cells overlap by the stage pads at every stage and each cell evaluates its own
                # region (the final-stage copies are merged into their union by run.py), so the distinct count is
                # not an instance count: add the extra copies in the cells' overlap strips. stage_lattice_reach is
                # not used here: it widens the tile interval by the children reach, but a cell's stage-0 points
                # extend a stage-0 pad beyond the cell in fd / fdd (no fd / fdd faces at stage 0).
                # Braking wedges: stage_box_count may already be the braking-wedge per-cell sum (an instance count): keep it
                # when smaller (per_tile_union_bound is inf for other boxes).
                Lk = Lb + per_tile_cell_overlap_extra(plan_doc, k) + ext_t if math.isfinite(Lb) else math.inf
                Lk = min(Lk, per_tile_union_bound(plan_doc, k))
            elif _tb_box_mode(plan_doc) == "per_tile":
                # per-tile boxes: stage_lattice_reach is not an instance bound (a tile's stage-0 points extend a
                # stage-0 pad beyond its fd / fdd range); the distinct count plus the f-face copies is
                Lk = Lb + ext_t if math.isfinite(Lb) else math.inf
                Lk = min(Lk, per_tile_union_bound(plan_doc, k))
            else:
                # the distinct padded-box count plus the copies across stage-0 tile faces; stage_lattice_reach
                # (a sum over the tiles of their reach-widened slices) is an instance bound for rectangle tiles
                Lk = min(Lr, Lb + ext_t) if math.isfinite(Lb) else Lr
        elif is_dedup:
            Lb, _ = stage_box_count(plan_doc, k)
            Lk = min(Lr, float(n_tiles) * Lb) if math.isfinite(Lb) else Lr
        else:
            Lk = Lr
        L.append(Lk)
        K.append(Lk * mu[k] if (math.isfinite(Lk) and math.isfinite(mu[k])) else 1e300)
    return K, L, mu


def _survivor_bounds_instance(plan_doc, dedup=None, global_distinct=False):
    key = _sb_key(plan_doc, dedup, global_distinct=global_distinct)   # caps do not enter the bound: conform_caps / cap terms / certificate share it
    hit = _SB_CACHE.get(key)
    if hit is not None:
        return copy.deepcopy(hit)
    out = _survivor_bounds_instance_compute(plan_doc, dedup, global_distinct=global_distinct)
    if len(_SB_CACHE) > 4096:
        _SB_CACHE.clear()
    _SB_CACHE[key] = copy.deepcopy(out)
    return out


def _make_distinct_count_helpers(plan_doc, K, m_maxs):
    """Build (desc_pair_fn, triple_count_fn) for distinct-survivor bounds."""
    n_st = len(plan_doc["stages"])
    box_info = [stage_box_count(plan_doc, i) for i in range(n_st)]
    box_tot = [bi[0] for bi in box_info]
    box_dims = [bi[1] for bi in box_info]
    d_cache = {}
    a_cache = {}

    def desc_pair(j, k):
        key = (j, k)
        if key not in d_cache:
            dm = stage_rect_descendant_bound(plan_doc, j, k, L_box_dims_k=box_dims[k])
            if math.isfinite(box_tot[k]):
                dm = min(dm, box_tot[k])
            d_cache[key] = dm
        return d_cache[key]

    def anc(j, k):
        key = (j, k)
        if key not in a_cache:
            a_cache[key] = stage_rect_ancestor_bound(plan_doc, j, k, L_box_dims_j=box_dims[j])
        return a_cache[key]

    def prod_m(a, b):
        p = 1.0
        for i in range(a + 1, b + 1):
            p *= m_maxs[i]
        return p

    def triple_count(j1, j2, k):
        d12 = min(prod_m(j1, j2), desc_pair(j1, j2))
        d2k = min(prod_m(j2, k), desc_pair(j2, k))
        best = math.inf
        if math.isfinite(K[j1]) and K[j1] < 1e290:
            best = min(best, K[j1] * prod_m(j1, k), K[j1] * d12 * d2k)
        if math.isfinite(K[j2]) and K[j2] < 1e290:
            a12 = anc(j1, j2)
            if math.isfinite(a12):
                best = min(best, K[j2] * a12 * d2k)
        return best

    return desc_pair, triple_count


def _survivor_bounds_instance_compute(plan_doc, dedup=None, global_distinct=False):
    from . import cert as _cert
    from . import twins_survivor as _tsurv
    plan_doc = _tsurv.q14_view(plan_doc)     # weighted plans (unchanged otherwise)
    is_dedup = effective_global_surv_dedup(dedup)
    stages = plan_doc["stages"]
    K, L, mu = stage_instance_counts(plan_doc, dedup=is_dedup, global_distinct=global_distinct)
    m_maxs = [1.0] + [float(st["bank"].get("m_max", 1) or 1) for st in stages[1:]]
    dofs = [int(st["select"]["dof"]) if "dof" in st["select"] else 4 * int(st["N"]) for st in stages]
    x_effs = [_cert.x_eff(float(st["select"]["x"]), dofs[k]) if "x" in st["select"] else _cert._flint().arb(0)
              for k, st in enumerate(stages)]
    q_arbs = [_tsurv.stage_q_arb(st, x_effs[k], dofs[k])
              if ("x" in st["select"] and (st.get("combine") or {}).get("kind") != "MAXPLUS_TRACK")
              else _cert._flint().arb(float(st["select"].get("q", 1.0))) for k, st in enumerate(stages)]
    desc_fn, triple_fn = _make_distinct_count_helpers(plan_doc, K, m_maxs) if is_dedup else (None, None)
    bnds = _tsurv.certify_survivor_bounds_arb(
        plan_doc, K, m_maxs, x_effs, dofs, q_arbs=q_arbs,
        desc_pair_fn=desc_fn, triple_count_fn=triple_fn,
    )
    out, prev = [], None
    for k, b in enumerate(bnds):
        sv = max(1e-12, float(b["Sv_hi"]))
        out.append({"k": k, "E_surv": sv, "E_eval": K[0] if k == 0 else prev * m_maxs[k], "K_full": K[k],
                    "K_inst": K[k], "L": L[k], "mu": mu[k], "q14_hi": float(b["q14_hi"]),
                    "Sv_raw": float(b["Sv_hi"]),
                    "basis": "stage0" if k == 0 else b["basis"],
                    "lemma": ("instance basis (K_0 exact, K_k = L_k mu_k): " + b["lemma"])})
        prev = sv
    return out


_FINAL_SIZE_DETAIL_CACHE = {}
_SIZE_FINAL_CACHE = {}
# Search mode of size_final_threshold (planner_rebalance joint search only; None = exact production sizing):
# {"rel_tol": float, "hint": float or None, "h": relative bracket half-width}. The sized x_fin always satisfies
# final_size_bound <= target (hi side of the bisection); it may exceed the production x_fin by <= rel_tol.
_SIZE_FINAL_SEARCH = None


def _final_size_plan_key(plan_doc):
    """Canonical SHA-256 of the plan fields entering final_size_bound / size_final_threshold (excluding caps & final x)."""
    import hashlib
    import json as _json
    red = {k: plan_doc.get(k) for k in ("box", "data", "prep", "spectra", "rng")}
    stages = plan_doc["stages"]
    n_st = len(stages)
    red_stages = []
    for idx, st in enumerate(stages):
        is_last = (idx == n_st - 1)
        red_st = {}
        for k, v in st.items():
            if k == "select":
                red_st[k] = {
                    kk: vv for kk, vv in v.items()
                    if kk != "cap" and not (is_last and kk == "x")
                }
            else:
                red_st[k] = v
        red_stages.append(red_st)
    red["stages"] = red_stages
    return hashlib.sha256(_json.dumps(red, sort_keys=True, default=str).encode()).hexdigest()


class _FinalSizeEvaluator:
    """Precomputed upstream context for fast exact final_size_bound(plan_doc, x_fin) bisection."""

    def __init__(self, plan_doc):
        from . import cert as _cert
        from . import twins_survivor as _tsurv
        plan_doc = _tsurv.q14_view(plan_doc)     # weighted plans (unchanged otherwise)
        self.plan = plan_doc
        self.stages = plan_doc["stages"]
        self.k_fin = len(self.stages) - 1
        self.K, self.L, self.mu = stage_instance_counts(plan_doc, dedup=True, global_distinct=True)
        self.m_maxs = [1.0] + [float(st["bank"].get("m_max", 1) or 1) for st in self.stages[1:]]
        self.dofs = [int(st["select"]["dof"]) if "dof" in st["select"] else 4 * int(st["N"]) for st in self.stages]
        self.x_effs_up = [
            _cert.x_eff(float(st["select"]["x"]), self.dofs[i]) if "x" in st["select"] else _cert._flint().arb(0)
            for i, st in enumerate(self.stages[:-1])
        ]
        self.q_arbs_up = [
            _cert._flint().arb(float(st["_q14_only"])) if st.get("_q14_only") is not None else
            _cert.arb_chi2_sf(self.x_effs_up[i], self.dofs[i])
            if ("x" in st["select"] and (st.get("combine") or {}).get("kind") != "MAXPLUS_TRACK")
            else _cert._flint().arb(float(st["select"].get("q", 1.0)))
            for i, st in enumerate(self.stages[:-1])
        ]
        self.desc_fn, self.triple_fn = _make_distinct_count_helpers(plan_doc, self.K, self.m_maxs)
        # Precompute upstream Sv_{k_fin - 1} once (independent of x_fin)
        if self.k_fin > 0:
            sub_plan = dict(plan_doc, stages=self.stages[:-1])
            up = _tsurv.certify_survivor_bounds_arb(
                sub_plan, self.K[:-1], self.m_maxs[:-1], self.x_effs_up, self.dofs[:-1],
                q_arbs=self.q_arbs_up, desc_pair_fn=self.desc_fn, triple_count_fn=self.triple_fn,
            )
            self.sv_prev = up[-1]["Sv_arb"]
        else:
            self.sv_prev = None
        # Precompute pair & triple structural parameters for stage k_fin (lazy p12_a for triples)
        k = self.k_fin
        self.is_mp = (self.stages[k].get("combine") or {}).get("kind") == "MAXPLUS_TRACK" or \
            self.stages[k].get("_q14_only") is not None   # union / offset-law terms only
        self.pairs = []
        self.triples = []
        self._p12_cache = {}
        self._hint_term = None   # ("pair", idx) or ("triple", idx) of last winning term for bisection fast-path
        fl = _cert._flint()
        arb = fl.arb
        self._m_prev = arb(float(self.m_maxs[k])) * self.sv_prev if k > 0 else None
        self._m_prev_hi = float(_cert.arb_hi(self._m_prev)) if self._m_prev is not None else math.inf
        if k > 0 and not self.is_mp:
            prod_m = 1.0
            for j in range(k - 1, -1, -1):
                prod_m *= self.m_maxs[j + 1]
                if ((self.stages[j].get("combine") or {}).get("kind") == "MAXPLUS_TRACK" or self.stages[j].get("_q14_only") is not None):
                    continue
                if not (math.isfinite(self.K[j]) and self.K[j] < 1e290):
                    continue
                desc = min(prod_m, self.desc_fn(j, k))
                r2 = _tsurv.stage_pair_overlap_bound(plan_doc, j, k)
                dov = 4 * _tsurv.stage_pair_overlap_rank_bound(plan_doc, j, k)
                kf_ok = (k - j >= 2 and all(self.dofs[i] >= self.dofs[i + 1] for i in range(j, k)))
                coeff_arb = arb(float(self.K[j])) * arb(float(desc))
                kf_coeff_arb = arb(float(self.K[j])) * arb(float(prod_m)) if kf_ok else None
                self.pairs.append((j, self.K[j], desc, prod_m, r2, dov, kf_ok, coeff_arb, kf_coeff_arb))
            if k >= 2:
                for j1 in range(k - 1):
                    if ((self.stages[j1].get("combine") or {}).get("kind") == "MAXPLUS_TRACK" or self.stages[j1].get("_q14_only") is not None):
                        continue
                    for j2 in range(j1 + 1, k):
                        if ((self.stages[j2].get("combine") or {}).get("kind") == "MAXPLUS_TRACK" or self.stages[j2].get("_q14_only") is not None):
                            continue
                        tc = self.triple_fn(j1, j2, k)
                        if not (math.isfinite(tc) and tc < 1e290):
                            continue
                        rho3 = _tsurv.stage_split3_overlap_bound(plan_doc, j1, j2, k)
                        r12 = _tsurv.stage_pair_overlap_bound(plan_doc, j1, j2)
                        dov12 = 4 * _tsurv.stage_pair_overlap_rank_bound(plan_doc, j1, j2)
                        kf3_ok = (self.dofs[j1] >= self.dofs[j2] >= self.dofs[k])
                        if rho3 < 1.0 - 1e-6 or kf3_ok:
                            self.triples.append((j1, j2, tc, rho3, r12, dov12, kf3_ok, arb(float(tc))))

    def _get_p12(self, j1, j2, r12, dov12):
        key = (j1, j2)
        p12_a = self._p12_cache.get(key)
        if p12_a is None:
            from . import twins_survivor as _tsurv
            p12_a = _tsurv.arb_pair_tail_upper(
                self.x_effs_up[j1], self.x_effs_up[j2],
                self.dofs[j1], self.dofs[j2],
                rho2_upper=r12, n_bins=64, d_ov_max=dov12,
            )
            self._p12_cache[key] = p12_a
        return p12_a

    def eval_le_target(self, x_fin, target, n_bins=128):
        """Exact boolean predicate equivalent to `eval_detail(x_fin, n_bins)['bound'] <= target`.

        Short-circuits as soon as ANY proven arb upper-bound term is <= target, evaluates O(1) terms
        (union, Q14, Ky Fan, marginals) first, tests the last winning term next, and prunes pair/triple
        terms whose rigorous sigma=0 independence lower bound already exceeds target.
        """
        from . import cert as _cert
        from . import twins_survivor as _tsurv
        fl = _cert._flint()
        arb = fl.arb
        k = self.k_fin
        dof_k = self.dofs[k]
        xk = _cert.x_eff(float(x_fin), dof_k)
        qk_arb = _cert.arb_chi2_sf(xk, dof_k)
        Lk = self.L[k] if k > 0 else self.K[0]
        if math.isfinite(Lk) and Lk < 1e290:
            if float(_cert.arb_hi(arb(float(Lk)) * qk_arb)) <= target:
                return True
        if k == 0:
            return False
        if self._m_prev_hi <= target:
            return True
        if self.is_mp:
            return False
        # 1. O(1) Ky Fan chains & pair marginals first
        qk_hi = _cert.arb_hi(qk_arb)
        for j, Kj, desc, prod_m, r2, dov, kf_ok, coeff_arb, kf_coeff_arb in self.pairs:
            q_min = self.q_arbs_up[j] if _cert.arb_hi(self.q_arbs_up[j]) <= qk_hi else qk_arb
            if _cert.arb_hi(coeff_arb * q_min) <= target:
                return True
            if kf_ok:
                p_kf = _tsurv.arb_kyfan_chain_upper(self.x_effs_up[j:] + [xk], self.dofs[j:])
                if _cert.arb_hi(kf_coeff_arb * p_kf) <= target:
                    return True
        for j1, j2, tc, rho3, r12, dov12, kf3_ok, tc_arb in self.triples:
            if kf3_ok:
                p_kf3 = _tsurv.arb_kyfan_chain_upper(
                    [self.x_effs_up[j1], self.x_effs_up[j2], xk],
                    [self.dofs[j1], self.dofs[j2], dof_k],
                )
                if _cert.arb_hi(tc_arb * p_kf3) <= target:
                    return True

        def _test_pair(idx):
            j, Kj, desc, prod_m, r2, dov, kf_ok, coeff_arb, _ = self.pairs[idx]
            if _cert.arb_lo(coeff_arb * self.q_arbs_up[j] * qk_arb) * 0.99 > target:
                return False
            c_lo = _cert.arb_lo(coeff_arb)
            cut = (target / c_lo) * 1.0001 if c_lo > 0.0 else None
            p_jk = _tsurv.arb_pair_tail_upper(
                self.x_effs_up[j], xk, self.dofs[j], dof_k,
                rho2_upper=r2, n_bins=n_bins, d_ov_max=dov, cutoff=cut,
            )
            return _cert.arb_hi(coeff_arb * p_jk) <= target

        def _test_triple(idx):
            j1, j2, tc, rho3, r12, dov12, kf3_ok, tc_arb = self.triples[idx]
            if not (rho3 < 1.0 - 1e-6):
                return False
            if _cert.arb_lo(tc_arb * self.q_arbs_up[j1] * self.q_arbs_up[j2] * qk_arb) * 0.99 > target:
                return False
            p12_a = self._get_p12(j1, j2, r12, dov12)
            if _cert.arb_lo(tc_arb * p12_a * qk_arb) * 0.99 > target:
                return False
            p3 = _tsurv.arb_split3_tail_upper(
                self.x_effs_up[j1], self.x_effs_up[j2], xk,
                self.dofs[j1], self.dofs[j2], dof_k,
                rho12_upper=r12, rho3_upper=rho3, d_ov12_max=dov12,
                n_bins=min(96, n_bins), p12_arb=p12_a,
            )
            return _cert.arb_hi(tc_arb * p3) <= target

        # 2. Try last winning term first (bisection fast-path)
        hint = self._hint_term
        if hint is not None:
            kind_h, idx_h = hint
            if kind_h == "pair" and idx_h < len(self.pairs) and _test_pair(idx_h):
                return True
            if kind_h == "triple" and idx_h < len(self.triples) and _test_triple(idx_h):
                return True

        # 3. Remaining pairs, then remaining split3 triples
        for idx in range(len(self.pairs)):
            if hint == ("pair", idx):
                continue
            if _test_pair(idx):
                self._hint_term = ("pair", idx)
                return True
        for idx in range(len(self.triples)):
            if hint == ("triple", idx):
                continue
            if _test_triple(idx):
                self._hint_term = ("triple", idx)
                return True
        return False

    def eval_detail(self, x_fin, n_bins=128):
        from . import cert as _cert
        from . import twins_survivor as _tsurv
        fl = _cert._flint()
        arb = fl.arb
        k = self.k_fin
        dof_k = self.dofs[k]
        xk = _cert.x_eff(float(x_fin), dof_k)
        qk_arb = _cert.arb_chi2_sf(xk, dof_k)
        qk = float(_cert.arb_hi(qk_arb))
        Lk = self.L[k] if k > 0 else self.K[0]
        if math.isfinite(Lk) and Lk < 1e290:
            union_arb = arb(float(Lk)) * qk_arb
            union = float(_cert.arb_hi(union_arb))
        else:
            union_arb = arb(1e300)
            union = math.inf
        if k == 0:
            return {
                "bound": union, "union": union, "distinct": union, "q_fin": qk, "L_fin": Lk,
                "basis": "stage0", "lemma": "stage-0 exact bank union K_0 Q(x'_0)",
            }
        sv_best = union_arb
        sv_best_hi = float(_cert.arb_hi(sv_best))
        basis = "L_box"
        lemma = "final-stage global box union L_fin Q(x'_fin)"
        if self._m_prev_hi < sv_best_hi:
            sv_best = self._m_prev
            sv_best_hi = self._m_prev_hi
            basis = "q14"
            lemma = "Q14 bound m_k Sv_{k-1}"
        if not self.is_mp:
            # Evaluate O(1) Ky Fan chains first to tighten sv_best before expensive pair/split3 quadrature
            for j, Kj, desc, prod_m, r2, dov, kf_ok, coeff_arb, kf_coeff_arb in self.pairs:
                if kf_ok:
                    p_kf = _tsurv.arb_kyfan_chain_upper(self.x_effs_up[j:] + [xk], self.dofs[j:])
                    cand_kf = kf_coeff_arb * p_kf
                    cand_kf_hi = float(_cert.arb_hi(cand_kf))
                    if cand_kf_hi < sv_best_hi:
                        sv_best = cand_kf
                        sv_best_hi = cand_kf_hi
                        basis = f"kyfan({j}..{k})"
                        lemma = f"Ky Fan / Karamata multi-stage Chernoff bound (stages {j}..{k}, arb)"
            for j1, j2, tc, rho3, r12, dov12, kf3_ok, tc_arb in self.triples:
                if kf3_ok:
                    p_kf3 = _tsurv.arb_kyfan_chain_upper(
                        [self.x_effs_up[j1], self.x_effs_up[j2], xk],
                        [self.dofs[j1], self.dofs[j2], dof_k],
                    )
                    cand_kf3 = tc_arb * p_kf3
                    cand_kf3_hi = float(_cert.arb_hi(cand_kf3))
                    if cand_kf3_hi < sv_best_hi:
                        sv_best = cand_kf3
                        sv_best_hi = cand_kf3_hi
                        basis = f"kyfan3({j1},{j2},{k})"
                        lemma = f"Ky Fan / Karamata 3-stage Chernoff bound (stages {j1},{j2},{k}, arb)"
            for idx, (j, Kj, desc, prod_m, r2, dov, kf_ok, coeff_arb, _) in enumerate(self.pairs):
                if _cert.arb_lo(coeff_arb * self.q_arbs_up[j] * qk_arb) * 0.99 > sv_best_hi:
                    continue
                c_lo = _cert.arb_lo(coeff_arb)
                cut = (sv_best_hi / c_lo) * 1.0001 if (c_lo > 0.0 and math.isfinite(sv_best_hi)) else None
                p_jk = _tsurv.arb_pair_tail_upper(
                    self.x_effs_up[j], xk, self.dofs[j], dof_k,
                    rho2_upper=r2, n_bins=n_bins, d_ov_max=dov, cutoff=cut,
                )
                cand = coeff_arb * p_jk
                cand_hi = float(_cert.arb_hi(cand))
                if cand_hi < sv_best_hi:
                    sv_best = cand
                    sv_best_hi = cand_hi
                    self._hint_term = ("pair", idx)
                    basis = f"pair({j}->{k})"
                    lemma = (f"correlated SVD-monotone pair bound (ancestor {j} -> {k}, "
                             f"rho^2 <= {r2:.4g}, distinct descendants <= {desc:.4g}, arb)")
            for idx, (j1, j2, tc, rho3, r12, dov12, kf3_ok, tc_arb) in enumerate(self.triples):
                if rho3 < 1.0 - 1e-6:
                    if _cert.arb_lo(tc_arb * self.q_arbs_up[j1] * self.q_arbs_up[j2] * qk_arb) * 0.99 > sv_best_hi:
                        continue
                    p12_a = self._get_p12(j1, j2, r12, dov12)
                    if _cert.arb_lo(tc_arb * p12_a * qk_arb) * 0.99 > sv_best_hi:
                        continue
                    p3 = _tsurv.arb_split3_tail_upper(
                        self.x_effs_up[j1], self.x_effs_up[j2], xk,
                        self.dofs[j1], self.dofs[j2], dof_k,
                        rho12_upper=r12, rho3_upper=rho3, d_ov12_max=dov12,
                        n_bins=min(96, n_bins), p12_arb=p12_a,
                    )
                    cand3 = tc_arb * p3
                    cand3_hi = float(_cert.arb_hi(cand3))
                    if cand3_hi < sv_best_hi:
                        sv_best = cand3
                        sv_best_hi = cand3_hi
                        self._hint_term = ("triple", idx)
                        basis = f"split3({j1},{j2}->{k})"
                        lemma = (f"exact 3-stage split-data bound (stages {j1},{j2} -> {k}, "
                                 f"rho3 <= {rho3:.4g}, triples <= {tc:.4g}, arb)")
        dist = sv_best_hi
        bnd = min(union, dist)
        return {
            "bound": bnd, "union": union, "distinct": dist, "q_fin": qk, "L_fin": Lk,
            "basis": basis, "lemma": lemma,
        }


def final_size_bound_detail(plan_doc, x_fin=None):
    """Detailed rigorous final-stage false-alarm bound P0(>= 1 final survivor) <= min(L_fin Q(x'_fin),
    E0 #distinct final survivors), using arb-guarded x_eff and sharpenings 2(a)-2(d)."""
    st = plan_doc["stages"][-1]["select"]
    x_use = float(st["x"]) if x_fin is None else float(x_fin)
    pkey = _final_size_plan_key(plan_doc)
    dkey = (pkey, x_use)
    hit = _FINAL_SIZE_DETAIL_CACHE.get(dkey)
    if hit is not None:
        return copy.deepcopy(hit)
    ev = _FinalSizeEvaluator(plan_doc)
    det = ev.eval_detail(x_use)
    if len(_FINAL_SIZE_DETAIL_CACHE) > 4096:
        _FINAL_SIZE_DETAIL_CACHE.clear()
    _FINAL_SIZE_DETAIL_CACHE[dkey] = copy.deepcopy(det)
    return det


def final_size_bound(plan_doc, x_fin=None):
    """Rigorous final-stage false-alarm bound: P0(some final-stage survivor) <= min(L_fin Q(x'_fin), E0 #distinct final survivors)
    (arb-guarded tails, mu = 1: distinct lattice points, valid for any executor).
    Returns (bound, union, distinct, q_fin)."""
    d = final_size_bound_detail(plan_doc, x_fin=x_fin)
    return d["bound"], d["union"], d["distinct"], d["q_fin"]


def size_final_threshold(plan_doc, alpha=None, raise_only=False, rel_tol=1e-7, target_margin=1e-4):
    """Size the final stage's union_final threshold x_fin by bisection so that
        final_size_bound(plan_doc, x_fin) <= (1 - CAP_SIZE_SHARE) * alpha * (1 - target_margin)
    with the arb-guarded x_eff. Replaces the old trials = B L max(1, fd L^2) heuristic.

    Skips MAXPLUS_TRACK and non-union_final selectors. If raise_only=True, leaves x_fin unchanged whenever the
    current threshold already satisfies the bound (never lowers a design's threshold).
    Mutates plan_doc['stages'][-1]['select']['x'] in place and returns (old_x, new_x, detail).
    """
    fin = plan_doc["stages"][-1]
    sel = fin.get("select") or {}
    if sel.get("kind") != "union_final":
        return None, None, None
    if (fin.get("combine") or {}).get("kind") == "MAXPLUS_TRACK":
        return float(sel.get("x", 0.0)), float(sel.get("x", 0.0)), None
    alpha = _alpha_of(plan_doc) if alpha is None else float(alpha)
    target = (1.0 - CAP_SIZE_SHARE) * alpha * (1.0 - target_margin)
    old_x = float(sel.get("x", 0.0))
    dof = int(sel["dof"]) if "dof" in sel else 4 * int(fin["N"])

    search = _SIZE_FINAL_SEARCH if (_SIZE_FINAL_SEARCH is not None and not raise_only) else None
    if search is not None:
        rel_tol = float(search.get("rel_tol", rel_tol))
    pkey = _final_size_plan_key(plan_doc)
    ckey = (pkey, float(alpha), bool(raise_only), float(old_x) if raise_only else None, float(rel_tol), float(target_margin),
            "search" if search is not None else None)
    hit = _SIZE_FINAL_CACHE.get(ckey)
    if hit is not None:
        new_x, updated, det = hit
        if updated:
            sel["x"] = float(new_x)
        return old_x, float(new_x), copy.deepcopy(det)

    def _store(new_x, updated, det):
        if len(_SIZE_FINAL_CACHE) > 4096:
            _SIZE_FINAL_CACHE.clear()
        _SIZE_FINAL_CACHE[ckey] = (float(new_x), bool(updated), copy.deepcopy(det))
        if len(_FINAL_SIZE_DETAIL_CACHE) > 4096:
            _FINAL_SIZE_DETAIL_CACHE.clear()
        _FINAL_SIZE_DETAIL_CACHE[(pkey, float(new_x))] = copy.deepcopy(det)
        return old_x, float(new_x), det

    ev = _FinalSizeEvaluator(plan_doc)
    if search is not None and search.get("hint"):
        # narrow bracket around the previous search point's x_fin; falls through to the full bracket when it misses
        xh, h = float(search["hint"]), float(search.get("h", 0.01))
        hi, lo = xh * (1.0 + h), xh * (1.0 - h)
        if ev.eval_le_target(hi, target) and not ev.eval_le_target(lo, target):
            for _ in range(60):
                if hi - lo <= rel_tol * max(1.0, hi):
                    break
                mid = 0.5 * (lo + hi)
                if ev.eval_le_target(mid, target):
                    hi = mid
                else:
                    lo = mid
            search["hint"] = hi
            sel["x"] = float(hi)
            return old_x, float(hi), None
    if raise_only and old_x > 0.0:
        if ev.eval_le_target(old_x, target):
            d0 = ev.eval_detail(old_x)
            return _store(old_x, False, d0)
    # Upper bracket: if L_fin is finite, the pure union threshold L_fin * Q(x_eff(x)) <= target is a rigorous upper bound
    from . import cert as _cert
    Lk = ev.L[ev.k_fin] if ev.k_fin > 0 else ev.K[0]
    if math.isfinite(Lk) and Lk > 0.0 and Lk < 1e290:
        hi = float(_cert.final_threshold(Lk, dof, target))
    else:
        # Fallback when L_fin is infinite (e.g. unrealisable bank): expand hi until bound <= target or fail closed
        hi = max(old_x, float(dof) + 20.0 * math.sqrt(float(dof)) + 40.0)
        for _ in range(80):
            if ev.eval_le_target(hi, target):
                break
            hi = hi * 1.5 + 20.0
        else:
            # Unrealisable bank (infinite bound at every x): cannot size, leave x_fin so _build_certificate fails closed
            return _store(old_x, False, ev.eval_detail(old_x))
    # Verify hi satisfies the bound (could need tiny bump if arb interval rounds slightly)
    while not ev.eval_le_target(hi, target):
        hi = hi * (1.0 + 1e-4) + 0.1
        if hi > 1e12:
            return _store(old_x, False, ev.eval_detail(old_x))
    if raise_only and old_x >= hi:
        return _store(old_x, False, ev.eval_detail(old_x))
    # Lower bracket
    if raise_only and old_x > 0.0:
        lo = old_x
    else:
        lo = max(0.0, float(_cert.final_threshold(1.0, dof, target)) * 0.5)
        if ev.eval_le_target(lo, target):
            lo = 0.0
    # Bisection (fast: uses precomputed upstream context and exact early-exit predicate in _FinalSizeEvaluator)
    for _ in range(60):
        if hi - lo <= rel_tol * max(1.0, hi):
            break
        mid = 0.5 * (lo + hi)
        if ev.eval_le_target(mid, target):
            hi = mid
        else:
            lo = mid
    # Final outward verification at hi
    if search is not None:
        search["hint"] = hi
        sel["x"] = float(hi)
        return old_x, float(hi), None
    det = ev.eval_detail(hi)
    while det["bound"] > target:
        hi = math.nextafter(hi, math.inf) * (1.0 + 1e-9)
        det = ev.eval_detail(hi)
    sel["x"] = float(hi)
    return _store(float(hi), True, det)


def survivor_bounds(plan_doc, est=None, mode="instance"):
    """Per-stage E0 #surv_box upper bounds (or price-model expectations) for caps and cap_markov terms.

    mode:
      - 'instance' (default): rigorous bounds on the executor's survivor instances (K_0 exact,
        K_k = L_k mu_k; every stage, new-data stages included); 'distinct': the same with mu = 1 (distinct survivors).
        Minimal plans without box / stage metadata fall back to 'q14' on est.
      - 'correlated_arb' (legacy, NOT a rigorous bound: continuum K_full, new-data independence):
        stage 0 / new-data stages use the planner expectation;
        refinement stages use the rigorous arb bound from twins_survivor.certify_survivor_bounds_arb
        (min of Q14, SVD-monotone pair bounds, and Ky Fan multi-stage Chernoff bounds).
      - 'q14': legacy Q14 recursion Sv_k = min(K_full,k q_k, m_max,k Sv_{k-1}) on refinement stages.
      - 'correlated': float correlated price-model expectation (not a certificate upper bound).
    """
    from . import cert as _cert
    from . import twins_select as _ts
    from . import twins_survivor as _tsurv
    if mode in ("instance", "distinct"):
        if "box" in plan_doc and all(isinstance(st.get("combine"), dict) for st in plan_doc["stages"]):
            if mode == "distinct":
                return _survivor_bounds_instance(plan_doc, dedup=True, global_distinct=True)
            return _survivor_bounds_instance(plan_doc, dedup=None, global_distinct=False)
        mode = "q14"
    est = est or estimate_plan_units(plan_doc, surv_model="correlated" if mode != "q14" else "independent")
    stages = plan_doc["stages"]
    K_fulls = [float(est["per_stage"][k].get("K_full", est["per_stage"][k]["evaluated"])) for k in range(len(stages))]
    m_maxs = [1.0] + [float(st["bank"].get("m_max", 1) or 1) for st in stages[1:]]

    if mode == "correlated":
        out = []
        for k, ps in enumerate(est["per_stage"]):
            out.append({
                "k": k, "E_surv": max(1e-12, float(ps["expected_survivors"])),
                "E_eval": float(ps["evaluated"]), "K_full": K_fulls[k],
                "basis": "correlated", "lemma": "correlated SVD survivor expectation (price model)",
            })
        return out

    if mode == "correlated_arb":
        dofs = [int(st["select"]["dof"]) if "dof" in st["select"] else 4 * int(st["N"]) for st in stages]
        x_effs = [
            _cert.x_eff(float(st["select"]["x"]), dofs[k]) if "x" in st["select"]
            else _cert._flint().arb(0)
            for k, st in enumerate(stages)
        ]
        q_arbs = [
            _tsurv.stage_q_arb(st, x_effs[k], dofs[k]) if ("x" in st["select"] and (st.get("combine") or {}).get("kind") != "MAXPLUS_TRACK")
            else _cert._flint().arb(float(st["select"].get("q", 1.0)))
            for k, st in enumerate(stages)
        ]
        bnds = _tsurv.certify_survivor_bounds_arb(plan_doc, K_fulls, m_maxs, x_effs, dofs, q_arbs=q_arbs)
        out = []
        prev = None
        for k, b in enumerate(bnds):
            if k == 0:
                sv = max(1e-12, float(b["Sv_hi"]))
                e_eval = K_fulls[0]
                basis = "planner"
                lemma = b["lemma"]
            elif stage_tests_new_data(plan_doc, k):
                e_eval = prev * m_maxs[k]
                q_k = float(_cert.arb_hi(q_arbs[k]))
                sv = max(1e-12, min(float(b["Sv_hi"]), e_eval * q_k))
                basis = "planner"
                lemma = "planner expectation (new data)"
            else:
                e_eval = prev * m_maxs[k]
                sv = max(1e-12, float(b["Sv_hi"]))
                basis = b["basis"]
                lemma = b["lemma"]
            out.append({
                "k": k, "E_surv": sv, "E_eval": e_eval, "K_full": K_fulls[k],
                "q14_hi": float(b["q14_hi"]), "basis": basis, "lemma": lemma,
            })
            prev = sv
        return out

    # mode == "q14"
    out = []
    prev = None
    for k, st in enumerate(stages):
        sel = st["select"]
        if sel.get("kind") in ("chi2_tail", "fixed", "union_final") and "x" in sel and "dof" in sel:
            q_k = _ts.chi2_sf(_ts.guarded(float(sel["x"])), int(sel["dof"]))
        else:
            q_k = float(sel.get("q", 1.0))
        if k == 0:
            e_eval = K_fulls[0]
            sv = max(1e-12, K_fulls[0] * q_k)
            basis = "planner"
        else:
            e_eval = prev * m_maxs[k]
            if stage_tests_new_data(plan_doc, k):
                sv = max(1e-12, e_eval * q_k)
                basis = "planner"
            else:
                sv = max(1e-12, min(K_fulls[k] * q_k, e_eval))
                basis = "q14"
        out.append({
            "k": k, "E_surv": sv, "E_eval": e_eval, "K_full": K_fulls[k],
            "q14_hi": sv, "basis": basis,
            "lemma": "Q14 bound min(K_k q_k, m_k Sv_{k-1})" if basis == "q14" else "planner expectation",
        })
        prev = sv
    return out


def cap_markov_terms(plan_doc, est=None, mode="instance"):
    """[(k, E_surv, cap, basis, lemma)] for every declaring cap, from survivor_bounds(..., mode=mode)."""
    sb = survivor_bounds(plan_doc, est=est, mode=mode)
    out = []
    for st in plan_doc["stages"]:
        cap = st["select"].get("cap") or {}
        per = cap.get("per_tile") or cap.get("per_cluster")
        if per and cap.get("overflow", "declare") == "declare":
            k = int(st["k"])
            out.append((k, float(sb[k]["E_surv"]), int(per), sb[k]["basis"], sb[k]["lemma"]))
    return out
