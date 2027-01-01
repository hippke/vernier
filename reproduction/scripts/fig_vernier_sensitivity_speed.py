# SPDX-License-Identifier: GPL-3.0-or-later
"""Fig. 1: sensitivity depth of a one-year directed search against single-core / single-card wall-clock time.

Vernier curves (CPU core, RTX 5060, A100, B200 projection) from injection-measured D90, markers for the published
pipelines, the lower-bound regions and the unlimited-cost ceilings. Also writes the iso-depth speed-ups quoted in the
caption and in the benchmark table (vernier_sensitivity_speed_speedups.json).
Inputs: data/benchmark/*, data/bounds/*. Output: $VERNIER_PAPER_OUT/vernier_sensitivity_speed.{pdf,png}."""
import paperpaths as P
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from scipy.interpolate import LSQUnivariateSpline

R = P.DATA + "/"
DATA_PATH = R + "benchmark/wall_model.json"
VCURVE_PATH = R + "benchmark/certified_curve_points.json"
import os as _osv
# Smooth fit of the measured Vernier curve (smooth_fit.py): MONEY_FIT=A|B|C|points; variants written with a suffix
FIT = _osv.environ.get("MONEY_FIT", "A")
_suf = "" if FIT == _osv.environ.get("MONEY_FIT_DEFAULT", "A") else "_" + FIT
OUT_PNG = P.out("vernier_sensitivity_speed" + _suf + ".png")
OUT_PDF = P.out("vernier_sensitivity_speed" + _suf + ".pdf")
XMAX, YMAX, TLAB_Y = 1e9, 145.0, 3.2

PT = 1.0 / 72.27
TEXTWIDTH = 523.5307 * PT
FS = 10.0

plt.rcParams.update({
    "text.usetex": True,
    "text.latex.preamble": r"\usepackage{txfonts}",
    "font.family": "serif",
    "font.size": FS,
    "axes.labelsize": FS,
    "xtick.labelsize": FS,
    "ytick.labelsize": FS,
    "legend.fontsize": FS,
    "pdf.fonttype": 42,
    "text.color": "k",
    "axes.edgecolor": "k",
    "axes.labelcolor": "k",
    "xtick.color": "k",
    "ytick.color": "k",
})

TOP_IMP, TOP_ACH = 143.0, 141.0
W = json.load(open(DATA_PATH))
VC = json.load(open(VCURVE_PATH))

lg = np.linspace(-6.0, 14.0, 1601)
C = 10.0 ** lg


def xy(pts):
    return np.array([p[0] for p in pts], float), np.array([p[1] for p in pts], float)


c_imp, d_imp = xy(W["impossible"])
Duni = np.minimum(np.interp(lg, np.log10(c_imp), d_imp, left=0.0, right=TOP_IMP), TOP_IMP)


def smooth_mid(rows, dk=0.75):
    pts = sorted([p[:2] for p in rows])
    cor = []
    best = -1.0
    for c_, d_ in pts:
        if d_ > best + 1e-9:
            if cor and c_ <= cor[-1][0] * (1.0 + 1e-12):
                cor[-1] = (cor[-1][0], d_)
            else:
                cor.append((c_, d_))
            best = d_
    cor = np.array(cor)
    lcr = np.log10(cor[:, 0])
    Dc = cor[:, 1]
    xm = np.r_[lcr[0], 0.5 * (lcr[:-1] + lcr[1:]), lcr[-1]]
    ym = np.r_[Dc[0], Dc[:-1], Dc[-1]]
    w = np.diff(lcr)
    w = np.r_[w.min(), w, w.min()]
    kn = np.arange(np.ceil(xm[0] / dk) * dk + dk, xm[-1] - dk / 2.0, dk)
    sp = LSQUnivariateSpline(xm, np.log(ym), kn, w=np.sqrt(w / w.mean()), k=3)
    y = np.where(lg < lcr[0], np.nan, np.exp(sp(np.clip(lg, lcr[0], lcr[-1]))))
    y = np.minimum(np.fmax.accumulate(np.nan_to_num(y, nan=0.0)), Dc.max())
    return np.where(lg < lcr[0], 0.0, y)


# converted with the measured machine ratio (geometric mean of the kernel price ratios, same code) MACH, about +-25 %.
MACH = 0.79
def _mach(rows):
    return [[r[0] * MACH] + list(r[1:]) for r in rows]
W["proven_time_opt"] = _mach(W["proven_time_opt"])
for _k in list(W["models"]):
    W["models"][_k] = _mach(W["models"][_k])
for _m in W["markers"]:
    for _f in ("core_h", "pub_core_h"):
        if _m.get(_f):
            _m[_f] = _m[_f] * MACH
Dr = smooth_mid(W["proven_time_opt"])

import sys as _sys; _sys.path.insert(0, P.HERE); import cond_bounds as _cb
Duni = _cb.impossible(2, lg)
fig, ax = plt.subplots(figsize=(TEXTWIDTH, 4.0))
ax.fill_between(C, Duni, 170.0, color="0.80", lw=0)

h = []
ax.plot(C, Duni, "k--", lw=1.5)
import sys
sys.path.insert(0, P.HERE)
import cond_bounds
_COND = []
for _k, (_D, _lab, _ls, _col) in {**cond_bounds.d1_curves(2, lg), **cond_bounds.curves(2, lg)}.items():
    ax.plot(C, _D, color=_col, lw=1.0, ls=_ls)
    _COND.append(np.asarray(_D, float))

MOD = W["models"]
for key, col, lab in ():
    fr = MOD[key]
    y = smooth_mid(fr)
    lo, hi = np.log10(min(p[0] for p in fr)), np.log10(max(p[0] for p in fr))
    # Fully coherent: draw only coherent spans >= 5 d, the range used in practice by directed fully coherent searches
    # (S5 Cas A 12 d, Abadie et al. 2010; S6 nine SNRs 5.3-25.3 d, Aasi et al. 2015); shorter spans are never run
    if key == "model_fully_coherent_steiner":
        import re as _re
        _t5 = [p[0] for p in fr if float(_re.search(r"T=([0-9.]+) ?d", p[2]).group(1)) >= 5.0]
        lo = np.log10(min(_t5))
    y = np.where((lg >= lo) & (lg <= hi), y, np.nan)
    h += ax.plot(C, y, color=col, lw=1.1, label=lab)

# Published competitor markers (no implementation stars)
MK = {m["key"]: m for m in W["markers"]}
sty = [
    ("Einstein@Home GCT + 4", "C2", "D", 5.5, None),
    ("Einstein@Home GCT, 15-d", "C2", "D", 3.5, None),
    ("Weave (LVK O4a", "C0", "s", 5.5, None),
    ("Weave, Vela Jr", "C0", "s", 3.5, None),
    ("Viterbi HMM", "C4", "^", 5.5, r"Viterbi (re-implemented)"),
    ("BSD FrequencyHough", "C5", "o", 5.5, r"FrequencyHough (re-implemented)"),
]
OFFICIAL = {m["key"]: m for m in json.load(open(R + "benchmark/public_code_markers.json"))["markers"]}
for _k, _m in OFFICIAL.items():
    if "GPU" not in _k and _m.get("fig2_core_h"):
        _m["fig2_core_h"] = _m["fig2_core_h"] * MACH
OPEN_RE = ("Viterbi HMM", "BSD FrequencyHough")
OFFICIAL_STY = [
    ("Viterbi (public code)", "C4", "^", r"Viterbi (public code)"),
    ("FrequencyHough (public code, CPU)", "C5", "o", r"FrequencyHough (public code, CPU)"),
]
for key, col, mk, ms, lab in sty:
    m = MK[key]
    if key in OPEN_RE:
        continue
    ax.plot(m["core_h"], m["D90"], ls="none", marker=mk, ms=ms, color=col,
            markeredgecolor="k", markeredgewidth=0.4, zorder=5)
    if m.get("show_pub_open") and m.get("pub_core_h"):
        ax.plot(m["pub_core_h"], m["D90"], ls="none", marker=mk, ms=4.0,
                markerfacecolor="none", markeredgecolor=col, markeredgewidth=0.8, zorder=5)
    if lab:
        h.append(Line2D([], [], ls="none", marker=mk, ms=5.5, color=col,
                        markeredgecolor="k", markeredgewidth=0.4, label=lab))

for _k, _col, _mk, _lab in OFFICIAL_STY:
    _m = OFFICIAL[_k]
    ax.plot(_m["fig2_core_h"], _m["D90"], ls="none", marker=_mk, ms=5.5, color=_col,
            markeredgecolor="k", markeredgewidth=0.4, zorder=6)


PYS = json.load(open(R + "benchmark/pystoch_marker.json"))["markers"][0]
PYS["fig2_core_h"] = PYS["fig2_core_h"] * MACH
ax.plot(PYS["fig2_core_h"], PYS["D90"], ls="none", marker="P", ms=6.5, color="C8",
        markeredgecolor="k", markeredgewidth=0.4, zorder=6)

_wv = MK["Weave (LVK O4a"]
_fhc = OFFICIAL["FrequencyHough (public code, CPU)"]
_eah = MK["Einstein@Home GCT + 4"]
ax.text(_eah["core_h"], _eah["D90"] + 5.0, "Einstein@Home", ha="center", va="bottom", color="C2",
        bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none"))
_vit = OFFICIAL["Viterbi (public code)"]
ax.text(_wv["core_h"] / 1.6, _wv["D90"], "Weave", ha="right", va="center", color="C0")
ax.text(_fhc["fig2_core_h"] * 1.8, _fhc["D90"], "FrequencyHough", ha="left", va="center", color="C5")
ax.text(_vit["fig2_core_h"], _vit["D90"] + 2.5, "Viterbi", ha="center", va="bottom", color="C4")
ax.text(PYS["fig2_core_h"] * 1.8, PYS["D90"], "PyStoch", ha="left", va="center", color="C8")

# Measured Vernier CPU curve (replaces the stars; strictly cert-faithful points only)
def _has_lazy_zoom_final(p):
    if p.get("final_stage_broken_plan3"):
        return True
    if any("PLAN-3" in str(f) for f in p.get("flags", [])):
        return True
    pp = p.get("plan_path")
    if pp:
        try:
            pl = json.load(open(pp))
            sp_by_id = {s["id"]: s for s in pl.get("spectra", [])}
            last = pl["stages"][-1]
            sp = sp_by_id.get(last.get("spectra"), {})
            if sp.get("kind") == "zoom" and bool(sp.get("lazy")):
                return True
        except Exception:
            pass
    return False


def _strict_faithful(p, exclude_lazy_zoom=False):
    if p.get("cert_faithful") is False:
        return False
    if exclude_lazy_zoom and _has_lazy_zoom_final(p):
        return False
    fl = p.get("flags", [])
    if p.get("decode_error") or p.get("e2e_error"):
        return False
    if any(f.startswith("plan_undercounts_cert") for f in fl):
        return False
    if any(f in ("plan_decode_error", "e2e_error", "zero_stage0_survivors_anomaly", "final stage broken (PLAN-3)") for f in fl):
        return False
    return True


def _pareto_wall(pts, exclude_lazy_zoom=False):
    cand = [p for p in pts if _strict_faithful(p, exclude_lazy_zoom=exclude_lazy_zoom) and p.get("core_h", 0) > 0 and p.get("D_cert", 0) > 0]
    cand.sort(key=lambda p: (float(p["core_h"]), -float(p["D_cert"])))
    out, best = [], -1.0
    for p in cand:
        if float(p["D_cert"]) > best + 1e-9:
            out.append(p)
            best = float(p["D_cert"])
    return out


_wc = []
for _l in open(R + "benchmark/wallclock_design_rows.jsonl"):
    _r = json.loads(_l)
    if "k1_endpoint" in (_r.get("selected_half_decades_h") or []) or not _r.get("wc_core_h"):
        continue
    _rel = float(_r.get("wc_ci95_pct") or 0.0) / 100.0
    _wc.append({"id": _r["id"], "core_h": _r["wc_core_h"], "D_cert": _r["D"], "method": "e2e_tile_slice", "cert_faithful": True,
                "flags": [], "core_h_ci95": [_r["wc_core_h"] * (1 - _rel), _r["wc_core_h"] * (1 + _rel)], "ram_59gib_ok": True})
vpts = _pareto_wall([p for p in VC["points"] if p.get("ram_59gib_ok", True)] + _wc)
# (certified depth) are kept only above that range
D_MEAS_MAX = 136.0
vpts = [p for p in vpts if float(p["D_cert"]) > D_MEAS_MAX]
# is empty); the 20-Dec certified-depth points (old certificate) are dropped
vpts = []
if vpts:
    vx = np.array([p["core_h"] for p in vpts], float)
    vy = np.array([p["D_cert"] for p in vpts], float)
    vx_lo = np.array([(p.get("core_h_ci95") or [p["core_h"], p["core_h"]])[0] for p in vpts], float)
    vx_hi = np.array([(p.get("core_h_ci95") or [p["core_h"], p["core_h"]])[1] for p in vpts], float)
    is_e2e = np.array([p["method"] in ("e2e_full", "e2e_tile_sample", "e2e_tile_slice") for p in vpts], bool)

    VCOL = "#c62828"
    ax.plot(vx, vy, color=VCOL, lw=1.6, ls=(0, (4, 2)), zorder=8)
    xerr = np.vstack([
        np.where(vx_lo > 0, np.maximum(0.0, vx - vx_lo), 0.0),
        np.where(vx_hi > vx, vx_hi - vx, 0.0),
    ])
    ax.errorbar(vx, vy, xerr=xerr, fmt="none", ecolor=VCOL, elinewidth=0.8, capsize=0, zorder=8)
    if np.any(is_e2e):
        ax.plot(vx[is_e2e], vy[is_e2e], ls="none", marker="o", ms=4.2, color=VCOL,
                markeredgecolor="k", markeredgewidth=0.4, zorder=9)
    if np.any(~is_e2e):
        ax.plot(vx[~is_e2e], vy[~is_e2e], ls="none", marker="o", ms=4.2, markerfacecolor="white",
                markeredgecolor=VCOL, markeredgewidth=1.0, zorder=9)
    h.append(Line2D([], [], color=VCOL, lw=1.6, ls=(0, (4, 2)), marker="o", ms=4.2, markerfacecolor=VCOL,
                    markeredgecolor="k", markeredgewidth=0.4, label=r"Vernier, certified depth"))

# injections on gapped O3 benchmark data; lower envelope in (time, D90)
MEAS_PATH = R + "benchmark/cpu_measured_d90.json"
import os as _os2
if _os2.path.isfile(MEAS_PATH):
    _mp = json.load(open(MEAS_PATH))["points"]
    _d25 = R + "not_included/old_cpu_points_b.json"
    if False and _os2.path.isfile(_d25):
        _mp = _mp + json.load(open(_d25))["points"]
    _mp = sorted(_mp, key=lambda p: p["core_h"])
    _env, _best = [], -1.0
    for p in _mp:
        if p["D90"] > _best:
            _env.append(p); _best = p["D90"]
    mx = np.array([p["core_h"] for p in _env]); my = np.array([p["D90"] for p in _env])
    mlo = np.array([p["D90_ci95"][0] for p in _env]); mhi = np.array([p["D90_ci95"][1] for p in _env])
    MCOL = "#c62828"
    if FIT == "points":
        ax.plot(mx, my, color=MCOL, lw=2.1, zorder=9)
        ax.errorbar(mx, my, yerr=np.vstack([my - mlo, mhi - my]), fmt="none", ecolor=MCOL, elinewidth=0.9, capsize=1.5, zorder=9)
        ax.plot(mx, my, ls="none", marker="D", ms=4.0, color=MCOL, markeredgecolor="k", markeredgewidth=0.4, zorder=10)
        h.append(Line2D([], [], color=MCOL, lw=2.1, marker="D", ms=4.0, markerfacecolor=MCOL, markeredgecolor="k",
                        markeredgewidth=0.4, label=r"Vernier, measured $D_{90}$ (O3 gaps)"))
    else:
        import smooth_fit as _sf
        _f = _sf.FITS[FIT](mx, my, mlo, mhi)
        _xs = np.linspace(np.log10(mx.min()), np.log10(mx.max()), 600)
        ax.plot(10.0 ** _xs, _f(_xs), color=MCOL, lw=2.1, zorder=9)
        CURVES = {"EPYC CPU": (_xs, _f(_xs), MCOL)}
        ax.errorbar(mx, my, yerr=np.vstack([my - mlo, mhi - my]), fmt="none", ecolor=MCOL, alpha=0.3, elinewidth=0.6,
                    capsize=0, zorder=8)
        ax.plot(mx, my, ls="none", marker="D", ms=2.8, color=MCOL, alpha=0.35, markeredgewidth=0, zorder=8)


# iso-depth speed-up S = t_code / t_Vernier at the code's D90 (Vernier interpolated). Marker = (S x t_EPYC curve(D90), D90):
# assumes S carries over from the 4-month box to the 1-year problem (caption).
KAG_PATH = R + "benchmark/kaggle_markers.json"
if _os2.path.isfile(KAG_PATH):
    _kp = json.load(open(KAG_PATH))["points"]
    _KSTY = {"Koda (1st)": ("#37474f", "s", r"Kaggle \#1 Koda"), "PreferredWave (2nd)": ("#ad1457", "D", r"Kaggle \#2 PreferredWave"),
             "MC Digital PyFstat (8th)": ("#558b2f", "^", "Kaggle \\#8\nPyFstat")}
    for _code, (_col, _mk, _lab) in _KSTY.items():
        _pts = sorted([q for q in _kp if q["code"] == _code], key=lambda q: q["D90"])
        if not _pts:
            continue
        _kx = np.array([q["S"] * 10.0 ** np.interp(q["D90"], my, np.log10(mx)) for q in _pts])
        _ky = np.array([q["D90"] for q in _pts])
        ax.plot(_kx, _ky, color=_col, lw=0.8, ls=(0, (1, 1.5)), zorder=6)
        ax.plot(_kx, _ky, ls="none", marker=_mk, ms=4.6 if _mk != "D" else 4.0, markerfacecolor="white",
                markeredgecolor=_col, markeredgewidth=1.0, zorder=6)
        ax.text(_kx[-1] * 1.7, _ky[-1], _lab, ha="left", va="center", color=_col,
                bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none") if "PreferredWave" in _lab else None)

# light red for comparison
SHOW_OLD_CPU = False
_OLD = [R + "not_included/old_cpu_points_a.json", R + "not_included/old_cpu_points_b.json"] if SHOW_OLD_CPU else []
_op = []
for _f in _OLD:
    if _os2.path.isfile(_f):
        _op += json.load(open(_f))["points"]
if _op:
    import smooth_fit as _sf
    _op = sorted(_op, key=lambda p: p["core_h"])
    _oenv, _ob = [], -1.0
    for p in _op:
        if p["D90"] > _ob:
            _oenv.append(p); _ob = p["D90"]
    _ox = np.array([p["core_h"] for p in _oenv]); _oy = np.array([p["D90"] for p in _oenv])
    _olo = np.array([p["D90_ci95"][0] for p in _oenv]); _ohi = np.array([p["D90_ci95"][1] for p in _oenv])
    _of = _sf.FITS["A"](_ox, _oy, _olo, _ohi)
    _oxs = np.linspace(np.log10(_ox.min()), np.log10(_ox.max()), 600)
    ax.plot(10.0 ** _oxs, _of(_oxs), color="#ef9a9a", lw=1.6, zorder=7)
    CURVES["EPYC old"] = (_oxs, _of(_oxs), "#ef9a9a")

WEDGE_PATH = R + "not_included/wedge_points.json"
SHOW_WEDGE = False
if SHOW_WEDGE and _os2.path.isfile(WEDGE_PATH):
    _wp = sorted(json.load(open(WEDGE_PATH))["points"], key=lambda p: p["core_h"])
    _wx = np.array([p["core_h"] for p in _wp]); _wy = np.array([p["D90"] for p in _wp])
    WCOL = "#c62828"
    ax.plot(_wx, _wy, color=WCOL, lw=1.3, ls=(0, (2, 1.5)), zorder=9)
    ax.plot(_wx, _wy, ls="none", marker="o", ms=3.2, markerfacecolor="white", markeredgecolor=WCOL, markeredgewidth=0.9, zorder=10)
    CURVES["wedge"] = (np.log10(_wx), _wy, WCOL)

VC4_PATH = R + "not_included/old_estimates.json"  # stars dropped: replaced by re-timed designs
import os as _os
if vpts and _os.path.isfile(VC4_PATH):
    _vc4 = json.load(open(VC4_PATH))["points"]
    _sx, _sy = [], []
    for p in vpts:
        q = _vc4.get(p["id"])
        if q and q.get("core_h", 0) > 0:
            _sx.append(float(q["core_h"]))
            _sy.append(float(p["D_cert"]))
    if _sx:
        ax.plot(_sx, _sy, ls="none", marker="*", ms=9.0, color="#ffd600", markeredgecolor="k",
                markeredgewidth=0.5, zorder=11)
        h.append(Line2D([], [], ls="none", marker="*", ms=9.0, color="#ffd600", markeredgecolor="k",
                        markeredgewidth=0.5, label=r"Vernier, older code (partly estimated)"))

GPU_VCURVE_PATH = R + "not_included/old_gpu_curve.json"
import os
if os.path.isfile(GPU_VCURVE_PATH):
    GVC = json.load(open(GPU_VCURVE_PATH))
    gpts = _pareto_wall(GVC.get("points", []))
    if gpts:
        gx = np.array([p["core_h"] for p in gpts], float)
        gy = np.array([p["D_cert"] for p in gpts], float)
        gx_lo = np.array([p["core_h_ci95"][0] for p in gpts], float)
        gx_hi = np.array([p["core_h_ci95"][1] for p in gpts], float)
        g_e2e = np.array([p["method"] in ("e2e_full", "e2e_tile_sample", "e2e_tile_slice") for p in gpts], bool)
        GCOL = "#6a1b9a"
        ax.plot(gx, gy, color=GCOL, lw=1.9, ls="-", zorder=8)
        gxerr = np.vstack([
            np.where(gx_lo > 0, np.maximum(0.0, gx - gx_lo), 0.0),
            np.where(gx_hi > gx, gx_hi - gx, 0.0),
        ])
        ax.errorbar(gx, gy, xerr=gxerr, fmt="none", ecolor=GCOL, elinewidth=0.7, capsize=0, zorder=8)
        if np.any(g_e2e):
            ax.plot(gx[g_e2e], gy[g_e2e], ls="none", marker="s", ms=3.8, color=GCOL,
                    markeredgecolor="k", markeredgewidth=0.4, zorder=9)
        if np.any(~g_e2e):
            ax.plot(gx[~g_e2e], gy[~g_e2e], ls="none", marker="s", ms=3.8, markerfacecolor="white",
                    markeredgecolor=GCOL, markeredgewidth=0.9, zorder=9)
        h.append(Line2D([], [], color=GCOL, lw=1.9, marker="s", ms=3.8, markerfacecolor=GCOL,
                        markeredgecolor="k", markeredgewidth=0.4, label=r"Vernier GPU (RTX 5060, measured)"))

# 95 % CI) to each upper envelope; drawn only above D_MIN; measured points shown faintly for comparison (MONEY_SHOW_PTS)
import smooth_fit as _sf
SHOW_PTS = _osv.environ.get("MONEY_SHOW_PTS", "0") == "1"


def _envelope(pts):
    pts = sorted(pts, key=lambda q: q[0])
    out, b = [], -1.0
    for q in pts:
        if q[1] > b:
            out.append(q); b = q[1]
    return np.array(out, float)   # columns: t, D, lo, hi


def _smooth_curve(env, col, name, d_min, ls="-", mk="s", w_scale=None, pts=False, d_max=None):
    t, D, lo, hi = env.T
    if w_scale is not None:   # inflate the CI (less weight) where w_scale(D) > 1
        k = w_scale(D)
        lo, hi = D - (D - lo) * k, D + (hi - D) * k
    f = _sf.fit_A(t, D, lo, hi)
    xs = np.linspace(np.log10(t.min()), np.log10(t.max()), 600)
    ys = f(xs)
    ys = np.where(ys > d_min, ys, np.nan)
    if d_max is not None:
        ys = np.where(ys <= d_max, ys, np.nan)
    ax.plot(10.0 ** xs, ys, color=col, lw=1.9, ls=ls, zorder=8.8 if name == "RTX5060" else 9)   # RTX: below its label box
    if SHOW_PTS or pts:
        sel = env[:, 1] > d_min
        ax.errorbar(env[sel, 0], env[sel, 1], yerr=np.vstack([env[sel, 1] - env[sel, 2], env[sel, 3] - env[sel, 1]]),
                    fmt="none", ecolor=col, alpha=0.3, elinewidth=0.6, capsize=0, zorder=8)
        ax.plot(env[sel, 0], env[sel, 1], ls="none", marker=mk, ms=2.8, color=col, alpha=0.35, markeredgewidth=0, zorder=8)
    CURVES[name] = (xs, ys, col)


def _rel_ci(D, rel=0.03):   # points without a CI (certified depth): +-3 % (the CPU CI at D ~ 130 is about +-4 %)
    return D * (1 - rel), D * (1 + rel)


RTX_PATH = R + "benchmark/rtx5060_points.json"
if os.path.isfile(RTX_PATH):
    _rp = json.load(open(RTX_PATH)); _rp = _rp["points"] if isinstance(_rp, dict) else _rp
    _rp = [p for p in _rp if p.get("D90") and not str(p["id"]).startswith("fr_wedge")]
    _renv = _envelope([(p["gpu_h"], p["D90"], p["D90_ci95"][0], p["D90_ci95"][1]) for p in _rp])
    _ytop = CURVES["EPYC CPU"][1]; _ytop = float(np.nanmax(_ytop[np.isfinite(_ytop)]))   # top of the CPU curve
    _smooth_curve(_renv, "#6a1b9a", "RTX5060", 10.0, mk="s", pts=True, d_max=_ytop)

USE_OLD_A100 = False
A100_PATH = R + "not_included/old_a100_points.json"
A100C_PATH = R + "not_included/old_a100_certified.json"
_apts = []
if USE_OLD_A100 and os.path.isfile(A100_PATH):
    _apts += [(p["gpu_h"], p["D90"], p["D90_ci95"][0], p["D90_ci95"][1]) for p in json.load(open(A100_PATH))["points"]]
if USE_OLD_A100 and os.path.isfile(A100C_PATH):
    _amax = max([q[1] for q in _apts] or [0.0])
    for p in json.load(open(A100C_PATH))["points"]:
        if p.get("role") != "comp_n4_it2" and p["D_cert"] > _amax:
            _apts.append((p["gpu_after_s"] / 3600.0, p["D_cert"], *_rel_ci(p["D_cert"])))
A100N_PATH = R + "benchmark/a100_points.json"
# key fix), the same 29 plans as the RTX line (final plan set), 38000 MB; fr_pt_hp25/hp35 and cl_hp65 timed on a fitted tile size
if not USE_OLD_A100 and os.path.isfile(A100N_PATH):
    _apts += [(p["gpu_h"], p["D90"], p["D90_ci95"][0], p["D90_ci95"][1]) for p in json.load(open(A100N_PATH))["points"]
              if p.get("D90") and not str(p["id"]).startswith("fr_wedge")]
A100HP50_PATH = R + "benchmark/a100_points_deep.json"
if not USE_OLD_A100 and os.path.isfile(A100HP50_PATH):
    _apts += [(p["gpu_h"], p["D90"], p["D90_ci95"][0], p["D90_ci95"][1]) for p in json.load(open(A100HP50_PATH))["points"]]
if _apts:
    ACOL = "#ef6c00"
    _aenv = _envelope(_apts)
    _smooth_curve(_aenv, ACOL, "A100", 10.0, mk="^", ls=(0, (4, 2)) if USE_OLD_A100 else "-", pts=not USE_OLD_A100)

# B200 estimate: the A100 envelope divided by the memory-bandwidth ratio B200 / A100-40GB = 8.0 / 1.555 TB/s = 5.1
BW_B200_A100 = 8.0 / 1.555
if _apts:
    _benv = _aenv.copy(); _benv[:, 0] /= BW_B200_A100
    _smooth_curve(_benv, "#00897b", "B200", 20.0, mk="^", ls=(0, (4, 2)))

# Conjecture (Appendix): phase-blind template-amplitude surrogate (PB-TAM, Sect. 4.3) work W_PB(D) at 10 operations per template
# node on the reference core's sustained 33 Gop/s, plus the Theorem S2 read floor (6 bytes per sample at 38.67 GB/s)
_bp = json.load(open(R + "bounds/pathwise_bound.json"))
_cpb = np.array(_bp["CGRID"], float)
_dpb = np.array([np.nan if v is None else float(v) for v in _bp["all"]["best"]], float)
_ok = np.isfinite(_dpb) & (_dpb > 0)
_dpb, _cpb = _dpb[_ok], _cpb[_ok]
_kp = np.r_[True, np.diff(_dpb) > 1e-6]
_dpb, _cpb = _dpb[_kp], _cpb[_kp]
_m_s2, _d_s2 = _cb.samples_of_depth()
_dfine = np.linspace(2.0, TOP_IMP, 600)
_mf = 10.0 ** np.interp(_dfine, _d_s2, np.log10(_m_s2))
_wpb = np.where(_dfine >= _dpb.min(), 10.0 ** np.interp(_dfine, _dpb, np.log10(_cpb)), 0.0)
_tpb_h = (6.0 * _mf / _cb.BW_DRAM + 10.0 * _wpb / 33.0e9) / 3600.0
_Dpb = np.minimum(np.interp(np.log10(C), np.log10(_tpb_h), _dfine, left=0.0, right=TOP_IMP), TOP_IMP)
# and the region bounded only by the weaker (conditional) bounds, in a lighter grey: lower envelope of the TAM line and
# the conditional bounds, up to the proven bound
_low = np.minimum(_Dpb, Duni)
for _D in _COND:
    _low = np.fmin(_low, np.where(np.isfinite(_D), _D, np.inf))
ax.fill_between(C, _low, Duni, color="0.89", lw=0, zorder=0)
_itop = int(np.argmax(_Dpb >= TOP_IMP - 1e-9)) if np.any(_Dpb >= TOP_IMP - 1e-9) else len(_Dpb) - 1
_Dpb = np.where(np.arange(len(_Dpb)) <= _itop, _Dpb, np.nan)
ax.plot(C, _Dpb, color="#1565c0", lw=1.5, ls=(0, (5, 2)), zorder=7)
ax.text(4.2e-2, 86.0, "TAM\nconjecture", ha="left", va="center", color="#1565c0")

for y_line in (TOP_IMP, TOP_ACH):
    ax.axhline(y_line, color="k", lw=0.6, ls=(0, (1, 2)))

_ximp = 10.0 ** np.interp(102.0, Duni[np.r_[True, np.diff(Duni) > 0]], lg[np.r_[True, np.diff(Duni) > 0]])
ax.text(np.sqrt(1e-6 * _ximp), 102.0, "impossible", ha="center", va="center", color="k")  # centred in the grey area

ax.set_xscale("log")
ax.set_xlim(1e-6, XMAX)
ax.set_ylim(0.0, YMAX)
# Top axis (cf. frontier_flops.pdf): elementary operations at the core's sustained 33 Gop/s (median of certified designs)
OPS_PER_CORE_H = 33.0e9 * 3600.0
sec = ax.secondary_xaxis("top", functions=(lambda x: x * OPS_PER_CORE_H, lambda o: o / OPS_PER_CORE_H))
from matplotlib.ticker import LogLocator as _LL, NullLocator as _NL
ax.set_xticks(10.0 ** np.arange(-6, 10))
ax.set_yticks(np.arange(0, 141, 10))
sec.set_xticks(10.0 ** np.arange(8, 24))
sec.xaxis.set_minor_locator(_NL())
sec.set_xlabel(r"computing cost (elementary operations, at $3.3\times10^{10}$ operations s$^{-1}$)")

for hrs, lab in ((1.0, r"1\,h"), (8766.0, r"1\,yr"), (8.766e6, r"1000\,yr")):
    ax.axvline(hrs, color="0.45", lw=0.7, ls=(0, (4, 3)), zorder=1)
    ax.text(hrs * 1.15, TLAB_Y, lab, ha="left", va="center", color="k")

ax.set_xlabel(r"Wall-clock time (hours)")
ax.set_ylabel(r"depth $D_{90}$ (Hz$^{-1/2}$)")
def _x_at(name, D):
    xs_, ys_, _ = CURVES[name]
    ok = np.isfinite(ys_)
    xs_, ys_ = xs_[ok], ys_[ok]
    i = int(np.argmax(ys_ >= D)) if np.any(ys_ >= D) else len(ys_) - 1   # first crossing (fits can turn over at the top)
    return 10.0 ** xs_[i]
for name, D_ in (("B200", 85.0), ("A100", 103.0), ("RTX5060", 123.0)):
    if name in CURVES:
        ax.text(_x_at(name, D_), D_, name, ha="center", va="center", color=CURVES[name][2],
                zorder=8.9 if name == "RTX5060" else 12,   # the wide RTX box must not cut the neighbouring curves (zorder 9)
                bbox=dict(boxstyle="square,pad=0.1", fc="white", ec="none"))
for name, ha, dx in ():
    if name in CURVES:
        xs_, ys_, col_ = CURVES[name]
        ok = np.isfinite(ys_)
        ax.text(10.0 ** xs_[ok][-1] * dx, ys_[ok][-1] + 1.6, name, ha=ha, va="bottom", color=col_, zorder=12,
                bbox=dict(boxstyle="square,pad=0.05", fc="white", ec="none"))
if "wedge" in CURVES:
    ax.text(1.2e4, 66.0, r"wedge $0\le n\le 7$", ha="left", va="center", color=CURVES["wedge"][2])
_xa, _yt = 2e5, 70.0
_ya = float(np.interp(np.log10(_xa), CURVES["EPYC CPU"][0], CURVES["EPYC CPU"][1]))
ax.annotate("\\textbf{Vernier}\n(this work)\nEPYC CPU, 1 core", xy=(_xa, _ya), xytext=(_xa, _yt), multialignment="center",
            ha="center", va="center", color=CURVES["EPYC CPU"][2],
            arrowprops=dict(arrowstyle="-|>", color=CURVES["EPYC CPU"][2], lw=0.8, shrinkA=2, shrinkB=3), zorder=12)
if h:
  ax.legend(handles=h, loc="upper left", bbox_to_anchor=(0.0, -0.16, 1.0, 0.0),
          mode="expand", ncol=2, frameon=False, handlelength=2.6)

for t in fig.findobj(matplotlib.text.Text):
    t.set_fontsize(FS)
for sp in ax.spines.values():
    sp.set_edgecolor("k")
for _ in range(12):
    fig.canvas.draw()
    bb = fig.get_tightbbox(fig.canvas.get_renderer())
    if abs(bb.width - TEXTWIDTH) < 1e-3:
        break
    w, h_in = fig.get_size_inches()
    fig.set_size_inches(w + TEXTWIDTH - bb.width, h_in)

fig.savefig(OUT_PDF, bbox_inches="tight", pad_inches=0.0)
fig.savefig(OUT_PNG, bbox_inches="tight", pad_inches=0.02, dpi=150)
print(f"Saved {OUT_PNG} and {OUT_PDF} (rev={VC.get('git_short')}, n_pareto_wall={len(vpts)})")

# Speed-ups at iso-sensitivity (caption of Fig. 1): time of each published search (marker) divided by the Vernier EPYC CPU
# time at the same depth, log-linear interpolation of the measured D90 envelope (mx, my) between its bracketing points
# (the smooth fit is drawn; the numbers use the data); written to figures/vernier_sensitivity_speed_speedups.json
def _t_meas(D):
    if D < my[0] or D > my[-1]:
        return np.nan
    return 10.0 ** np.interp(D, my, np.log10(mx))
def _t_fit(D):
    xs_, ys_, _ = CURVES["EPYC CPU"]
    ok = np.isfinite(ys_); xs_, ys_ = xs_[ok], np.maximum.accumulate(ys_[ok])
    return 10.0 ** xs_[np.argmax(ys_ >= D)] if ys_[0] <= D <= ys_[-1] else np.nan
_SPD = [(k, MK[k]["core_h"], MK[k]["D90"]) for k in ("Einstein@Home GCT + 4", "Einstein@Home GCT, 15-d", "Weave (LVK O4a", "Weave, Vela Jr")]
_SPD += [(k, OFFICIAL[k]["fig2_core_h"], OFFICIAL[k]["D90"]) for k in ("Viterbi (public code)", "FrequencyHough (public code, CPU)")]
_SPD += [("PyStoch", PYS["fig2_core_h"], PYS["D90"])]
_rows = []
for k, t_, D_ in _SPD:
    tm, tf = _t_meas(D_), _t_fit(D_)
    _rows.append(dict(marker=k, D90=D_, core_h=t_, vernier_core_h=tm, speedup=t_ / tm, speedup_smooth_fit=t_ / tf))
    print(f"speed-up {k:36s} D={D_:7.2f}  {t_:10.4g} h / {tm:10.4g} h = {t_ / tm:8.3g}  (smooth fit {t_ / tf:8.3g})")
if FIT == "A":
    json.dump(dict(note="iso-sensitivity speed-ups of Vernier (EPYC 4565P, 1 core) vs published-search markers of "
                        "fig_vernier_sensitivity_speed.py; measured D90 envelope, log-linear interpolation", rows=_rows),
              open(OUT_PNG.replace(".png", "_speedups.json"), "w"), indent=1)
