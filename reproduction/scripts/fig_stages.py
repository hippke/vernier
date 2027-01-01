# SPDX-License-Identifier: GPL-3.0-or-later
"""Ladder stage architecture across compute budgets (module used by fig_ladders.py and fig_structure.py).

Reads certified designs from DEFAULT_ATLAS (data/atlas/frontier_rows.jsonl) with the smooth-structure selection rule
(within 20 % compute of the certified optimum); in wall-clock mode the designs of WALLCLOCK_ROWS
(data/ladders/wallclock_ladder_rows.jsonl). Run on its own it writes $VERNIER_PAPER_OUT/stages.pdf (not in the paper)."""
import paperpaths as P
import argparse
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

DEFAULT_ATLAS = os.environ.get("VERNIER_ATLAS", P.data("atlas", "frontier_rows.jsonl"))
DEFAULT_OUT_PDF = P.out("stages.pdf")
SHOW_ENDPOINT = False
WALLCLOCK_ROWS = P.data("ladders", "wallclock_ladder_rows.jsonl")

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


def stage_class(ps, nk):
    """Merge x evaluation of one plan stage (ADVICE_STRUCTURE.md, 2 x 2 table).

    Returns (merge, evaluation) with merge in {"incoh", "coh"} and evaluation in {"shared", "per"}:
    INCOH_TREE (fdmt, cs_fdmt) shares the incoherent merge over the drift grid; INCOH_DIRECT (row, blk64, bcc,
    child_batch) sums each template's terms directly; COH_DIRECT span_fft / zoom and COH_SEGCOMB xfft share the
    coherent merge over frequency; COH_SEGCOMB rec / sincos / d4 and COH_DIRECT dft merge per template.
    A stage with N_k = 1 has no incoherent sum: its statistic is the power of one shared coherent transform.
    """
    comb = ps.get("combine", {}) if isinstance(ps, dict) else {}
    kind = comb.get("kind", "COH_SEGCOMB")
    var = comb.get("variant", "")
    if kind == "INCOH_TREE" or kind == "MAXPLUS_TRACK":
        return ("incoh", "shared")
    if kind == "INCOH_DIRECT":
        return ("coh", "shared") if nk == 1 else ("incoh", "per")
    if kind == "COH_DIRECT":
        return ("coh", "per") if var == "dft" else ("coh", "shared")
    if kind == "COH_SEGCOMB":
        return ("coh", "shared") if var == "xfft" else ("coh", "per")
    raise ValueError(f"unknown combiner {kind}")


def row_family(r):
    """Canonical architecture family (distinguishes single-stage K=1 coherent from multi-stage coherent_prefix)."""
    if r["shape"] == "coherent_prefix" and len(r["ladder"]) == 1:
        return "k1_coh"
    return r["shape"]


def row_nmax(r):
    return max(max(1, round(lk / tk)) if tk > 0 else 1 for tk, lk in r["ladder"])


def stage_pattern(r):
    """Tuple of stage classes, e.g. ('Is', 'It', 'Ct', 'Cs'): merge (I/C) and evaluation (s shared / t per template)."""
    ps = r.get("plan", {}).get("stages", [])
    out = []
    for i, (tk, lk) in enumerate(r["ladder"]):
        p = ps[i] if i < len(ps) else {}
        nk = max(1, round(lk / tk)) if tk > 0 else 1
        m, e = stage_class(p, nk)
        out.append(("I" if m == "incoh" else "C") + ("s" if e == "shared" else "t"))
    return tuple(out)


def _edit_distance(a, b):
    d = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        p, d[0] = d[0], i
        for j, y in enumerate(b, 1):
            p, d[j] = d[j], min(d[j] + 1, d[j - 1] + 1, p + (x != y))
    return d[-1]


def _frontier(rows):
    pts = sorted((r["C_incl"], r["D"]) for r in rows)
    out, dmax = [], -1.0
    for c, d in pts:
        if d > dmax:
            out.append((math.log10(c), d))
            dmax = d
    return out


def _d_opt(fr, lc):
    """Depth of the (jagged) certified optimum at log10 budget lc, interpolated linearly in log cost between frontier points."""
    if lc <= fr[0][0]:
        return 0.0
    for (x0, y0), (x1, y1) in zip(fr, fr[1:]):
        if x0 <= lc <= x1:
            return y0 + (y1 - y0) * (lc - x0) / (x1 - x0) if x1 > x0 else y1
    return fr[-1][1]


def select_designs(rows, targets, c_tol=1.2, endpoint_last=True):
    """Select one certified design per target log10-budget, smooth in stage structure.

    Rule (stage structure smooth within 20 % compute of the jagged optimum): at budget B a design is
    admissible if C_incl <= B and its certified depth is at least the optimum's depth at B / 1.2 (optimum interpolated
    linearly in log cost between certified Pareto points). Among admissible designs the sequence minimises, in order,
    (1) the number of stage-structure edits between adjacent budgets (insert, delete or change one stage class),
    (2) family switches, (3) the summed depth deficit relative to the optimum, (4) the summed stage count.
    The final target (1.71e27) is anchored at the deepest single-stage full-year coherent design.
    """
    fr = _frontier(rows)
    cands_per_t, dbests = [], []
    for i, exp in enumerate(targets):
        t = 10.0 ** exp
        if endpoint_last and i == len(targets) - 1:
            k1_rows = [r for r in rows if len(r["ladder"]) == 1 and r["C_incl"] <= t * 1.05]
            r_end = max(k1_rows, key=lambda r: (r["D"], -r["C_incl"]))
            cands_per_t.append([r_end])
            dbests.append(r_end["D"])
            continue
        all_le = [r for r in rows if r["C_incl"] <= t * (1.0 + 1e-6)]
        best_d = max(r["D"] for r in all_le)
        dbests.append(best_d)
        d_lo = min(_d_opt(fr, math.log10(t / c_tol)), best_d)
        by_key = {}
        for r in all_le:
            if r["D"] < d_lo:
                continue
            key = (row_family(r), stage_pattern(r))
            if key not in by_key or r["D"] > by_key[key]["D"]:
                by_key[key] = r
        cands_per_t.append(list(by_key.values()))

    # Exact Viterbi dynamic programme over the ordered budget sequence (lexicographic costs)
    M = len(targets)
    dp, prev = [], []
    for i in range(M):
        cur_dp, cur_prev = [], []
        for r in cands_per_t[i]:
            deficit = round(1.0 - r["D"] / dbests[i], 3)
            K = len(r["ladder"])
            if i == 0:
                cur_dp.append((0, 0, deficit, K))
                cur_prev.append(-1)
                continue
            best_val, best_p = None, -1
            for p_idx, rp in enumerate(cands_per_t[i - 1]):
                v = dp[i - 1][p_idx]
                cv = (v[0] + _edit_distance(stage_pattern(rp), stage_pattern(r)),
                      v[1] + (row_family(rp) != row_family(r)),
                      round(v[2] + deficit, 3), v[3] + K)
                if best_val is None or cv < best_val:
                    best_val, best_p = cv, p_idx
            cur_dp.append(best_val)
            cur_prev.append(best_p)
        dp.append(cur_dp)
        prev.append(cur_prev)

    idx = min(range(len(dp[-1])), key=lambda j: dp[-1][j])
    path = [None] * M
    for i in range(M - 1, -1, -1):
        path[i] = cands_per_t[i][idx]
        idx = prev[i][idx]
    return path, dbests


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--atlas", default=DEFAULT_ATLAS)
    ap.add_argument("--out", default=DEFAULT_OUT_PDF)
    ap.add_argument("--png", default=None)
    ap.add_argument("--wallclock", default=WALLCLOCK_ROWS,
                    help="rows with the smooth wall-clock path; empty string = operations mode")
    args = ap.parse_args()

    if args.wallclock:
        return main_wallclock(args)

    with open(args.atlas) as f:
        rows = [r for r in (json.loads(line) for line in f if line.strip()) if r.get("certified", False)]

    # One representative per decade 10^8..10^26, plus the single-stage full-year coherent endpoint at 1.71e27
    targets = list(range(8, 27)) + [math.log10(1.7072e27)]
    path, dbests = select_designs(rows, targets, c_tol=1.2, endpoint_last=True)

    selected = []
    for exp, r, db in zip(targets, path, dbests):
        plan_stages = r.get("plan", {}).get("stages", [])
        stages = []
        for i, (tk, lk) in enumerate(r["ladder"]):
            ps = plan_stages[i] if i < len(plan_stages) else {}
            nk = max(1, round(lk / tk)) if tk > 0 else 1
            stages.append((tk, lk, nk, stage_class(ps, nk)))
        selected.append({
            "lc": (math.log10(r["C_incl"]) if exp == targets[-1] else float(exp)),
            "C": r["C_incl"],
            "D": r["D"],
            "D_best": db,
            "id": r["id"],
            "family": row_family(r),
            "stages": stages,
            "nmax": max(s[2] for s in stages),
        })

    # Exact regime boundaries matching fig_shape.py
    BOUNDS = [12.0, 14.5, 21.5]
    NAMES = [(9.7, "I"), (13.25, "II"), (18.0, "III"), (24.75, "IV")]
    return draw(selected, BOUNDS, NAMES, (7.4, 27.9), range(8, 28), 0.62, r"$\log_{10}$ budget (operations)", args)


def main_wallclock(args):
    """fig:stages on wall-clock time: the smooth wall-clock path (one design per half decade of measured core-hours on the
    reference core, 20 % rule on wall-clock, all certified on main or round certificates below 1e-3 h, all fitting 64 GiB),
    plus the deepest single-stage full-year design (predicted time)."""
    rows = [json.loads(l) for l in open(args.wallclock) if l.strip()]
    selected = []
    for r in rows:
        hd = [x for x in (r.get("selected_half_decades_h") or []) if isinstance(x, (int, float))]
        plan_stages = r.get("plan", {}).get("stages", [])
        stages = []
        for i, (tk, lk) in enumerate(r["ladder"]):
            ps = plan_stages[i] if i < len(plan_stages) else {}
            nk = max(1, round(lk / tk)) if tk > 0 else 1
            stages.append((tk, lk, nk, stage_class(ps, nk)))
        base = {"C": r["C_incl"], "D": r["D"], "id": r["id"], "family": row_family(r), "stages": stages,
                "nmax": max(s_[2] for s_ in stages), "core_h": r.get("wc_core_h")}
        for x in hd:
            selected.append(dict(base, lc=float(x)))
    # endpoint: deepest single-stage design that fits (predicted time)
    k1 = [r for r in rows if "k1_endpoint" in (r.get("selected_half_decades_h") or [])] if SHOW_ENDPOINT else []
    if k1:
        r = max(k1, key=lambda r: r["D"])
        ps = r.get("plan", {}).get("stages", [{}])
        tk, lk = r["ladder"][0]
        st = [(tk, lk, 1, stage_class(ps[0] if ps else {}, 1))]
        selected.append({"C": r["C_incl"], "D": r["D"], "id": r["id"], "family": "k1_coh", "stages": st, "nmax": 1,
                         "lc": math.log10(r["wc_core_h"]), "core_h": r["wc_core_h"]})
    selected.sort(key=lambda d: d["lc"])
    # regime boundaries 1e12, 1e14.5, 1e21.5 operations mapped to core-hours through the plotted designs
    oc = sorted((math.log10(d["C"]), d["lc"]) for d in selected if d["nmax"] >= 1)
    xo, xh = np.array([a for a, _ in oc]), np.array([b for _, b in oc])
    BOUNDS = [float(np.interp(b, xo, xh)) for b in (12.0, 14.5, 21.5)]
    lo, hi = selected[0]["lc"] - 0.6, selected[-1]["lc"] + (0.6 if SHOW_ENDPOINT else 0.3)
    edges = [lo] + BOUNDS + [hi]
    NAMES = [(0.5 * (a + b), n) for (a, b), n in zip(zip(edges[:-1], edges[1:]), ["I", "II", "III", "IV"])]
    ticks = range(int(math.ceil(lo)), int(math.floor(hi)) + 1)
    return draw(selected, BOUNDS, NAMES, (lo, hi), ticks, 0.36,
                r"$\log_{10}$ wall-clock budget (core-hours on the reference core)", args)


def draw(selected, BOUNDS, NAMES, XLIM, XTICKS, bar_w, XLABEL, args):

    # Hue = merge, shade = evaluation (darker: shared over the grid; lighter: per template); solid fills.
    # Colourblind-safe and print-safe on white.
    HUE = {"incoh": "#a50f15", "coh": "#2171b5"}
    LIGHT = {"incoh": "#fcbba1", "coh": "#9ecae1"}

    def box_style(cls):
        merge, ev = cls
        if ev == "shared":
            return dict(facecolor=HUE[merge], edgecolor="w", hatch=None)
        return dict(facecolor=LIGHT[merge], edgecolor="w", hatch=None)
    DEPTH_COL = "k"

    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(TEXTWIDTH, 3.85), sharex=True,
        gridspec_kw={"height_ratios": [0.95, 1.35], "hspace": 0.08}
    )

    for ax in (ax1, ax2):
        for xb in BOUNDS:
            ax.axvline(xb, color="0.72", lw=0.7, zorder=0)
        ax.set_xlim(*XLIM)
        ax.tick_params(direction="in", top=True, right=False)

    lcs = np.array([d["lc"] for d in selected])
    nmaxs = np.array([d["nmax"] for d in selected], dtype=float)
    depths = np.array([d["D"] for d in selected], dtype=float)

    # --- Panel (a): maximum segment count N_max ---
    # a long gap before the endpoint (no design in between) is drawn dotted
    gap = len(lcs) > 2 and (lcs[-1] - lcs[-2]) > 2.0
    nsol = len(lcs) - 1 if gap else len(lcs)
    ax1.fill_between(lcs[:nsol], 1.0, nmaxs[:nsol], color="0.88", lw=0, zorder=1)
    ax1.semilogy(lcs[:nsol], nmaxs[:nsol], "k-o", lw=1.3, ms=3.8, mfc="k", mec="k", zorder=3)
    if gap:
        ax1.semilogy(lcs[-2:], nmaxs[-2:], "k:", lw=1.1, zorder=3)
        ax1.semilogy(lcs[-1:], nmaxs[-1:], "ko", ms=3.8, zorder=3)
    ax1.set_ylim(0.6, 5500)
    ax1.set_yticks([1, 10, 100, 1000])
    ax1.set_yticklabels([r"$1$", r"$10$", r"$10^2$", r"$10^3$"])
    ax1.minorticks_off()
    ax1.yaxis.grid(True, color="0.90", lw=0.5, zorder=0)
    ax1.set_ylabel(r"$\max_k N_k$")
    ax1.text(XLIM[0] + 0.3, 2600, "(a)", ha="left", va="center",
             bbox=dict(facecolor="w", edgecolor="none", pad=1.0))
    for xm, nm in NAMES:
        ax1.text(xm, 1.03, nm, ha="center", va="bottom", transform=ax1.get_xaxis_transform())

    # --- Panel (b): stacked stage primitives + depth D90 ---
    gap_y = 0.14
    for d in selected:
        x = d["lc"] - bar_w / 2.0
        for k, (_, _, _, cls) in enumerate(d["stages"]):
            st = box_style(cls)
            rect = plt.Rectangle(
                (x, k + gap_y / 2.0), bar_w, 1.0 - gap_y,
                facecolor=st["facecolor"], edgecolor=st["edgecolor"], hatch=st["hatch"],
                linewidth=0.0, zorder=2
            )
            ax2.add_patch(rect)

    ax2.set_ylim(0, 8.6)
    # Stage numbers 1..8 centred on the boxes (no 0); grid lines stay on the box boundaries
    ax2.set_yticks([k + 0.5 for k in range(8)])
    ax2.set_yticklabels([rf"${k + 1}$" for k in range(8)])
    ax2.set_yticks(range(1, 9), minor=True)
    ax2.tick_params(axis="y", which="minor", length=0)
    ax2.yaxis.grid(True, which="minor", color="0.90", lw=0.5, zorder=0)
    ax2.yaxis.grid(False, which="major")
    ax2.set_ylabel("Stages")
    ax2.set_xlabel(XLABEL)
    ax2.set_xticks(list(XTICKS))
    ax2.text(XLIM[0] + 0.3, 7.95, "(b)", ha="left", va="center",
             bbox=dict(facecolor="w", edgecolor="none", pad=1.0))

    # Right y-axis: sensitivity depth D90
    ax2r = ax2.twinx()
    ax2r.tick_params(direction="in", colors="k")
    ax2r.spines["right"].set_color("k")
    ax2r.axhline(142.37, color=DEPTH_COL, ls=":", lw=1.0, zorder=1)
    ax2r.plot(lcs[:nsol], depths[:nsol], "-", color=DEPTH_COL, lw=1.6, zorder=4)
    if gap:
        ax2r.plot(lcs[-2:], depths[-2:], ":", color=DEPTH_COL, lw=1.3, zorder=4)
    ax2r.plot(lcs, depths, "o", color=DEPTH_COL, ms=3.5, mfc=DEPTH_COL, mec="w", mew=0.5, zorder=5)
    ax2r.set_ylim(0, 168)
    ax2r.set_yticks([0, 50, 100, 142])
    ax2r.set_ylabel(r"$D_{90}$ ($\mathrm{Hz}^{-1/2}$)", color=DEPTH_COL)
    for tl in ax2r.get_yticklabels():
        tl.set_color(DEPTH_COL)
    # D90 label inside the plot, under its line on the plateau
    if XLIM[1] > BOUNDS[-1] + 3.0:
        ax2r.text(BOUNDS[-1] + 1.3, 124, r"$D_{90}$ (right axis)", color=DEPTH_COL, ha="left", va="top", zorder=6)
    else:  # axis ends at the last half decade: label above the curve, left of where it rises
        ax2r.text(2.55, 113, r"$D_{90}$ (right axis)", color=DEPTH_COL, ha="left", va="top", zorder=6)

    # Legend neatly below the x-axis (matching fig_frontier_flops.py style)
    handles = [
        Patch(label="incoherent, shared (FDMT tree)", linewidth=0.0, **box_style(("incoh", "shared"))),
        Patch(label="incoherent, per template (StackSlide)", linewidth=0.0, **box_style(("incoh", "per"))),
        Patch(label="coherent, shared (FFT, zoom)", linewidth=0.0, **box_style(("coh", "shared"))),
        Patch(label="coherent, per template (segment merge)", linewidth=0.0, **box_style(("coh", "per"))),
    ]
    fig.legend(
        handles=handles, loc="upper center", bbox_to_anchor=(0.5, 0.005),
        ncol=2, frameon=False, handlelength=1.4, columnspacing=1.4, handletextpad=0.5
    )

    # Enforce exact 10 pt font on all Text objects (style_recommendations.md)
    for t in fig.findobj(matplotlib.text.Text):
        t.set_fontsize(FS)

    # Calibrate tight bounding box width to exact \textwidth
    for _ in range(12):
        fig.canvas.draw()
        bb = fig.get_tightbbox(fig.canvas.get_renderer())
        if abs(bb.width - TEXTWIDTH) < 1e-3:
            break
        w, h = fig.get_size_inches()
        fig.set_size_inches(w + TEXTWIDTH - bb.width, h)

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    fig.savefig(args.out, bbox_inches="tight", pad_inches=0)
    print(f"wrote {args.out} | width={bb.width:.4f} in (target {TEXTWIDTH:.4f} in) | height={bb.height:.4f} in")
    if args.png:
        os.makedirs(os.path.dirname(os.path.abspath(args.png)), exist_ok=True)
        fig.savefig(args.png, dpi=240, bbox_inches="tight", pad_inches=0)
        print(f"wrote {args.png}")


if __name__ == "__main__":
    main()
