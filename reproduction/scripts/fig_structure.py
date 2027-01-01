# SPDX-License-Identifier: GPL-3.0-or-later
"""Structure figure (Sect. 2): (a) coherent merge, detection and incoherent merge on one template for simulated data
(fixed seed); (b) stages of the Vernier ladders and of published searches in the plane of coherence time T and span L.
Ladders are read from data/atlas/frontier_rows.jsonl with the selection rule of fig_stages.py; the published
configurations (O4a supernova-remnant searches at 200 Hz) are written into the script.
Output: $VERNIER_PAPER_OUT/structure.pdf."""
import paperpaths as P
import argparse
import importlib.util
import json
import math
import os

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, Polygon, Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_OUT_PDF = P.out("structure.pdf")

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

# colours of figures/stages.pdf: red incoherent, blue coherent
COH = "#2171b5"
COH_LIGHT = "#9ecae1"
INC = "#a50f15"
DET = "#4d4d4d"
NOISE = "#9a9a9a"

# ---------------------------------------------------------------------------------------------------------------------
# panel (a): simulated amplitudes
# ---------------------------------------------------------------------------------------------------------------------
SEED = 1                     # realisation whose total power (22.9) is close to its expectation (22.0)
N_LEAF = 8
SIG = 1.5                    # signal amplitude per interval in units of the noise rms amplitude
SIG_PHASE = math.radians(25.0)

A_SCALE = 0.30               # panel units per unit amplitude
P_SCALE = 0.075              # panel units per unit power (power in units of its noise mean)
Y_AMP, Y_MERGE, Y_DET, Y_INC1, Y_INC2 = 0.0, 2.25, 4.05, 5.75, 7.75
X_LABEL = -4.25


def simulate():
    rng = np.random.default_rng(SEED)
    noise = (rng.standard_normal(N_LEAF) + 1j * rng.standard_normal(N_LEAF)) / math.sqrt(2.0)
    return SIG * np.exp(1j * SIG_PHASE) + noise


def arrow(ax, x0, y0, z, color, lw, head=0.11, zorder=4):
    """Arrow for the complex number z (already in panel units) from (x0, y0)."""
    x1, y1 = x0 + z.real, y0 + z.imag
    n = abs(z)
    if n < 1e-9:
        return
    h = min(head, 0.45 * n)
    ux, uy = z.real / n, z.imag / n
    ax.plot([x0, x1 - 0.8 * h * ux], [y0, y1 - 0.8 * h * uy], color=color, lw=lw, solid_capstyle="butt", zorder=zorder)
    left = (x1 - h * ux - 0.42 * h * uy, y1 - h * uy + 0.42 * h * ux)
    right = (x1 - h * ux + 0.42 * h * uy, y1 - h * uy - 0.42 * h * ux)
    ax.add_patch(Polygon([(x1, y1), left, right], closed=True, facecolor=color, edgecolor=color, lw=0.3, zorder=zorder))


def down_arrow(ax, x, y0, y1, color):
    """Connector with an arrow head from (x, y0) up to (x, y1)."""
    ax.annotate("", xy=(x, y1), xytext=(x, y0),
                arrowprops=dict(arrowstyle="-|>,head_width=0.18,head_length=0.36", color=color, lw=0.9,
                                shrinkA=0, shrinkB=0), zorder=2)


def stacked_bar(ax, x, y0, parts, width, color):
    """Stacked bar of the powers `parts` (noise-mean units) with its noise-mean tick."""
    y = y0
    for p in parts:
        ax.add_patch(Rectangle((x - width / 2, y), width, p * P_SCALE, facecolor=color, edgecolor="w", lw=0.8, zorder=3))
        y += p * P_SCALE
    yn = y0 + len(parts) * P_SCALE
    ax.plot([x - width / 2, x + width / 2], [yn, yn], color="w", lw=1.0, zorder=5)
    for sgn in (-1.0, 1.0):
        ax.plot([x + sgn * width / 2, x + sgn * (width / 2 + 0.2)], [yn, yn], color="k", lw=1.0, zorder=5)
    ax.plot([x - width / 2 - 0.1, x + width / 2 + 0.1], [y0, y0], color="k", lw=0.8, zorder=4)
    return y


def panel_a(ax):
    z = simulate()
    xs = np.arange(N_LEAF) + 0.5
    z2 = z[0::2] + z[1::2]                       # coherent merge of adjacent intervals
    x2 = 0.5 * (xs[0::2] + xs[1::2])
    p2 = np.abs(z2) ** 2 / 2.0                    # detection: power in units of its noise mean (2 intervals)
    x4 = 0.5 * (x2[0::2] + x2[1::2])
    x8 = 0.5 * (x4[0] + x4[1])
    centre = SIG * np.exp(1j * SIG_PHASE) * A_SCALE

    # time axis
    yt = Y_AMP - 1.05
    ax.annotate("", xy=(8.45, yt), xytext=(0.0, yt),
                arrowprops=dict(arrowstyle="-|>,head_width=0.18,head_length=0.36", color="k", lw=0.8, shrinkA=0, shrinkB=0))
    for k in range(N_LEAF + 1):
        ax.plot([k, k], [yt - 0.09, yt + 0.09], color="k", lw=0.8)
    ax.text(8.6, yt, "time", ha="left", va="center")
    dim = dict(arrowstyle="<|-|>,head_width=0.14,head_length=0.3", color="k", lw=0.7, shrinkA=0, shrinkB=0)
    ax.annotate("", xy=(2.0, yt - 0.42), xytext=(0.0, yt - 0.42), arrowprops=dim)
    ax.text(1.0, yt - 0.5, r"$T$", ha="center", va="top")
    ax.annotate("", xy=(8.0, yt - 1.05), xytext=(0.0, yt - 1.05), arrowprops=dim)
    ax.text(4.0, yt - 1.13, r"$L$", ha="center", va="top")

    # amplitudes of the eight intervals
    for x, zi in zip(xs, z):
        ox, oy = x - 0.5 * centre.real, Y_AMP - 0.5 * centre.imag
        ax.add_patch(Circle((ox, oy), A_SCALE, facecolor="none", edgecolor=NOISE, lw=0.7, zorder=1))
        arrow(ax, ox, oy, zi * A_SCALE, COH, 1.4)

    # coherent merge: head-to-tail sum of the two halves
    for j, x in enumerate(x2):
        ox, oy = x - centre.real, Y_MERGE - centre.imag
        ax.add_patch(Circle((ox, oy), A_SCALE * math.sqrt(2.0), facecolor="none", edgecolor=NOISE, lw=0.7, zorder=1))
        za, zb = z[2 * j] * A_SCALE, z[2 * j + 1] * A_SCALE
        arrow(ax, ox, oy, za, COH_LIGHT, 3.4, head=0.2, zorder=3)
        arrow(ax, ox + za.real, oy + za.imag, zb, COH_LIGHT, 3.4, head=0.2, zorder=3)
        arrow(ax, ox, oy, za + zb, COH, 1.3, head=0.12, zorder=5)
        for xc in (xs[2 * j], xs[2 * j + 1]):
            ax.plot([xc, x + 0.45 * (xc - x)], [Y_AMP + 0.7, Y_MERGE - 0.85], color=COH, lw=0.9, zorder=2)

    # detection: powers
    top_det = Y_DET + P_SCALE * p2.max()
    for x, p in zip(x2, p2):
        down_arrow(ax, x, Y_MERGE + 0.85, Y_DET - 0.14, "k")
        stacked_bar(ax, x, Y_DET, [p], 0.62, DET)

    # incoherent merges: stacked powers
    tops1 = []
    for j, x in enumerate(x4):
        parts = [p2[2 * j], p2[2 * j + 1]]
        tops1.append(stacked_bar(ax, x, Y_INC1, parts, 0.62, INC))
        for xc in (x2[2 * j], x2[2 * j + 1]):
            ax.plot([xc, x + 0.3 * (xc - x)], [top_det + 0.14, Y_INC1 - 0.14], color=INC, lw=0.9, zorder=2)
    top8 = stacked_bar(ax, x8, Y_INC2, list(p2), 0.62, INC)
    for xc in x4:
        ax.plot([xc, x8 + 0.3 * (xc - x8)], [max(tops1) + 0.14, Y_INC2 - 0.14], color=INC, lw=0.9, zorder=2)

    # row labels
    ax.text(X_LABEL, Y_AMP, r"amplitudes $Z_I$", ha="left", va="center")
    ax.text(X_LABEL, Y_MERGE, "coherent merge", ha="left", va="center", color=COH)
    ax.text(X_LABEL, Y_DET + 0.2, "detection", ha="left", va="center")
    ax.text(X_LABEL, Y_INC1 + 0.3, "incoherent merge", ha="left", va="center", color=INC)
    ax.text(X_LABEL, Y_INC2 + 0.6, "incoherent merge", ha="left", va="center", color=INC)
    ax.text(x8 + 0.55, top8, r"$S$", ha="left", va="top")

    ax.set_xlim(X_LABEL - 0.05, 9.75)
    ax.set_ylim(yt - 1.6, top8 + 0.3)
    ax.set_aspect("equal", adjustable="box")
    ax.axis("off")
    return top8


# ---------------------------------------------------------------------------------------------------------------------
# panel (b): stages in the (T, L) plane
# ---------------------------------------------------------------------------------------------------------------------
MIN, HOUR, DAY = 60.0, 3600.0, 86400.0
YEAR = 365.25 * DAY
O4A_SPAN = 237.04 * DAY
EXISTING = [
    ("PyStoch", 192.0, O4A_SPAN, "s"),
    ("FrequencyHough", 5.66 * HOUR, O4A_SPAN, "^"),
    ("Viterbi", 13.65 * HOUR, O4A_SPAN, "D"),
    ("Weave", 7.5 * DAY, O4A_SPAN, "v"),
]
LADDER_BUDGETS = [(10, "-"), (12, (0, (5, 1.6))), (18, (0, (1, 1.3)))]


def load_ladders():
    spec = importlib.util.spec_from_file_location("fig_stages", os.path.join(HERE, "fig_stages.py"))
    fs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fs)
    with open(fs.DEFAULT_ATLAS) as f:
        rows = [r for r in (json.loads(line) for line in f if line.strip()) if r.get("certified", False)]
    targets = list(range(8, 27)) + [math.log10(1.7072e27)]
    path, _ = fs.select_designs(rows, targets, c_tol=1.2, endpoint_last=True)
    by_exp = {int(round(e)): r for e, r in zip(targets, path)}
    return {e: [(float(t), float(l)) for t, l in by_exp[e]["ladder"]] for e, _ in LADDER_BUDGETS}


def panel_b(ax):
    lo, hi = 30.0, 1.0e8
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(lo, hi)
    ax.set_ylim(lo, hi)
    ax.set_aspect("equal", adjustable="box")
    ax.fill([lo, hi, hi], [lo, lo, hi], color="#e3e3e3", lw=0, zorder=0)
    ax.plot([lo, hi], [lo, hi], color="k", lw=0.45, zorder=1)
    ax.text(170.0, 75.0, r"$T = L$", rotation=45, rotation_mode="anchor", ha="left", va="center")

    ladders = load_ladders()
    for exp, ls in LADDER_BUDGETS:
        lad = ladders[exp]
        ts, ls_ = [p[0] for p in lad], [p[1] for p in lad]
        ax.plot(ts, ls_, color="k", lw=1.5, ls=ls, zorder=3)
        ax.plot(ts, ls_, "o", color="k", ms=3.4, mec="k", zorder=4)
        ax.plot(ts[0], ls_[0], "o", ms=7.0, mfc="none", mec="k", mew=0.9, zorder=4)
    # ladder labels next to their points: 10^10 and 10^12 to the right of the corner where the ladder meets T = L,
    # 10^18 above its plateau
    for exp, (x, y), off, ha, va in [
            (10, ladders[10][-1], (5, -1), "left", "center"),
            (12, ladders[12][-2], (5, -1), "left", "center"),
            (18, (math.sqrt(ladders[18][2][0] * ladders[18][-1][0]), ladders[18][-1][1]), (0, 3), "center", "bottom")]:
        ax.annotate(rf"Vernier, $10^{{{exp}}}$", xy=(x, y), xytext=off, textcoords="offset points", ha=ha, va=va,
                    zorder=6)

    ex_handles = []
    for name, t, span, mk in EXISTING:
        ax.plot(t, span, mk, ms=5.6, mfc="w", mec="k", mew=1.0, zorder=5)
        ex_handles.append(Line2D([0], [0], ls="none", marker=mk, ms=5.6, mfc="w", mec="k", mew=1.0, label=name))

    # the two merges as moves in the plane
    t0, l0 = 100.0, 2.0e4
    kw = dict(arrowstyle="-|>,head_width=0.22,head_length=0.45", lw=1.6, shrinkA=0, shrinkB=0)
    ax.annotate("", xy=(t0 * 150.0, l0), xytext=(t0, l0), arrowprops=dict(color=COH, **kw), zorder=3)
    ax.annotate("", xy=(t0, l0 * 150.0), xytext=(t0, l0), arrowprops=dict(color=INC, **kw), zorder=3)
    ax.text(t0 * 1.5, l0 * 1.45, "coherent merge", color=COH, ha="left", va="bottom")
    ax.text(t0 / 1.35, l0 * 1.5, "incoherent merge", color=INC, ha="left", va="bottom", rotation=90,
            rotation_mode="anchor")

    ticks = [5 * MIN, HOUR, DAY, 30 * DAY, YEAR]
    labels = ["5 min", "1 h", "1 d", "30 d", "1 yr"]
    for axis in (ax.xaxis, ax.yaxis):
        axis.set_major_locator(matplotlib.ticker.FixedLocator(ticks))
        axis.set_major_formatter(matplotlib.ticker.FixedFormatter(labels))
        axis.set_minor_locator(matplotlib.ticker.NullLocator())
    ax.tick_params(direction="out", length=3.5, color="k")
    ax.set_xlabel(r"coherence time $T$")
    ax.set_ylabel(r"span $L$", labelpad=1)
    # existing searches: their symbols sit too close together for direct labels, so they share the lower right corner
    leg = ax.legend(handles=ex_handles, loc="lower right", bbox_to_anchor=(0.995, 0.005), frameon=False,
                    handlelength=1.2, handletextpad=0.5, labelspacing=0.22, borderpad=0.25, borderaxespad=0.0)
    leg.set_zorder(6)
    for s in ax.spines.values():
        s.set_color("k")
        s.set_linewidth(0.8)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=DEFAULT_OUT_PDF)
    ap.add_argument("--png", default=None)
    args = ap.parse_args()

    fig = plt.figure(figsize=(TEXTWIDTH, 3.55))
    ax_a = fig.add_axes([0.0, 0.0, 0.535, 1.0])
    ax_b = fig.add_axes([0.635, 0.135, 0.365, 0.85])
    panel_a(ax_a)
    panel_b(ax_b)
    ax_a.text(0.0, 1.0, "(a)", transform=ax_a.transAxes, ha="left", va="top")
    ax_b.text(0.03, 0.975, "(b)", transform=ax_b.transAxes, ha="left", va="top")

    for t in fig.findobj(matplotlib.text.Text):
        t.set_fontsize(FS)
    for _ in range(12):
        fig.canvas.draw()
        bb = fig.get_tightbbox(fig.canvas.get_renderer())
        if abs(bb.width - TEXTWIDTH) < 1e-3:
            break
        w, h = fig.get_size_inches()
        fig.set_size_inches(w + TEXTWIDTH - bb.width, h)
    fig.savefig(args.out, bbox_inches="tight", pad_inches=0)
    if args.png:
        fig.savefig(args.png, dpi=240, bbox_inches="tight", pad_inches=0)
    bb = fig.get_tightbbox(fig.canvas.get_renderer())
    print(f"wrote {args.out}: {bb.width:.4f} x {bb.height:.4f} in (textwidth {TEXTWIDTH:.4f})")


if __name__ == "__main__":
    main()
