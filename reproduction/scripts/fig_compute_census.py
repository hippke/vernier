# SPDX-License-Identifier: GPL-3.0-or-later
"""Computing census (Appendix): compute reported by gravitational-wave searches on real data, 2017-2026, and the
LaTeX table of the appendix. Entries, hardware table and normalisation are in census/build.py.
Output: $VERNIER_PAPER_OUT/compute_census.{pdf,png} and census_table.tex."""
import paperpaths as P
import os
import sys
from datetime import date

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.dates as mdates
from matplotlib.lines import Line2D

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(HERE, "census"))
import build  # noqa: E402

PT = 1.0 / 72.27
TEXTWIDTH = 523.5307 * PT
FS = 10.0
plt.rcParams.update({
    "text.usetex": True, "text.latex.preamble": r"\usepackage{txfonts}", "font.family": "serif",
    "font.size": FS, "axes.labelsize": FS, "xtick.labelsize": FS, "ytick.labelsize": FS, "legend.fontsize": FS,
    "pdf.fonttype": 42, "text.color": "k", "axes.edgecolor": "k", "axes.labelcolor": "k",
    "xtick.color": "k", "ytick.color": "k"})

COLS = ["#1b6ca8", "#7fb3d5", "#c0392b", "#e67e22", "#27ae60", "#8e44ad"]
LABELS = ["Einstein@Home, all-sky", "Einstein@Home, directed", "All-sky, clusters (LVK, Falcon)",
          "All-sky binaries (BinarySkyHough)", "Directed, targeted, Sco X-1", "Transients and other"]
YR = build.H_PER_YR
FLOP_YR = build.REF_FLOP_PER_H * YR


def d2num(s):
    return mdates.date2num(date.fromisoformat(s))


def main():
    rows = build.process()
    t0, t1 = d2num("2017-01-01"), d2num("2026-12-31")
    grid = np.linspace(t0, t1, 4000)
    stacks = []
    for c in range(len(LABELS)):
        y = np.zeros_like(grid)
        for r in rows:
            if r["cat"] == c:
                y[grid >= d2num(r["date"])] += r["ref_core_yr"]
        stacks.append(y)
    stacks = np.array(stacks)

    fig, (ax, bx) = plt.subplots(2, 1, figsize=(TEXTWIDTH, 6.6), sharex=True,
                                 gridspec_kw=dict(height_ratios=[1.15, 1.0], hspace=0.07))
    ax.stackplot(grid, stacks / 1e3, colors=COLS, labels=LABELS, lw=0)
    ax.set_xlim(t0, t1)
    ax.set_ylim(0, 420)
    ax.set_ylabel(r"Cumulative [$10^3$ ref.\ core-years]")
    ax.legend(loc="upper left", frameon=False)
    sec = ax.secondary_yaxis("right", functions=(lambda y: y * 1e3 * FLOP_YR / 1e21,
                                                 lambda f: f * 1e21 / FLOP_YR / 1e3))
    sec.set_ylabel(r"Peak FP32 FLOP [$10^{21}$]")

    mk = {"reported": "o", "derived": "s", "budget": "v", "bound": "v", "approx": "D"}
    for r in rows:
        bx.scatter(d2num(r["date"]), r["ref_core_yr"], s=24, marker=mk[r["basis"]], color=COLS[r["cat"]],
                   edgecolor="k", lw=0.4, zorder=3)
    lab = {"2303.04109": ("E@H O3 all-sky", (-95, 2)), "2508.20073": ("E@H O3 high-freq.", (-50, 7)),
           "2401.13173": ("Falcon atlas", (-72, -2)), "1906.12040": ("Sco X-1 O2", (5, -2))}
    for r in rows:
        if r["arxiv"] in lab:
            txt, off = lab[r["arxiv"]]
            bx.annotate(txt, (d2num(r["date"]), r["ref_core_yr"]), xytext=off, textcoords="offset points")
    bx.set_yscale("log")
    bx.set_ylim(1e-4, 3e6)
    bx.set_yticks([1e-4, 1e-2, 1e0, 1e2, 1e4, 1e6])
    bx.set_ylabel(r"Per search [ref.\ core-years]")
    sec2 = bx.secondary_yaxis("right", functions=(lambda y: y * FLOP_YR, lambda f: f / FLOP_YR))
    sec2.set_ylabel(r"Peak FP32 FLOP")
    sec2.set_yticks([1e15, 1e18, 1e21, 1e24])
    bx.legend(handles=[Line2D([], [], ls="", marker=m, color="0.6", mec="k", mew=0.4, label=l)
                       for m, l in [("o", "reported"), ("s", "derived"), ("v", "budget or bound"),
                                    ("D", "order of magnitude")]],
              loc="lower right", frameon=False, ncol=2, handletextpad=0.2, columnspacing=1.0)
    bx.grid(True, which="major", axis="y", lw=0.3, color="0.85")
    bx.xaxis.set_major_locator(mdates.YearLocator())
    bx.xaxis.set_major_formatter(mdates.DateFormatter("%Y"))
    bx.set_xlabel(r"Date of first arXiv version")

    for t in fig.findobj(matplotlib.text.Text):
        t.set_fontsize(FS)
    for _ in range(15):
        fig.canvas.draw()
        bb = fig.get_tightbbox(fig.canvas.get_renderer())
        if abs(bb.width - TEXTWIDTH) < 1e-3:
            break
        w, h = fig.get_size_inches()
        fig.set_size_inches(w + TEXTWIDTH - bb.width, h)
    out = P.out("compute_census.pdf")
    fig.savefig(out, bbox_inches="tight", pad_inches=0)
    fig.savefig(out.replace(".pdf", ".png"), bbox_inches="tight", pad_inches=0, dpi=200)
    print(out, bb.width / PT, "pt")


def tex(s):
    import re
    s = s.replace("&", r"\&").replace("%", r"\%").replace("'", "")
    s = s.replace("<~", r"$\lesssim$").replace("<=", r"$\le$").replace(">", "$>$").replace("<", "$<$")
    s = re.sub(r"(\d(?:\.\d+)?)e\+?(-?\d+)", lambda m: (m.group(1) + r"$\times 10^{" + m.group(2).lstrip("0")
                                                      + "}$") if m.group(1) != "1" else
               r"$10^{" + m.group(2).lstrip("0") + "}$", s)
    s = s.replace(" x ", r" $\times$ ").replace("~", r"$\sim$").replace("O(", r"$\mathcal{O}$(")
    s = s.replace("+-", r"$\pm$").replace("; ", ", ")
    return s


HEAD = r'''\begin{table*}
\caption{Gravitational-wave searches on real data whose papers state their computing cost, sorted by compute.}
\label{tab:census}
\centering
\scriptsize
\begin{tabular}{@{}l >{\raggedright\arraybackslash}p{4.2cm} l >{\raggedright\arraybackslash}p{5.5cm} c r r@{}}
\hline\hline
arXiv & Search & Data & Stated compute & B & Ref.\ core-yr & kEUR \\
\hline
'''
TAIL = r'''\hline
\end{tabular}
\tablefoot{Basis (B) r is a total stated in the paper, d a product of numbers stated in the paper, b a budget, u an upper bound and o an order of magnitude.
Reference core-years measure peak single-precision capacity in units of one AMD~EPYC~7402 core-year ($2.8\times10^{18}$ operations), and costs are contemporaneous rental equivalents (Appendix~\ref{app:census}).}
\end{table*}
'''


def write_table():
    rows = sorted(build.process(), key=lambda r: -r["flop"])
    abbr = {"reported": "r", "derived": "d", "budget": "b", "bound": "u", "approx": "o"}
    out = []
    for r in rows:
        eur = r["eur"] / 1e3
        e = f"{eur:.0f}" if eur >= 10 else (f"{eur:.1f}" if eur >= 0.1 else f"{eur:.2f}")
        y = r["ref_core_yr"]
        ys = f"{y:.2g}" if y < 1e3 else f"{y:.3g}"
        if "e+" in ys:
            m, ex = ys.split("e+")
            ys = rf"${m}\times10^{{{int(ex)}}}$"
        out.append(f"{r['arxiv']} & {tex(r['search'])} & {r['data']} & {tex(r['stated'])} "
                   f"& {abbr[r['basis']]} & {ys} & {e} \\\\")
    open(P.out("census_table.tex"), "w").write(HEAD + "\n".join(out) + "\n" + TAIL)


if __name__ == "__main__":
    main()
    write_table()
