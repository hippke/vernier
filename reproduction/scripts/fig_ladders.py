# SPDX-License-Identifier: GPL-3.0-or-later
"""Ladders figure (fig:stages): the wall-clock-optimal certified designs, one per half decade of core-hours on the
reference core, drawn as ladders of coherence times together with the data span read (T_read).
Input: data/ladders/wallclock_ladder_rows.jsonl (via fig_stages.WALLCLOCK_ROWS). Output: $VERNIER_PAPER_OUT/ladders.pdf."""
import paperpaths as P
import argparse
import json
import math
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fig_stages as FS_MOD  # noqa: E402  (rcParams, WALLCLOCK_ROWS, colours)

DEFAULT_OUT_PDF = P.out("ladders.pdf")
COLWIDTH = 256.0748 * FS_MOD.PT       # \columnwidth of aa.cls
FS = FS_MOD.FS
COH = "#2171b5"
INC = "#a50f15"
HOUR, DAY, YEAR = 3600.0, 86400.0, 365.25 * 86400.0


def load(path):
    rows = [json.loads(l) for l in open(path) if l.strip()]
    out = []
    for r in rows:
        for x in (r.get("selected_half_decades_h") or []):
            if not isinstance(x, (int, float)):
                continue
            ts = sorted(tk for tk, _ in r["ladder"])
            uniq = []
            for tk in ts:                                      # stages of equal coherence time are one point
                if not uniq or tk > 1.01 * uniq[-1]:
                    uniq.append(tk)
            # stage 0 on a shared incoherent tree (FDMT) or as a per-template sum (classes of fig_stages.stage_class)
            ps = r.get("plan", {}).get("stages", [])
            tk0, lk0 = r["ladder"][0]
            cls0 = FS_MOD.stage_class(ps[0] if ps else {}, max(1, round(lk0 / tk0)))
            out.append(dict(lc=float(x), C=r["C_incl"], D=r["D"], T=uniq, L=max(lk for _, lk in r["ladder"]),
                            K=len(r["ladder"]), shared0=(cls0 == ("incoh", "shared"))))
    out.sort(key=lambda d: d["lc"])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rows", default=FS_MOD.WALLCLOCK_ROWS)
    ap.add_argument("--out", default=DEFAULT_OUT_PDF)
    args = ap.parse_args()
    sel = load(args.rows)
    lcs = np.array([d["lc"] for d in sel])
    t0 = np.array([d["T"][0] for d in sel])
    span = np.array([d["L"] for d in sel])
    depth = np.array([d["D"] for d in sel])

    # regime boundaries 1e12, 1e14.5, 1e21.5 operations mapped to core-hours through the plotted designs (as fig_stages)
    oc = sorted((math.log10(d["C"]), d["lc"]) for d in sel)
    bounds = [float(np.interp(b, [a for a, _ in oc], [b_ for _, b_ in oc])) for b in (12.0, 14.5, 21.5)]
    lo, hi = lcs[0] - 0.6, lcs[-1] + 0.3
    edges = [lo] + bounds + [hi]

    fig, ax = plt.subplots(figsize=(COLWIDTH, 2.75))
    ax.set_yscale("log")
    for xb in bounds:
        ax.axvline(xb, color="0.72", lw=0.7, zorder=0)
    ax.fill_between(lcs, t0, span, color="0.92", lw=0, zorder=1)
    for d in sel:
        ax.plot([d["lc"], d["lc"]], [d["T"][0], d["L"]], "-", color="0.55", lw=0.6, zorder=2)
        if len(d["T"]) > 1:
            ax.plot([d["lc"]] * (len(d["T"]) - 1), d["T"][1:], "o", ms=3.1, mfc=COH, mec="w", mew=0.35, zorder=5)
    ax.plot(lcs, span, "-", color="k", lw=1.4, zorder=3)
    ax.plot(lcs, t0, "-", color=INC, lw=1.2, zorder=4)
    sh = np.array([d["shared0"] for d in sel])
    ax.plot(lcs[sh], t0[sh], "o", ms=3.6, mfc=INC, mec=INC, mew=0.8, zorder=6)
    ax.plot(lcs[~sh], t0[~sh], "o", ms=3.6, mfc="w", mec=INC, mew=0.8, zorder=6)

    ax.set_xlim(lo, hi)
    ax.set_ylim(240.0, 1.9 * YEAR)
    yt = [(HOUR, r"1\,h"), (DAY, r"1\,d"), (30 * DAY, r"30\,d"), (YEAR, r"1\,yr")]
    ax.set_yticks([v for v, _ in yt])
    ax.set_yticklabels([s for _, s in yt])
    ax.minorticks_off()
    ax.yaxis.grid(True, color="0.90", lw=0.5, zorder=0)
    ax.set_axisbelow(True)
    ax.tick_params(direction="in", right=True)
    ax.set_xticks(range(int(math.ceil(lo)), int(math.floor(hi)) + 1, 2))
    ax.set_xticks(range(int(math.ceil(lo)), int(math.floor(hi)) + 1), minor=True)
    ax.tick_params(which="minor", direction="in", length=2)
    ax.set_xlabel(r"$\log_{10}$ wall-clock budget (core-hours)")
    ax.set_ylabel("duration")
    for (a, b), name in zip(zip(edges[:-1], edges[1:]), ["I", "II", "III", "IV"]):
        ax.text(0.5 * (a + b), 0.035, name, ha="center", va="bottom", transform=ax.get_xaxis_transform())

    # top axis: certified depth of the plotted designs
    axt = ax.twiny()
    axt.set_xlim(lo, hi)
    dt = [5, 10, 20, 30, 50, 70, 100, 130]
    dl = {5, 10, 20, 50, 100, 130}                             # labelled ticks (30 and 70 unlabelled)
    axt.set_xticks([float(np.interp(v, depth, lcs)) for v in dt])
    axt.set_xticklabels([rf"${v}$" if v in dl else "" for v in dt])
    axt.tick_params(direction="in")
    axt.set_xlabel(r"$D_{90}$ ($\mathrm{Hz}^{-1/2}$)", labelpad=5)

    handles = [
        Line2D([], [], color="k", lw=1.4, label=r"data read, $T_\mathrm{read}$"),
        Line2D([], [], color="none", marker="o", ms=3.1, mfc=COH, mec="w", mew=0.35, label=r"later stages, $T_k$"),
        Line2D([], [], color=INC, lw=1.2, marker="o", ms=3.6, mfc=INC, mec=INC, mew=0.8,
               label=r"stage 0, shared tree"),
        Line2D([], [], color=INC, lw=1.2, marker="o", ms=3.6, mfc="w", mec=INC, mew=0.8,
               label=r"stage 0, per template"),
    ]
    fig.legend(handles=handles, loc="upper center", bbox_to_anchor=(0.5, -0.025), ncol=2, frameon=False,
               handlelength=1.5, columnspacing=1.0, handletextpad=0.4, borderaxespad=0.0)

    for t in fig.findobj(matplotlib.text.Text):
        t.set_fontsize(FS)
    for _ in range(12):
        fig.canvas.draw()
        bb = fig.get_tightbbox(fig.canvas.get_renderer())
        if abs(bb.width - COLWIDTH) < 1e-3:
            break
        w, h = fig.get_size_inches()
        fig.set_size_inches(w + COLWIDTH - bb.width, h)
    fig.savefig(args.out, bbox_inches="tight", pad_inches=0)
    print(f"wrote {args.out} | width={bb.width:.4f} in (target {COLWIDTH:.4f} in) | height={bb.height:.4f} in")
    for d in sel:
        print(f"{d['lc']:5.1f}  D {d['D']:6.1f}  stages {d['K']}  points {len(d['T'])}  T0 {d['T'][0]:.3g}  "
              f"L {d['L']:.3g}  N0 {d['L'] / d['T'][0]:.0f}  shared0 {d['shared0']}")


if __name__ == "__main__":
    main()
