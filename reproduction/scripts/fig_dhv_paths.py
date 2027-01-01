# SPDX-License-Identifier: GPL-3.0-or-later
"""Dual-harmonic tracking (Appendix): Fig. 3 of Sun, Melatos & Lasky (2019) reproduced: injected f_star(t) and the optimal
tracks for f_star only, 2 f_star only and both, from a re-implementation of the published single/dual-harmonic Viterbi
trackers and from Vernier's max-plus tracking stage on the same SFTs.
Input: data/tracking/dual_harmonic_summary.json. Output: $VERNIER_PAPER_OUT/dhv_paths.pdf."""
import paperpaths as P
import json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
SUM = P.data("tracking", "dual_harmonic_summary.json")
OUT = P.out("dhv_paths.pdf")
PT = 1 / 72.27
TEXTWIDTH = 523.5307 * PT
FS = 10.0
plt.rcParams.update({"text.usetex": True, "text.latex.preamble": r"\usepackage{txfonts}",
                     "font.family": "serif", "font.size": FS, "axes.labelsize": FS, "xtick.labelsize": FS,
                     "ytick.labelsize": FS, "legend.fontsize": FS, "pdf.fonttype": 42, "text.color": "k",
                     "axes.edgecolor": "k", "axes.labelcolor": "k", "xtick.color": "k", "ytick.color": "k"})
s = json.load(open(SUM))
o = s["example_pick"]
DF = 1.0 / (4 * 432000.0)
inj = np.array(o["inj"])
t = np.arange(len(inj) + 1) * 5.0
def ext(a): return np.append(a, a[-1])
F0 = 100.1
fig, axs = plt.subplots(1, 3, figsize=(TEXTWIDTH, 2.3), gridspec_kw={"wspace": 0.42})
titles = [r"(a) $f_\star$ only", r"(b) $2f_\star$ only", r"(c) $f_\star$ and $2f_\star$"]
for ax, k, ti in zip(axs, ("f", "2f", "dual"), titles):
    ours = np.array(o["path_" + k]); vn = np.array(o["Vpath_" + k])
    ax.step(t, ext(inj - F0) / DF, where="post", color="C0", lw=1.6, label="injected")
    ax.step(t, ext(ours - F0) / DF, where="post", color="C3", lw=1.0, label="SHV/DHV")
    ax.step(t, ext(vn - F0) / DF, where="post", color="k", lw=0.8, ls="--", label="Vernier")
    ax.set_xlabel(r"$t$ (d)")
    ax.set_title(ti, fontsize=FS)
    ax.set_xlim(0, 50)
    yi = (inj - F0) / DF
    lo, hi = yi.min() - 2.5, yi.max() + 3.5
    ax.set_ylim(lo, hi)
    for p_, col, ls in ((ours, "C3", "-"), (vn, "k", "--")):
        y = (p_ - F0) / DF
        if np.any((y < lo) | (y > hi)):          # track lost: mark it at the panel edge
            ax.plot(t[:-1] + 2.5, np.where(y > hi, hi, lo) - np.sign(y - yi.mean()) * (0.25 if col == "C3" else 0.55),
                    marker="^" if y.mean() > hi else "v", color=col, ls="none", ms=4)
axs[0].set_ylabel(r"$(f_\star - 100.1\,\mathrm{Hz})/\Delta f_\star$")
axs[2].legend(loc="best", frameon=False, handlelength=1.6, borderaxespad=0.2, labelspacing=0.2)
for tt in fig.findobj(matplotlib.text.Text):
    tt.set_fontsize(FS)
for _ in range(12):
    fig.canvas.draw(); bb = fig.get_tightbbox(fig.canvas.get_renderer())
    if abs(bb.width - TEXTWIDTH) < 1e-3: break
    w, h = fig.get_size_inches(); fig.set_size_inches(w + TEXTWIDTH - bb.width, h)
fig.savefig(OUT, bbox_inches="tight", pad_inches=0)
print("wrote", OUT, o["task"])
