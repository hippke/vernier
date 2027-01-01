# SPDX-License-Identifier: GPL-3.0-or-later
"""Dual-harmonic tracking (Appendix): Fig. 4 of Sun, Melatos & Lasky (2019) reproduced: detection efficiency at 1 %
false-alarm probability over (theta, |cos iota|) at h0 = 1e-25 for tracking f_star, 2 f_star and both; top row the
re-implementation of the published trackers, bottom row Vernier on the same data and noise realisations.
Input: data/tracking/dual_harmonic_summary.json. Output: $VERNIER_PAPER_OUT/dhv_efficiency.pdf."""
import paperpaths as P
import json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
SUM = P.data("tracking", "dual_harmonic_summary.json")
OUT = P.out("dhv_efficiency.pdf")
PT = 1 / 72.27
TEXTWIDTH = 523.5307 * PT
FS = 10.0
plt.rcParams.update({"text.usetex": True, "text.latex.preamble": r"\usepackage{txfonts}",
                     "font.family": "serif", "font.size": FS, "axes.labelsize": FS, "xtick.labelsize": FS,
                     "ytick.labelsize": FS, "legend.fontsize": FS, "pdf.fonttype": 42, "text.color": "k",
                     "axes.edgecolor": "k", "axes.labelcolor": "k", "xtick.color": "k", "ytick.color": "k"})
s = json.load(open(SUM))
th = np.array(s["thetas"], float); ci = np.array(s["cosis"], float)
M = {k: np.array(v, float) for k, v in s["maps"].items()}
fig, axs = plt.subplots(2, 4, figsize=(TEXTWIDTH, 4.0), sharex=True, sharey=True,
                        gridspec_kw={"wspace": 0.18, "hspace": 0.12})
fig.subplots_adjust(left=0.08, right=0.86, bottom=0.12, top=0.92)
cax1 = fig.add_axes([0.885, 0.56, 0.012, 0.36]); cax2 = fig.add_axes([0.885, 0.12, 0.012, 0.36])
lev = np.linspace(0, 1, 11)
dlev = np.linspace(-0.2, 1.0, 13)
cols = [r"$f_\star$", r"$2f_\star$", r"$f_\star$ and $2f_\star$", r"gain over $2f_\star$"]
for r, pre in enumerate(("ours", "vernier")):
    for c in range(4):
        ax = axs[r, c]
        if c < 3:
            Z = M[pre + "_" + ("f", "2f", "dual")[c]]
            cs = ax.contourf(ci, th, Z, levels=lev, cmap="Greys", vmin=0, vmax=1.15)
        else:
            Z = M[pre + "_dual"] - M[pre + "_2f"]
            cd = ax.contourf(ci, th, Z, levels=dlev, cmap="RdBu_r", vmin=-0.8, vmax=0.8)
        ax.contour(ci, th, Z, levels=[0.5] if c < 3 else [0.1], colors="C3", linewidths=0.8)
        if r == 0: ax.set_title(cols[c], fontsize=FS)
        if r == 1: ax.set_xlabel(r"$|\cos\iota|$")
        ax.set_xticks([0, 0.5, 1]); ax.set_xticklabels(["0", "0.5", "1"]); ax.set_yticks([0, 30, 60, 90])
    axs[r, 0].set_ylabel((r"SHV/DHV" if r == 0 else r"Vernier") + r": $\theta$ (deg)")
cb = fig.colorbar(cs, cax=cax1, ticks=[0, 0.5, 1])
cb.set_label("efficiency")
cb2 = fig.colorbar(cd, cax=cax2, ticks=[0, 0.5, 1])
cb2.set_label("gain (column 4)")
for tt in fig.findobj(matplotlib.text.Text):
    tt.set_fontsize(FS)
for _ in range(12):
    fig.canvas.draw(); bb = fig.get_tightbbox(fig.canvas.get_renderer())
    if abs(bb.width - TEXTWIDTH) < 1e-3: break
    w, h = fig.get_size_inches(); fig.set_size_inches(w + TEXTWIDTH - bb.width, h)
fig.savefig(OUT, bbox_inches="tight", pad_inches=0)
print("wrote", OUT)
