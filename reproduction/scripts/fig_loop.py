# SPDX-License-Identifier: GPL-3.0-or-later
"""Loop figure: the search as one loop of stages, shown on a simulated toy problem (not a Vernier run; no input data).
Output: $VERNIER_PAPER_OUT/loop.pdf."""
import paperpaths as P
import argparse
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from matplotlib.patches import FancyArrowPatch, Rectangle

DEFAULT_OUT_PDF = P.out("loop.pdf")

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

# colours of figures/structure.pdf and figures/stages.pdf
COH = "#2171b5"
INC = "#a50f15"
DET = "#4d4d4d"

# toy problem ------------------------------------------------------------------------------------------------------
NB0 = 9            # blocks in stage 0
NF = 12            # frequency cells of stage 0 (= samples per block)
NPAD = 2           # cells at each band edge without templates (tracks stay inside the band)
NFD = 5            # spin-down values of stage 0
RATIO = 3          # growth of the coherence time per stage
NSTAGE = 3
SEED = 48
RHO2 = 26.0        # coherent signal power in units of the noise mean
F_TRUE, FD_TRUE = 0.57, 0.19   # signal position as fractions of the box (f, fdot)
KEEP = (5, 4, 1)   # survivors per stage (threshold = statistic of the KEEP-th loudest template)


def simulate():
    """Data x(t) on t in [-1/2, 1/2) (span L = 1), band [0, B) with B = NF / T_0 = NF * NB0."""
    n = NB0 * NF
    rng = np.random.default_rng(SEED)
    t = (np.arange(n) + 0.5) / n - 0.5
    band = float(n)
    df0, dfd0 = float(NB0), 2.0 * NB0           # stage-0 steps 1/T_0 and 2/(T_0 L)
    f_sig = (NPAD - 0.5 + F_TRUE * (NF - 2 * NPAD)) * df0
    fd_sig = (FD_TRUE - 0.5) * NFD * dfd0
    noise = (rng.standard_normal(n) + 1j * rng.standard_normal(n)) / np.sqrt(2.0)
    x = noise + np.sqrt(RHO2 / n) * np.exp(2j * np.pi * (f_sig * t + 0.5 * fd_sig * t * t))
    return t, x, band, df0, dfd0, f_sig, fd_sig


def tile_power(t, x, f, fd, nb):
    """Power of each of nb blocks for the template (f, fd): |sum x exp(-i phase)|^2 / samples per block."""
    z = x * np.exp(-2j * np.pi * (f * t + 0.5 * fd * t * t))
    a = z.reshape(nb, -1).sum(axis=1)
    return np.abs(a) ** 2 / (len(x) // nb)


def run():
    t, x, band, df0, dfd0, f_sig, fd_sig = simulate()
    n = len(x)
    stages = []
    # stage 0: dense spectrogram, every template reads the nearest cell of each block
    spec = np.abs(np.fft.fft(x.reshape(NB0, NF), axis=1)) ** 2 / NF          # [block, cell], cell centre m * df0
    tb = (np.arange(NB0) + 0.5) / NB0 - 0.5
    fgrid = np.arange(NPAD, NF - NPAD) * df0
    fdgrid = (np.arange(NFD) - (NFD - 1) / 2) * dfd0
    templ = [(f, fd) for fd in fdgrid for f in fgrid]
    stat, cells = [], []
    for f, fd in templ:
        m = np.rint((f + fd * tb) / df0).astype(int) % NF
        cells.append(m)
        stat.append(spec[np.arange(NB0), m].sum())
    stat = np.array(stat)
    order = np.argsort(stat)[::-1]
    live = [templ[i] for i in order[:KEEP[0]]]
    stages.append(dict(nb=NB0, df=df0, dfd=dfd0, templ=templ, stat=stat, keep=order[:KEEP[0]], spec=spec,
                       cells=cells, thr=stat[order[KEEP[0] - 1]]))
    # later stages: tiles only along the tracks of the children of survivors
    nb, df, dfd = NB0, df0, dfd0
    for k in range(1, NSTAGE):
        nb, df, dfd = nb // RATIO, df / RATIO, dfd / RATIO
        off = np.arange(RATIO) - (RATIO - 1) / 2
        templ = [(f + i * df, fd + j * dfd) for f, fd in live for j in off for i in off]
        pw = np.array([tile_power(t, x, f, fd, nb) for f, fd in templ])       # [template, block]
        stat = pw.sum(axis=1)
        order = np.argsort(stat)[::-1]
        live = [templ[i] for i in order[:KEEP[k]]]
        stages.append(dict(nb=nb, df=df, dfd=dfd, templ=templ, stat=stat, keep=order[:KEEP[k]], pw=pw,
                           thr=stat[order[KEEP[k] - 1]]))
    return dict(band=band, df0=df0, dfd0=dfd0, f_sig=f_sig, fd_sig=fd_sig, stages=stages, n=n)


def grey(p, pmax):
    """Grey level for a power p in noise units (white at 0, dark at pmax, square-root scale)."""
    v = np.sqrt(np.clip(np.asarray(p, float) / pmax, 0.0, 1.0))
    g = 1.0 - 0.85 * v
    return np.stack([g, g, g], axis=-1)


def draw_tiles(ax, res, k, pmax):
    st = res["stages"][k]
    nb, df = st["nb"], st["df"]
    edges = np.linspace(-0.5, 0.5, nb + 1)
    best = st["keep"][0]
    if k == 0:
        spec = st["spec"]
        polys, cols = [], []
        for b in range(nb):
            for m in range(NF):
                lo = (m - 0.5) * df
                polys.append([(edges[b], lo), (edges[b + 1], lo), (edges[b + 1], lo + df), (edges[b], lo + df)])
                cols.append(grey(spec[b, m], pmax))
        ax.add_collection(PolyCollection(polys, facecolors=cols, edgecolors="white", linewidths=0.4))
        for b, m in enumerate(st["cells"][best]):
            ax.add_patch(Rectangle((edges[b], (m - 0.5) * df), 1.0 / nb, df, fill=False, ec=INC, lw=1.1, zorder=5))
    else:
        polys, cols, zs = [], [], []
        for i, (f, fd) in enumerate(st["templ"]):
            for b in range(nb):
                t0, t1 = edges[b], edges[b + 1]
                y0, y1 = f + fd * t0, f + fd * t1
                polys.append([(t0, y0 - df / 2), (t1, y1 - df / 2), (t1, y1 + df / 2), (t0, y0 + df / 2)])
                cols.append(grey(st["pw"][i, b], pmax))
                zs.append(st["pw"][i, b])
        o = np.argsort(zs)                                     # loudest tiles on top
        ax.add_collection(PolyCollection([polys[j] for j in o], facecolors=[cols[j] for j in o],
                                         edgecolors="white", linewidths=0.25 if k == 1 else 0.0))
        f, fd = st["templ"][best]
        for b in range(nb):
            t0, t1 = edges[b], edges[b + 1]
            y0, y1 = f + fd * t0, f + fd * t1
            ax.add_patch(plt.Polygon([(t0, y0 - df / 2), (t1, y1 - df / 2), (t1, y1 + df / 2), (t0, y0 + df / 2)],
                                     fill=False, ec=INC, lw=1.0 if nb > 1 else 0.6, zorder=5))
    ax.set_xlim(-0.5, 0.5)
    ax.set_ylim(-0.5 * res["df0"], res["band"] - 0.5 * res["df0"])
    ax.set_xticks(edges)
    ax.set_xticklabels([])
    ax.set_yticks([])
    ax.tick_params(axis="x", length=3, direction="out")


def draw_templates(ax, res, k, smax):
    st = res["stages"][k]
    df, dfd = st["df"], st["dfd"]
    dof = st["nb"]                                             # noise: mean nb, standard deviation sqrt(nb)
    sig = (st["stat"] - dof) / np.sqrt(dof)
    polys = [[(f - df / 2, fd - dfd / 2), (f + df / 2, fd - dfd / 2), (f + df / 2, fd + dfd / 2),
              (f - df / 2, fd + dfd / 2)] for f, fd in st["templ"]]
    ax.add_collection(PolyCollection(polys, facecolors=grey(np.clip(sig, 0, None), smax), edgecolors="white",
                                     linewidths=(0.4, 0.25, 0.0)[k]))
    for j in st["keep"]:
        f, fd = st["templ"][j]
        if st["nb"] > 1:
            ax.add_patch(Rectangle((f - df / 2, fd - dfd / 2), df, dfd, fill=False, ec="k", lw=(1.0, 0.8)[k],
                                   zorder=5))
        else:                                                  # the detection: cell too small for an outline
            ax.plot([f], [fd], "o", ms=9, mfc="none", mec="k", mew=0.8, zorder=5)
    ax.set_xlim((NPAD - 0.5) * res["df0"], (NF - NPAD - 0.5) * res["df0"])
    ax.set_ylim(-NFD / 2 * res["dfd0"], NFD / 2 * res["dfd0"])
    ax.set_xticks([])
    ax.set_yticks([])


def make_figure(out_pdf):
    res = run()
    w = TEXTWIDTH
    h = 3.45
    fig = plt.figure(figsize=(w, h))
    left, right = 0.047, 0.005
    gap = 0.058
    pw = (1.0 - left - right - 2 * gap) / 3
    top_y, top_h = 0.545, 0.375
    bot_y, bot_h = 0.085, 0.265
    pmax = max(st["pw"].max() if "pw" in st else st["spec"].max() for st in res["stages"]) * 0.8
    smax = max(((st["stat"] - st["nb"]) / np.sqrt(st["nb"])).max() for st in res["stages"]) * 0.8
    tnames = [r"$T_0 = L/9$", r"$T_1 = L/3$", r"$T_2 = L$"]
    axt, axb = [], []
    for k in range(NSTAGE):
        x0 = left + k * (pw + gap)
        a = fig.add_axes([x0, top_y, pw, top_h])
        b = fig.add_axes([x0, bot_y, pw, bot_h])
        draw_tiles(a, res, k, pmax)
        draw_templates(b, res, k, smax)
        for ax in (a, b):
            for s in ax.spines.values():
                s.set_linewidth(0.8)
                s.set_zorder(10)
        a.set_title(rf"stage {k}, {tnames[k]}", fontsize=FS, pad=4)
        a.set_xlabel("time", labelpad=1)
        b.set_xlabel(r"frequency $f$", labelpad=3)
        if k == 0:
            a.set_ylabel("frequency", labelpad=4)
            b.set_ylabel(r"spin-down $\dot f$", labelpad=4)
        axt.append(a)
        axb.append(b)
        # incoherent merge: tiles -> statistic
        xm = x0 + 0.5 * pw
        y_hi, y_lo = top_y - 0.085, bot_y + bot_h + 0.012
        fig.add_artist(FancyArrowPatch((xm - 0.115, y_hi), (xm - 0.115, y_lo), transform=fig.transFigure,
                                       arrowstyle="-|>", mutation_scale=9, lw=1.3,
                                       color=INC if res["stages"][k]["nb"] > 1 else DET))
        lab = "incoherent merge along tracks" if res["stages"][k]["nb"] > 1 else "one tile per track"
        fig.text(xm - 0.10, 0.5 * (y_hi + y_lo), lab, color=INC if res["stages"][k]["nb"] > 1 else "k",
                 ha="left", va="center")
        # coherent merge: survivors -> longer tiles of the next stage
        if k + 1 < NSTAGE:
            xa = x0 + pw
            xb = x0 + pw + gap
            xc = xa + 0.62 * gap
            ya, yb = bot_y + 0.5 * bot_h, top_y + 0.5 * top_h
            fig.add_artist(plt.Line2D([xa + 0.003, xc, xc], [ya, ya, yb], transform=fig.transFigure, lw=1.3,
                                      color=COH, solid_joinstyle="miter"))
            fig.add_artist(FancyArrowPatch((xc - 0.001, yb), (xb - 0.003, yb), transform=fig.transFigure,
                                           arrowstyle="-|>", mutation_scale=9, lw=1.3, color=COH, shrinkA=0,
                                           shrinkB=0))
            fig.text(xc - 0.006, 0.5 * (ya + yb), "coherent merge for survivors", color=COH, rotation=90,
                     ha="right", va="center")
    fig.text(0.004, 0.975, "(a)", ha="left", va="top")
    fig.text(0.004, bot_y + bot_h + 0.055, "(b)", ha="left", va="top")
    fig.savefig(out_pdf)
    plt.close(fig)
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=DEFAULT_OUT_PDF)
    args = ap.parse_args()
    r = make_figure(args.out)
    full = (NF - 2 * NPAD) * NFD
    for k, st in enumerate(r["stages"]):
        sig = (st["stat"] - st["nb"]) / np.sqrt(st["nb"])
        print(f"stage {k}: blocks {st['nb']}, templates evaluated {len(st['templ'])}, full grid {full * 9 ** k}, "
              f"kept {len(st['keep'])}, max significance {sig.max():.1f}, threshold {st['thr']:.1f}")
    st = r["stages"][-1]
    f, fd = st["templ"][st["keep"][0]]
    print(f"found f {f:.2f} fd {fd:.2f}; injected f {r['f_sig']:.2f} fd {r['fd_sig']:.2f}; "
          f"steps {st['df']:.2f} {st['dfd']:.2f}")
