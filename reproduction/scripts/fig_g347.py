#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""G347.3-0.5 (RX J1713.7-3946) on public LIGO O4a data, 20-475 Hz, one certified four-stage design (final coherent span
236.96 d) on the published O4a Weave parameter space: certified sensitivity, 95 % upper limits per 1-Hz sub-band
(pooled refit with the calibration correction), outlier clusters and line-saturated tiles.
Inputs: ul/g347/search_bands.jsonl, ul/g347/rows/ul_rerun_w*.jsonl, ul/g347/pooled_refit.json,
ul/g347/calibration_correction.json, data/o4a/asd_1hz.json. Output: $VERNIER_PAPER_OUT/g347_o4a.{pdf,png}."""
import paperpaths as P
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import matplotlib.ticker

import ul_refit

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
})

DESIGN = "smb-b2300_It_3Ct_wopt"
BANDS = Path(P.ul("g347", "search_bands.jsonl"))
UL_FILES = sorted(Path(P.ul("g347", "rows")).glob("ul_rerun_w*.jsonl"))
ASD = Path(P.data("o4a", "asd_1hz.json"))
OUT = Path(P.out("g347_o4a.pdf"))

D_PUB = 93.1                       # LVK O4a Weave, G347.3 (LVK2026SNR)
SKIP = {"masked_line_band", "outlier_unresolved", "saturated_line_band", "rerun_pending_noisefill"}
# Indirect age-based limit (LVK2026SNR eq. hmax, Wette 2008): 2.27e-24 (1 kpc / D) (1 kyr / t_age)^1/2 for I_zz = 1e38 kg m^2;
# D = 1.0 kpc (Table 1: 0.9-1.1 kpc), t_age = 1.6 kyr (the Weave search age).
H0_AGE = 2.27e-24 * (1.0 / 1.0) * math.sqrt(1000.0 / 1600.0)
OUTLIERS = [(39.965, "H1 only"), (42.863, "H1 comb"), (106.438, "H1 comb")]
C_UL, C_CERT, C_PUB, C_OUT = "#1f77b4", "#d62728", "0.35", "#ff7f0e"


def load_bands():
    rows = [json.loads(l) for l in BANDS.read_text().splitlines() if l.strip()]
    rows.sort(key=lambda r: r["band"])
    assert len(rows) == 23 and all(r["backend"] == "gpu" for r in rows), "search not complete"
    return rows


def load_ul():
    f, h, lo, hi, d = [], [], [], [], []
    seen = set()
    for line in (l for fn in UL_FILES for l in fn.read_text().splitlines()):
        if not line.strip():
            continue
        r = json.loads(line)
        if r["f_lo"] in seen:
            continue
        seen.add(r["f_lo"])
        if r.get("h0_95") is None or set(r.get("flags", [])) & SKIP:
            continue
        dc12, hc12 = ul_refit.apply("g347", float(r["f_lo"]), float(r["D95"]), float(r["sqrt_sn"]))
        f.append(float(r["f_lo"]) + 0.5); h.append(hc12)
        lo.append(float(r["ci_lo"])); hi.append(float(r["ci_hi"])); d.append(dc12)
    o = np.argsort(f)
    return tuple(np.array(x)[o] for x in (f, h, lo, hi, d))


def asd():
    doc = json.loads(ASD.read_text())
    rows = sorted((r for lst in doc.values() for r in lst if r.get("sqrt_sn")), key=lambda r: float(r["f_lo"]))
    return np.array([float(r["f_lo"]) + 0.5 for r in rows]), np.array([float(r["sqrt_sn"]) for r in rows])


def build(width):
    bands = load_bands()
    fu, hu, hlo, hhi, du = load_ul()
    af, asn = asd()
    dcert = np.array([next(b["D_cert_95_o4a"] for b in bands if b["f_lo"] <= x < b["f_hi"] or (x >= 474 and b["band"] == 22))
                      for x in af])
    sat = [0.5 * (t["f"][0] + t["f"][1]) for b in bands for t in b["saturated_tiles"]]

    fig, (a1, a2) = plt.subplots(2, 1, figsize=(width, 0.62 * TEXTWIDTH), sharex=True,
                                 gridspec_kw={"height_ratios": [1.9, 1.0], "hspace": 0.06})
    a1.axhline(H0_AGE, color="0.3", ls="--", lw=0.9)
    a1.text(130, H0_AGE * 1.12, r"indirect age limit", ha="left", va="bottom", color="0.3")
    a1.plot(af, asn / D_PUB, color=C_PUB, lw=0.8, ls=(0, (1, 1.5)), label=rf"LVK O4a Weave (published), $\mathcal{{D}} = {D_PUB:g}$")
    a1.plot(af, asn / dcert, color=C_CERT, lw=0.8,
            label=rf"Vernier certified, $\mathcal{{D}}^{{95\%}}_{{\rm cert}} = {min(b['D_cert_95_o4a'] for b in bands):.1f}$"
                  rf"--${max(b['D_cert_95_o4a'] for b in bands):.1f}$")
    a1.plot(fu, hu, ls="none", marker="o", ms=2.2, color=C_UL, alpha=0.85, markeredgewidth=0,
            label=rf"Vernier $h_0^{{95\%}}$, median $\mathcal{{D}}^{{95\%}} = {np.median(du):.1f}$")
    ytop = 1.15e-24
    a1.plot([f for f, _ in OUTLIERS], [ytop] * len(OUTLIERS), ls="none", marker="v", ms=5, color=C_OUT,
            markeredgewidth=0, label=r"outliers (instrumental)")
    a1.plot(sat, [ytop] * len(sat), ls="none", marker="|", ms=5, color="0.25", mew=0.8,
            label=r"line-saturated tiles")
    a1.set_yscale("log"); a1.set_ylim(1.6e-26, 3e-22); a1.set_xlim(20, 475)
    a1.set_ylabel(r"upper limit $h_0^{95\%}$")
    a1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", markerscale=1.5,
              handletextpad=0.3, borderaxespad=0.3, bbox_to_anchor=(1.0, 1.0))
    a2.plot(fu, du, ls="none", marker="o", ms=2.0, color=C_UL, alpha=0.8, markeredgewidth=0)
    edges = [b["f_lo"] for b in bands] + [bands[-1]["f_hi"]]
    a2.stairs([b["D_cert_95_o4a"] for b in bands], edges, color=C_CERT, lw=1.0, baseline=None)
    a2.axhline(D_PUB, color=C_PUB, lw=0.9, ls=(0, (1, 1.5)))
    a2.set_yscale("log"); a2.set_ylim(20, 200)
    a2.set_yticks([20, 50, 100, 200]); a2.set_yticklabels(["20", "50", "100", "200"])
    a2.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    a2.set_ylabel(r"depth $\mathcal{D}^{95\%}$ (Hz$^{-1/2}$)")
    a2.set_xlabel(r"gravitational-wave frequency $f$ (Hz)")
    for ax in (a1, a2):
        ax.tick_params(colors="k", which="both")
        for sp in ax.spines.values():
            sp.set_edgecolor("k")
    for t in fig.findobj(matplotlib.text.Text):
        t.set_fontsize(FS)
    summary = dict(n_ul=len(fu), f_ul=(float(fu.min() - 0.5), float(fu.max() + 0.5)), median_D95=float(np.median(du)),
                   ratio_pub=float(np.median(du)) / D_PUB, dcert=(min(b["D_cert_95_o4a"] for b in bands),
                                                                  max(b["D_cert_95_o4a"] for b in bands)),
                   n_sat=len(sat), n_tiles=sum(b["n_tiles"] for b in bands), h0_age=H0_AGE,
                   min_h0=float(hu.min()), f_min_h0=float(fu[np.argmin(hu)]))
    return fig, summary


def main():
    w = TEXTWIDTH
    for _ in range(8):   # A&A rule: tight bbox exactly \textwidth
        fig, summary = build(w)
        fig.canvas.draw()
        bb = fig.get_tightbbox(fig.canvas.get_renderer())
        if abs(bb.width - TEXTWIDTH) < 0.001:
            break
        w += TEXTWIDTH - bb.width
        plt.close(fig)
    fig.savefig(OUT, bbox_inches="tight", pad_inches=0)
    fig.savefig(str(OUT).replace(".pdf", ".png"), bbox_inches="tight", pad_inches=0.02, dpi=150)
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()
