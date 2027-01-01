#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Vela Jr (G266.2-1.2) on public LIGO O4a data, 20-475 Hz: 95 % upper limits per 1-Hz sub-band for the five published
O4a configurations re-run as Vernier designs, and the measured depth D95 = sqrt(S_n)/h0_95.
Inputs: ul/velajr/ul_<config>.jsonl (stored injection rows), ul/velajr/refit_<config>.json (pooled refit),
data/o4a/asd_1hz.json. Output: $VERNIER_PAPER_OUT/velajr_o4a.{pdf,png}."""
import paperpaths as P
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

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
    "legend.fontsize": FS - 1,
    "pdf.fonttype": 42,
})

UL = Path(P.ul("velajr"))
OUT = Path(P.out("velajr_o4a.pdf"))
UL_FILE = {}

SERIES = [   # run, label, colour, marker, published median depth (LVK2026SNR configurations)
    ("pystoch_coarse", "PyStoch (coarse)", "#d62728", "o", 14.9),
    ("shv_viterbi", "Viterbi (SHV)", "#ff7f0e", "s", 28.2),
    ("pystoch_fine", "PyStoch (fine)", "#9467bd", "^", 36.5),
    ("bsd_fh", "FrequencyHough (BSD)", "#2ca02c", "D", 59.1),
    ("weave", "Weave", "#1f77b4", "v", 93.2),
]
SKIP = {"masked_line_band", "outlier_unresolved", "saturated_line_band", "rerun_pending_noisefill"}
C12_RUNS = {"pystoch_coarse", "pystoch_fine", "shv_viterbi", "weave", "bsd_fh"}
H0_AGE = 2.55e-24 * math.sqrt(1000.0 / 5100.0)   # 1.0 kpc, 5.1 kyr


def load(run):
    rows = {}
    for line in UL_FILE.get(run, UL / f"ul_{run}.jsonl").read_text().splitlines():
        if line.strip():
            r = json.loads(line)
            rows[int(round(float(r["f_lo"])))] = r
    f, h, d = [], [], []
    for k in sorted(rows):
        r = rows[k]
        if r.get("h0_95") is None or set(r.get("flags", [])) & SKIP:
            continue
        dl = float(r["D95"]) if r.get("D95") is not None else np.nan
        hl = float(r["h0_95"])
        if run in C12_RUNS and dl == dl:
            dl, hl = ul_refit.apply("velajr_" + run, float(r["f_lo"]), dl, float(r["sqrt_sn"]))
        f.append(float(r["f_lo"]) + 0.5); h.append(hl); d.append(dl)
    return np.array(f), np.array(h), np.array(d)


def asd():
    doc = json.loads(Path(P.data("o4a", "asd_1hz.json")).read_text())
    rows = sorted((r for lst in doc.values() for r in lst if r.get("sqrt_sn")), key=lambda r: float(r["f_lo"]))
    return np.array([float(r["f_lo"]) + 0.5 for r in rows]), np.array([float(r["sqrt_sn"]) for r in rows])


def main():
    fig, (a1, a2) = plt.subplots(2, 1, figsize=(TEXTWIDTH, 0.62 * TEXTWIDTH), sharex=True,
                                 gridspec_kw={"height_ratios": [1.9, 1.0], "hspace": 0.06})
    af, asn = asd()
    a1.axhline(H0_AGE, color="0.3", ls="--", lw=0.9)
    a1.text(70, H0_AGE * 1.15, r"indirect age limit", ha="left", va="bottom", color="0.3")
    summary = []
    for run, lab, col, mk, dpub in SERIES:
        f, h, d = load(run)
        med = float(np.nanmedian(d))
        summary.append((run, len(f), med, med / dpub))
        a1.plot(f, h, ls="none", marker=mk, ms=2.2, color=col, alpha=0.8, markeredgewidth=0,
                label=rf"{lab}: median $\mathcal{{D}}^{{95\%}} = {med:.1f}$ (published {dpub:g})")
        a1.plot(af, asn / dpub, color=col, lw=0.7, ls=(0, (1, 1.5)), alpha=0.8)
        a2.plot(f, d, ls="none", marker=mk, ms=2.0, color=col, alpha=0.75, markeredgewidth=0)
        a2.axhline(dpub, color=col, lw=0.8, ls=(0, (1, 1.5)), alpha=0.9)
    a1.set_yscale("log"); a1.set_ylim(1.6e-26, 5e-23); a1.set_xlim(20, 475)
    a1.set_ylabel(r"upper limit $h_0^{95\%}$")
    a1.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="none", markerscale=2.0,
              handletextpad=0.3, borderaxespad=0.3)
    a2.set_yscale("log"); a2.set_ylim(7, 180)
    a2.set_ylabel(r"depth $\mathcal{D}^{95\%}$ (Hz$^{-1/2}$)")
    a2.set_xlabel(r"gravitational-wave frequency $f$ (Hz)")
    for ax in (a1, a2):
        for sp in ax.spines.values():
            sp.set_edgecolor("k")
    fig.savefig(OUT, bbox_inches="tight", pad_inches=0.01)
    fig.savefig(str(OUT).replace(".pdf", ".png"), bbox_inches="tight", pad_inches=0.02, dpi=150)
    for s in summary:
        print("%-16s bands %3d  median D95 %6.2f  ratio %.3f" % s)


if __name__ == "__main__":
    main()
