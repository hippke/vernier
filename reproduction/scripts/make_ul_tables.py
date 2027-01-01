#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-band O4a upper-limit tables (CSV) for Vela Jr (five configurations), G347.3-0.5 and Cas A, from the staged rows and
pooled refits, with the selection used in the paper figures (line-flagged sub-bands omitted).
Columns: f_lo_hz, f_hi_hz, sqrt_sn (1/sqrt(Hz)), h0_95, D95 (1/sqrt(Hz)), D95_logistic, method (pooled or logistic).
Writes $VERNIER_PAPER_OUT/ul_tables/*.csv and prints the median D95 per table."""
import csv, json, os
from pathlib import Path

import numpy as np

import paperpaths as P
import ul_refit

SKIP = {"masked_line_band", "outlier_unresolved", "saturated_line_band", "rerun_pending_noisefill"}
OUTD = Path(P.out("ul_tables")); OUTD.mkdir(parents=True, exist_ok=True)


def rows_first(files, last=False):
    seen = {}
    for fn in files:
        for line in Path(fn).read_text().splitlines():
            if line.strip():
                r = json.loads(line)
                k = int(round(float(r["f_lo"])))
                if last or k not in seen:
                    seen[k] = r
    return [seen[k] for k in sorted(seen)]


def table(name, target, rows, pooled=True):
    out = []
    for r in rows:
        if r.get("h0_95") is None or set(r.get("flags", [])) & SKIP:
            continue
        dl = float(r["D95"]) if r.get("D95") is not None else float("nan")
        d, h, meth = dl, float(r["h0_95"]), "logistic"
        if pooled and dl == dl:
            m = ul_refit.d95_map.cache.setdefault(target, ul_refit.d95_map(target))
            if m.get(int(round(float(r["f_lo"])))) is not None:
                meth = "pooled"
            d, h = ul_refit.apply(target, float(r["f_lo"]), dl, float(r["sqrt_sn"]))
        out.append(dict(f_lo_hz=float(r["f_lo"]), f_hi_hz=float(r["f_lo"]) + 1.0, sqrt_sn=float(r["sqrt_sn"]),
                        h0_95=h, D95=d, D95_logistic=dl, method=meth))
    with open(OUTD / f"{name}.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(out[0]))
        w.writeheader(); w.writerows(out)
    print(f"{name:28s} n={len(out):4d}  median D95 = {np.nanmedian([o['D95'] for o in out]):6.1f}")


for run in ("pystoch_coarse", "shv_viterbi", "pystoch_fine", "bsd_fh", "weave"):
    table(f"velajr_{run}", f"velajr_{run}", rows_first([P.ul("velajr", f"ul_{run}.jsonl")], last=True))
table("g347_weave_box", "g347", rows_first(sorted(Path(P.ul("g347", "rows")).glob("ul_rerun_w*.jsonl"))))
_fd = json.loads(Path(P.ul("casa", "figure_data.json")).read_text())
table("casa_weave_box", "casa", [dict(r, f_lo=float(r["f"]) - 0.5) for r in _fd["ul"]])
