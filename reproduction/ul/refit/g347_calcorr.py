#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Calibration correction of the G347.3-0.5 pooled-refit depths: new injections at the pooled-refit h0_95 in five sub-bands (counts in
CHECK, recovered of 200) are compared with the recovery the fitted model predicts; the common shift of D95 for which
the model reproduces the measured recovery is the correction factor (ul/g347/calibration_correction.json).
usage: g347_calcorr.py [OUTDIR]  (default: a scratch dir given by $VERNIER_PAPER_OUT)"""
import json, math, sys
from pathlib import Path
import numpy as np
from scipy.special import ndtr
from scipy.optimize import brentq

sys.path.insert(0, str(Path(__file__).resolve().parent))
import refit as RF  # noqa: E402

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else RF.P.OUT)
CHECK = {281: 184, 163: 196, 225: 186, 441: 184, 356: 182}       # recovered of 200 at the pooled-refit h0_95
ref = json.load(open(RF.ROOT / "g347/pooled_refit.json"))
s = ref["s_hat"]
byf = {b["f0"]: b for b in ref["bands"]}

rows = [json.loads(l) for fn in RF.TARGETS["g347"]["rows"] for l in open(fn) if l.strip()]
sel = {}
for r in rows:
    if int(r["f_lo"]) in CHECK and r.get("levels") and r.get("D95") and r.get("run", "smb-b2300_It_3Ct_wopt") == "smb-b2300_It_3Ct_wopt":
        sel[int(r["f_lo"])] = r
tmp = OUT / "g347_check_rows.jsonl"
tmp.write_text("".join(json.dumps(sel[k]) + "\n" for k in sorted(sel)))
RF.TARGETS["g347"]["rows"] = [str(tmp)]
bands = RF.prepare("g347")

items = []
for b in bands:
    mu = RF.argmax_mu(RF.band_ll(b, s))
    h = RF.h95_of(mu, s, b["gpop"])
    D = b["sqrt_sn"] / h
    lg = np.log(b["gpop"])
    items.append(dict(f0=b["f0"], mu=mu, h=h, D=D, D_ref=byf[b["f0"]]["D95_c12"], lg=lg))
    print(f"{b['f0']} Hz: pooled-refit D95 {D:.2f} (refit_g347.json {byf[b['f0']]['D95_c12']:.2f}), measured {CHECK[b['f0']]}/200")


def pooled(delta):
    return np.mean([ndtr(s * (2 * math.log(it["h"]) + it["lg"] - it["mu"] - delta)).mean() for it in items])


def wilson(k, n, z=1.959964):
    p = k / n; d = 1 + z * z / n; c = p + z * z / (2 * n); w = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return (c - w) / d, (c + w) / d


k = sum(CHECK.values()); n = 200 * len(CHECK)
meas = k / n; lo, hi = wilson(k, n)
print(f"pooled model recovery at pooled-refit h0_95: {pooled(0.0):.4f}; measured {meas:.4f} [{lo:.4f}, {hi:.4f}]")
res = {}
for name, target in (("central", meas), ("lo", lo), ("hi", hi)):
    dlt = brentq(lambda d: pooled(d) - target, -5.0, 5.0)
    res[name] = dict(target=target, delta=dlt, factor_D=math.exp(-dlt / 2))
    print(f"{name}: recovery {target:.4f} -> delta {dlt:+.4f}, D95 factor {math.exp(-dlt / 2):.4f}")
med_c12 = float(np.nanmedian([b["D95_c12"] for b in ref["bands"] if b["D95_c12"]]))
print(f"pooled-refit median over {len(ref['bands'])} bands: {med_c12:.3f} -> corrected {med_c12 * res['central']['factor_D']:.3f} "
      f"[{med_c12 * res['lo']['factor_D']:.3f}, {med_c12 * res['hi']['factor_D']:.3f}]")
json.dump(dict(s=s, check=CHECK, measured=[meas, lo, hi], result=res, median_c12=med_c12,
               median_corrected=med_c12 * res["central"]["factor_D"],
               per_band=[{k2: v for k2, v in it.items() if k2 != "lg"} for it in items]),
          open(OUT / "g347_calcorr.json", "w"), indent=1)
