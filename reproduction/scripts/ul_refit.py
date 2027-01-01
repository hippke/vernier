# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-band pooled-refit upper limits for the real-data figures (fig_velajr.py, fig_g347.py, fig_casa.py).

The pooled refit is an orientation-aware Poisson-binomial refit of the stored injection counts by seed replay (ul/refit/refit.py;
Vela Jr: ul/refit/refit_vj.py). Sub-bands where the pooled refit has no solution (Doppler tracks largely inside line masks, 4-8 per
target) keep their per-band logistic value. G347.3-0.5 carries the calibration correction of ul/refit/g347_calcorr.py."""
import paperpaths as P
import json
from pathlib import Path

GW = Path(P.UL)
REFIT = {
    "g347": GW / "g347/pooled_refit.json",
    "casa": GW / "casa/pooled_refit.json",
    "velajr_weave": GW / "velajr/refit_weave.json",   # = refit_velajr.json except 2 bands (mask_both avoidance replayed)
}
for _run in ("pystoch_coarse", "pystoch_fine", "shv_viterbi"):
    REFIT["velajr_" + _run] = GW / f"velajr/refit_{_run}.json"
REFIT["velajr_bsd_fh"] = GW / "velajr/refit_bsd_fh.json"
CALCORR = {"g347": GW / "g347/calibration_correction.json"}


def factor(target):
    """Calibration factor on D95 (1 if no correction applies)."""
    fn = CALCORR.get(target)
    return json.loads(fn.read_text())["result"]["central"]["factor_D"] if fn else 1.0


def d95_map(target):
    """{f0 (int Hz): pooled-refit D95 incl. calibration factor, or None where the pooled refit has no solution}."""
    doc = json.loads(REFIT[target].read_text())
    k = factor(target)
    return {int(b["f0"]): (b["D95_c12"] * k if b["D95_c12"] else None) for b in doc["bands"]}


def apply(target, f_lo, d_log, sqrt_sn):
    """pooled-refit D95 and h0_95 for one sub-band (falls back to the logistic D95 where the pooled refit has no solution)."""
    m = d95_map.cache.setdefault(target, d95_map(target))
    d = m.get(int(round(f_lo)))
    if d is None:
        d = d_log
    return d, sqrt_sn / d


d95_map.cache = {}
