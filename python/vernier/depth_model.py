# SPDX-License-Identifier: GPL-3.0-or-later
"""Calibrated measured-depth model for the planner's ``rank="measured"`` option.

The certificate gives a lower bound D_cert on the depth at which a design detects 90 % of signals. Injection
campaigns measure the actual D90. Their ratio depends mainly on the ladder family and weakly on depth:

    D90_pred = D_cert * exp(a_family + b * ln D_cert_clamped)

with one intercept per family, a common slope b, and D_cert clamped to the range of depths the family was
calibrated on. The coefficients live in the versioned data file ``data/depth_calibration.json``.

Ranking by D90_pred instead of D_cert changes the planner's choice only where families with different ratios
compete closely (budgets of seconds, where N2/FDMT ladders carry more certificate slack than StackSlide chains).
The certificate is not changed: the reported, guaranteed depth is still D_cert.
"""
from __future__ import annotations

import json
import math
import os
import warnings
from functools import lru_cache
from pathlib import Path

RANKS = ("certified", "measured")
_DEFAULT_PATH = Path(__file__).resolve().parent / "data" / "depth_calibration.json"


class MeasuredDepthWarning(UserWarning):
    """Measured-depth ranking used an extrapolated or missing calibration (D90_pred is less reliable)."""


@lru_cache(maxsize=4)
def _load(path: str) -> dict:
    with open(path) as f:
        cal = json.load(f)
    if cal.get("schema") != "vernier-depth-calibration/1":
        raise ValueError(f"{path}: not a vernier-depth-calibration/1 file")
    shape_family = {}
    for fam, d in cal["families"].items():
        lo, hi = d["D_range"]
        if not (0.0 < lo <= hi):
            raise ValueError(f"{path}: bad D_range for family {fam!r}")
        for sh in d["shapes"]:
            shape_family[sh] = fam
    cal["_shape_family"] = shape_family
    return cal


def load_calibration(path: str | os.PathLike | None = None) -> dict:
    """The calibration document (default: the bundled ``data/depth_calibration.json``)."""
    return _load(str(Path(path).resolve()) if path is not None else str(_DEFAULT_PATH))


def check_rank(rank: str) -> str:
    if rank not in RANKS:
        raise ValueError(f"unsupported rank {rank!r}; expected one of {RANKS}")
    return rank


def predict(shape: str, d_cert: float, cal: dict | None = None) -> dict:
    """Predicted injection-measured D90 for a design of ladder shape `shape` and certified depth `d_cert`.

    Returns a dict with D90_pred, ratio, family (None if uncalibrated), calibrated, extrapolated (D_cert outside
    the family's calibrated range; the ratio is then taken at the nearest end of the range), sigma_ln (scatter
    of ln(D90/D_cert) about the model) and the calibration version. Uncalibrated shapes get ratio 1 (the
    certificate's lower bound).
    """
    cal = cal or load_calibration()
    d = float(d_cert)
    fam = cal["_shape_family"].get(shape)
    out = {"shape": shape, "D_cert": d, "family": fam, "calibration": cal["version"],
           "sigma_ln": float(cal["sigma_ln_resid"])}
    if fam is None or not (d > 0.0 and math.isfinite(d)):
        out.update(D90_pred=d, ratio=1.0, calibrated=False, extrapolated=False)
        return out
    f = cal["families"][fam]
    lo, hi = f["D_range"]
    dc = min(max(d, lo), hi)
    ratio = math.exp(float(f["a"]) + float(cal["b"]) * math.log(dc))
    out.update(D90_pred=d * ratio, ratio=ratio, calibrated=True, extrapolated=(d < lo or d > hi),
               D_range=[lo, hi])
    return out


def score(rank: str, shape: str, d_cert: float, cal: dict | None = None) -> float:
    """Ranking key of a candidate: D_cert (rank="certified") or D90_pred (rank="measured")."""
    if rank == "certified":
        return float(d_cert)
    return predict(shape, d_cert, cal)["D90_pred"]


def warn_if_unreliable(winner: dict, candidates: list[dict]) -> list[str]:
    """Issue MeasuredDepthWarning for an extrapolated winner and for uncalibrated candidates that the
    measured ranking demoted (they would have won on certified depth). Returns the messages."""
    msgs = []
    if winner.get("extrapolated"):
        lo, hi = winner["D_range"]
        msgs.append(f"measured ranking: winner {winner['shape']} has D_cert {winner['D_cert']:.3g} outside its "
                    f"family's calibrated range [{lo:g}, {hi:g}]; D90_pred uses the ratio at the range end")
    for c in candidates:
        if not c.get("calibrated") and c["D_cert"] > winner["D_cert"]:
            msgs.append(f"measured ranking: {c['shape']} (D_cert {c['D_cert']:.3g}) has no measured D90/D_cert "
                        f"ratio and was ranked at its certified depth")
    for m in msgs:
        warnings.warn(m, MeasuredDepthWarning, stacklevel=3)
    return msgs
