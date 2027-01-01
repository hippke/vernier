# SPDX-License-Identifier: GPL-3.0-or-later
# Vernier paper reproduction: shared helpers for the published-pipeline benchmark scripts.
# Copyright (C) the Vernier authors. Licence: GPL-3.0-or-later (see the repository LICENSE).
"""Shared helpers: table loading, paper-data location, phase metric, lattice template counts, box constants."""
import json
import math
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DAY = 86400.0
YR = 365.25 * DAY
T1 = 365.0 * DAY            # model span of the one-year box
TAU = 330.0 * YR            # model age
B_HZ = 1480.0               # complex samples per second per detector
S_YEAR = 2.0 * B_HZ * YR    # complex samples of the one-year box, both detectors (barycentring pass)
A3_THETA = 1.4635           # thickness of the A3* (BCC) lattice
VBALL3 = 4.0 * math.pi / 3.0


def load(name):
    with open(os.path.join(HERE, name)) as f:
        return json.load(f)


def paper_data_dir():
    """Directory of the staged paper data (benchmark/*.json): $VERNIER_PAPER_DATA, default ../data next to this folder."""
    return os.environ.get("VERNIER_PAPER_DATA", os.path.join(HERE, "..", "data"))


def paper_data(rel):
    p = os.path.join(paper_data_dir(), rel)
    if not os.path.isfile(p):
        return None
    with open(p) as f:
        return json.load(f)


def gm(a, b):
    return math.sqrt(a * b)


def seg_metric(t):
    """phase metric of phi = 2 pi (f t + fd t^2 / 2 + fdd t^3 / 6) over sample times t, coordinates (f, fd, fdd)."""
    d = np.stack([2 * np.pi * t, np.pi * t ** 2, np.pi * t ** 3 / 3])
    d = d - d.mean(axis=1, keepdims=True)
    return d @ d.T / t.size


def gbar(Tseg, N, nts=1000):
    """semicoherent metric: mean of the N segment metrics, reference time at the span midpoint."""
    span = N * Tseg
    G = np.zeros((3, 3))
    for l in range(N):
        t = -span / 2 + l * Tseg + (np.arange(nts) + 0.5) / nts * Tseg
        G += seg_metric(t)
    return G / N


def sqrtdet(Tseg, N):
    return math.sqrt(np.linalg.det(gbar(Tseg, N)))


def vol_box(f1=20.0, f2=1500.0, tau=TAU, kdd=5.0):
    """coordinate volume with fd in [-f/tau, 0] and fdd in [0, kdd f / tau^2]."""
    return kdd / tau ** 3 * (f2 ** 3 - f1 ** 3) / 3


def n_a3(sqrtdet_g, vol, mmax):
    """A3* lattice points with covering radius^2 mmax (metric units) on a box of coordinate volume vol."""
    return sqrtdet_g * vol * A3_THETA / (VBALL3 * mmax ** 1.5)


def rel(a, b):
    return abs(a - b) / abs(b) if b else float("nan")


def sig(x, n=2):
    """round to n significant figures (paper rounding)."""
    if x == 0 or not np.isfinite(x):
        return x
    return float(f"{x:.{n}g}")


def measured_envelope():
    """Vernier CPU curve of Fig. 1: upper envelope in D90 of the injection-measured points (core-hours on the reference
    core), as in the figure script. Returns (core_h, D90) arrays or None if the staged data are missing."""
    d = paper_data("benchmark/cpu_measured_d90.json")
    if d is None:
        return None
    pts = sorted(d["points"], key=lambda p: p["core_h"])
    env, best = [], -1.0
    for p in pts:
        if p["D90"] > best:
            env.append(p)
            best = p["D90"]
    return np.array([p["core_h"] for p in env]), np.array([p["D90"] for p in env])


def t_vernier(D, env):
    """Vernier CPU core-hours at depth D: log-linear interpolation of the measured envelope (figure script rule)."""
    mx, my = env
    if D < my[0] or D > my[-1]:
        return float("nan")
    return float(10.0 ** np.interp(D, my, np.log10(mx)))
