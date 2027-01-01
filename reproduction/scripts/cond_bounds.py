# SPDX-License-Identifier: GPL-3.0-or-later
"""Lower bounds drawn in Fig. 1: the unconditional data-access bound (Theorem S2) and conditional bounds that hold
only for restricted classes of algorithms (each in its stated model of computation). Input: data/bounds/."""
import paperpaths as P
import json
import numpy as np

R = P.DATA + "/"
D1_PATH = R + "bounds/statistics_side_bounds.json"
TOP_IMP = 142.37

BW_DRAM = 38.67e9
ADD_PEAK = 68.4e9          # additions per second (AVX2, non-FMA; 2 vaddps/cycle at 4.28 GHz), as in D2's C3b (was 64.0e9 on the i5)
CACHE_LINE = 64.0


def samples_of_depth():
    """Arrays (m, D): samples m that every algorithm must read (expected, under H0) to reach depth D.
    Theorem S2 (arb-certified, Lean
    GWCeiling.Q11.theoremS2_expected_cost), which replaces Q13's Theorem P sample count; the conditional
    per-sample bounds below are applied to these reads (expected costs are linear in the reads)."""
    cs = json.load(open(D1_PATH))["curves"]["S2_L2_unconditional"]["reads"]
    pts = sorted((r[0], r[1]) for r in cs if r[1] > 0)
    m = np.array([p[0] for p in pts], float)
    d = np.minimum(np.array([p[1] for p in pts], float), TOP_IMP)
    keep = np.r_[True, np.diff(d) > 0]
    return m[keep], d[keep]


def impossible(which, log_x, bytes_per_sample=6.0):
    """Solid impossible line: Fig. 1 = 1.5 operations per read (Q13 form of S2, Lean Q13.opsS2_power_lt);
    Fig. 2 = reading every required sample once at the sustained single-core DRAM bandwidth, 6 bytes per
    sample (live complex fp32 data, duty 0.75), on the reference core."""
    m, d = samples_of_depth()
    x = 1.5 * m if which == 1 else bytes_per_sample * m / BW_DRAM / 3600.0
    return np.minimum(np.interp(log_x, np.log10(x), d, left=0.0, right=TOP_IMP), TOP_IMP)


def _cost_morg(m, c_bound):
    nd = np.maximum(2.0, 0.375 * m)
    return 0.75 * m * (np.log2(nd) / np.log2(2.0 * c_bound) + 1.0)


def _cost_bl(m, mu, c_bound, gamma=0.85):
    eps = 2.0 * (1.0 - np.sqrt(1.0 - mu))
    r_frac = max(0.0, 1.0 - eps / gamma ** 2)
    nd = np.maximum(16.0, 0.375 * m)
    per_det = np.maximum(0.0, 2.0 * (r_frac * nd * (0.5 * np.log2(nd) + np.log2(1.0 - gamma)) - 0.5 * nd)
                         / np.log2(2.0 * c_bound))
    return 2.0 * per_det + 0.75 * m


# Fig. 1 (operations). key: (cost(m), legend label, line style, grey level)
FIG1 = {
    "B1": (lambda m: 2.0 * m, r"if straight-line (2 op.\ per sample)", (0, (6, 2)), "0.25"),
    # quantized-phase bucket accumulator, 2.25-3.0 per model sample at mu <= 8e-4)
    "A1b": (lambda m: _cost_bl(m, 0.2, 1.0), r"if bounded coeff., approximate bank", (0, (1, 1.5)), "0.25"),
    "A1a": (lambda m: _cost_morg(m, 1.0), r"if bounded coeff., exact transform", (0, (6, 2, 1, 2)), "0.40"),
}

# Fig. 2 (seconds on the reference core). key: (time_s(m), label, style, grey)
FIG2 = {
    "C3b": (lambda m: np.maximum(6.0 * m / BW_DRAM, 2.0 * np.maximum(2.0, 0.375 * m) * np.log2(np.maximum(2.0, 0.375 * m)) / ADD_PEAK),
            r"if bounded coeff., exact transform", (0, (1, 1.5)), "0.25"),
    "C4": (lambda m: 0.75 * m * CACHE_LINE / BW_DRAM, r"if samples are read non-contiguously", (0, (6, 2)), "0.40"),
}


def curves(which, log_x):
    """Depth D(x) on the grid log_x (log10 cost in operations for Fig. 1, log10 core-hours for Fig. 2)."""
    m, d = samples_of_depth()
    out = {}
    for key, (f, lab, ls, col) in (FIG1 if which == 1 else FIG2).items():
        x = f(m) if which == 1 else f(m) / 3600.0
        D = np.minimum(np.interp(log_x, np.log10(x), d, left=0.0, right=TOP_IMP), TOP_IMP)
        out[key] = (D, lab, ls, col)
    return out


# EVERY algorithm and would replace the solid line once refereed (D1CHK); until then it is drawn dashed like the others.
D1_SHOW = {   # key: (label, style, grey)
    "F23_real_S2": (r"if predetermined read order", (0, (2, 1, 2, 3)), "0.35"),
}


def d1_curves(which, log_x):
    import os
    if not os.path.exists(D1_PATH):
        return {}
    cs = json.load(open(D1_PATH))["curves"]
    out = {}
    for key, (lab, ls, col) in D1_SHOW.items():
        if which == 1:
            pts = sorted(cs[key]["fig1_ops"])
            x = np.array([p[0] for p in pts], float); d = np.array([p[1] for p in pts], float)
        else:   # same 6 B per sample read at the DRAM bandwidth as the solid line
            pts = sorted(cs[key]["reads"])
            x = np.array([p[0] for p in pts], float) * 6.0 / BW_DRAM / 3600.0; d = np.array([p[1] for p in pts], float)
        keep = np.r_[True, np.diff(d) > 0]
        D = np.minimum(np.interp(log_x, np.log10(x[keep]), d[keep], left=0.0, right=TOP_IMP), TOP_IMP)
        out["D1_" + key] = (D, lab, ls, col)
    return out
