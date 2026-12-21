# SPDX-License-Identifier: GPL-3.0-or-later
"""Twins of the bank primitives (src/bank/): exact template counts per tile, child bounds, offset laws.

The count twin repeats the C membership arithmetic (src/bank/bank.c) operation by operation in IEEE double, so that
`BankTile.count()` equals `vn_bank_count` exactly (tests/unit/test_bank_twin.py). Geometry (bank_internal.h):

    theta = O + gen (N + s),  N in Z^3,  O = centre of the box's bounding rectangle,  s = shift in lattice units,

gen upper triangular; A3* (BCC) = {N0 = N1 = N2 mod 2}, gen = U^-1 a/2 (a = 4 R / sqrt 5); A2* (hex) = {N0 = N1 mod 2},
gen = U^-1 diag(a/2, a sqrt3/2) (a = sqrt3 R); U^T U = metric (G_semi(L, N) or G_coh(T)), R = sqrt(mu). Padding (R2 /
AUDIT_R7): every box halfspace moves out by the support of the covering set. Tiles partition the padded box bank with
half-open interior faces. Children (minkowski_ellipsoid): child lattice points in the outer ellipsoid of the parent
covering ellipsoid mu_p G_p^-1 and the child covering ellipsoid, t minimising the determinant on N4's grid.
"""
from fractions import Fraction
import math
import os

import numpy as np

from .twins import Twin, register

KIND = {"fftgrid": 0, "a3star": 1, "a2star": 2, "rect_fmean": 3, "children": 4}
KIND_NAME = {v: k for k, v in KIND.items()}
PI = 3.14159265358979323846
I64_SAFE = 4.0e18
VBALL = 4.0 * math.pi / 3.0
CELL_VOL_C = {1: 4.0, 2: 2.0, 0: 1.0, 3: 1.0}   # c-space volume per lattice point (A3*: 2^3 / 2, A2*: 2^2 / 2, rect: 1)


# ------------------------------------------------------------------------------------------------- Philox (rng)
_M0, _M1, _W0, _W1 = 0xD2511F53, 0xCD9E8D57, 0x9E3779B9, 0xBB67AE85
_U32 = 0xFFFFFFFF


def philox4x32_10(ctr, key):
    c0, c1, c2, c3 = ctr
    k0, k1 = key
    for r in range(10):
        if r:
            k0 = (k0 + _W0) & _U32
            k1 = (k1 + _W1) & _U32
        p0 = _M0 * c0
        p1 = _M1 * c2
        hi0, lo0 = p0 >> 32, p0 & _U32
        hi1, lo1 = p1 >> 32, p1 & _U32
        c0, c1, c2, c3 = hi1 ^ c1 ^ k0, lo1, hi0 ^ c3 ^ k1, lo0
    return c0, c1, c2, c3


RNG_PURPOSE = {"bank_shift": 1, "subbin_shift": 2, "column_shift": 3, "child_shift": 4, "injection": 5, "test": 15}
TILE_BOX = 0xFFFFFFFF


def rng_stream(seed, stage, tile, purpose, stream):
    """vn_rng_stream_make: (key0, key1, ctr2, ctr3)."""
    p = RNG_PURPOSE[purpose] if isinstance(purpose, str) else int(purpose)
    return (seed & _U32, (seed >> 32) & _U32, tile & _U32,
            (stage & 0xFF) | ((p & 0xFF) << 8) | ((stream & 0xFFFF) << 16))


def rng_u01(s, index):
    o = philox4x32_10((index & _U32, (index >> 32) & _U32, s[2], s[3]), (s[0], s[1]))
    x = (o[1] << 32) | o[0]
    return float(x >> 11) * 2.0 ** -53


# ------------------------------------------------------------------------------------------------- metric
def gsemi(L, N):
    """G_semi(L, N) of N4 scbcc.py, same operation order as src/bank/metric.c."""
    Tg = L / float(N)
    g2 = float(N) * float(N)
    Tg2 = Tg * Tg
    Tg4 = Tg2 * Tg2
    Tg6 = Tg4 * Tg2
    m2 = Tg2 * (g2 - 1.0) / 12.0
    m4 = Tg4 * (g2 - 1.0) * (3.0 * g2 - 7.0) / 240.0
    v1, v2, v3, c13 = Tg2 / 12.0, Tg4 / 720.0, Tg6 / (36.0 * 448.0), Tg4 / 480.0
    s = (2.0 * PI) * (2.0 * PI)
    G = [[0.0] * 3 for _ in range(3)]
    G[0][0] = v1 * s
    G[0][2] = G[2][0] = (0.5 * v1 * m2 + c13) * s
    G[1][1] = (v1 * m2 + v2) * s
    G[2][2] = (0.25 * v1 * m4 + v2 * m2 + v3 + c13 * m2) * s
    return G


def stage_metric(stage, metric, t_centre=0.0):
    if metric == "semi":
        G0 = gsemi(stage["L"], stage["N"])
    elif metric == "coh":
        G0 = gsemi(stage["T"], 1)
    else:
        raise ValueError("lattice needs metric 'semi' or 'coh'")
    if t_centre == 0.0:
        return G0
    t = t_centre
    A = [[1.0, t, 0.5 * t * t], [0.0, 1.0, t], [0.0, 0.0, 1.0]]
    GA = [[G0[i][0] * A[0][j] + G0[i][1] * A[1][j] + G0[i][2] * A[2][j] for j in range(3)] for i in range(3)]
    return [[A[0][i] * GA[0][j] + A[1][i] * GA[1][j] + A[2][i] * GA[2][j] for j in range(3)] for i in range(3)]


def chol_upper(G, n):
    U = [[0.0] * 3 for _ in range(3)]
    U[0][0] = math.sqrt(G[0][0])
    U[0][1] = G[0][1] / U[0][0]
    U[1][1] = math.sqrt(G[1][1] - U[0][1] * U[0][1])
    if n == 2:
        return U
    U[0][2] = G[0][2] / U[0][0]
    U[1][2] = (G[1][2] - U[0][1] * U[0][2]) / U[1][1]
    U[2][2] = math.sqrt(G[2][2] - U[0][2] * U[0][2] - U[1][2] * U[1][2])
    return U


def inv_upper(U, n):
    Ui = [[0.0] * 3 for _ in range(3)]
    Ui[0][0] = 1.0 / U[0][0]
    if n == 1:
        return Ui
    Ui[1][1] = 1.0 / U[1][1]
    Ui[0][1] = -(U[0][1] * Ui[1][1]) / U[0][0]
    if n == 2:
        return Ui
    Ui[2][2] = 1.0 / U[2][2]
    Ui[1][2] = -(U[1][2] * Ui[2][2]) / U[1][1]
    Ui[0][2] = -(U[0][1] * Ui[1][2] + U[0][2] * Ui[2][2]) / U[0][0]
    return Ui


# ------------------------------------------------------------------------------------------------- box
def box_bounds(box):
    f0, f1 = box["f"]
    lo, hi = [f0, 0.0, 0.0], [f1, 0.0, 0.0]
    fd = box["fd"]
    if fd["rule"] == "range":
        lo[1], hi[1] = fd["lo"], fd["hi"]
    else:
        lo[1], hi[1] = -f1 / fd["tau_s"], 0.0
    fdd = box["fdd"]
    if fdd["rule"] == "range":
        lo[2], hi[2] = fdd["lo"], fdd["hi"]
    elif fdd["rule"] == "age":
        lo[2], hi[2] = 0.0, fdd["k_hi"] * f1 / (box_tau_fdd(box) * box_tau_fdd(box))
    else:
        q_min = 0.0 if (lo[1] <= 0.0 <= hi[1]) else min(lo[1] * lo[1], hi[1] * hi[1])
        q_max = max(lo[1] * lo[1], hi[1] * hi[1])
        v = [n * q / f for n in (fdd["n_lo"], fdd["n_hi"]) for q in (q_min, q_max) for f in (f0, f1)]
        lo[2], hi[2] = min(v), max(v)
    return lo, hi


def box_tau(box):
    """vn_box.tau_s: fd's age (plan decoder: fd's tau, else fdd's)."""
    if box["fd"]["rule"] == "age":
        return box["fd"]["tau_s"]
    return box["fdd"].get("tau_s", 0.0)


def box_tau_fdd(box):
    """Age of the fdd rule (ABI 2, B3: vn_box.tau_fdd_s, falling back to tau_s)."""
    t = box["fdd"].get("tau_s", 0.0) if box["fdd"]["rule"] == "age" else 0.0
    return t if t > 0 else box_tau(box)


# ------------------------------------------------------------------------------------------------- plan geometry
def plan_tile_size(plan):
    """Tile extent (f, fd, fdd) of the plan's tiling: equal slices of the bounding rectangle (src/exec/tiles.c)."""
    lo, hi = box_bounds(plan["box"])  # = tiles.c box_bounds
    t = plan["prep"].get("tile", {})
    steps = (t.get("df_hz", 0.0), t.get("dfd", 0.0), t.get("dfdd", 0.0))
    out = []
    for d in range(3):
        ext, st = hi[d] - lo[d], steps[d]
        n = 1
        if st > 0 and ext > 0:
            n = max(1, int(math.ceil(ext / st * (1 - 1e-12))))
        out.append(ext / n)
    return out


def plan_tiles(plan, ids=None):
    """Tile dicts of the plan's tiling, the same numbers as vn_plan_tile (src/exec/tiles.c): equal slices of the
    bounding rectangle, edge tiles carrying the exact box bounds, id = (i_f n_fd + i_fd) n_fdd + i_fdd. ids: subset
    (default all). Only the bank-relevant fields (f, fd, fdd, centres) are filled."""
    lo, hi = box_bounds(plan["box"])
    t = plan["prep"].get("tile", {})
    steps = (t.get("df_hz", 0.0), t.get("dfd", 0.0), t.get("dfdd", 0.0))
    g = []
    for d in range(3):
        ext, st = hi[d] - lo[d], steps[d]
        g.append(max(1, int(math.ceil(ext / st * (1 - 1e-12)))) if (st > 0 and ext > 0) else 1)
    n = g[0] * g[1] * g[2]
    g0 = plan_bank_geom(plan, 0)
    fb_anchor = (g0["step"][0] if g0["step"][0] > 0 else g0["f_bin_hz"]) if g0["anchored"] else 0.0
    out = []
    for tid in (range(n) if ids is None else ids):
        idx = (tid // (g[1] * g[2]), (tid // g[2]) % g[1], tid % g[2])
        tile = {"id": tid}
        for d, key in enumerate(("f", "fd", "fdd")):
            w = (hi[d] - lo[d]) / g[d]
            a = lo[d] + w * idx[d]
            b = hi[d] if idx[d] == g[d] - 1 else lo[d] + w * (idx[d] + 1)
            tile[key] = [a, b]
            # centre track = what prep removes; dechirp "none": (f_c, 0, 0) (src/exec/tiles.c)
            dc = plan["prep"].get("dechirp", "tile_centre") == "tile_centre" or key == "f"
            tile[key + "_c"] = 0.5 * (a + b) if dc else 0.0
        if fb_anchor:                                                     # I4 (tiles.c): f_c on one bin grid
            tile["f_c"] = lo[0] + math.floor((tile["f_c"] - lo[0]) / fb_anchor + 0.5) * fb_anchor
        out.append(tile)
    return out


def _stage_centre(plan, st):
    """Midpoint of the stage's blocks relative to refTime (src/exec/plan.c stage_centre)."""
    w0, w1 = plan["data"]["window_gps"]
    W, T = w1 - w0, st["T"]
    n = int(math.floor(W / T + 1e-9))
    if n < 1 or not T > 0:
        return 0.0
    t0 = w0 + 0.5 * (W - n * T) - plan["box"]["ref_time_gps"]
    seg = st.get("segments", {"select": "central"})
    sel = seg.get("select")
    if sel == "list":
        lst = seg["list"]
        if not lst:
            return 0.0
        s = 0.0
        for g in lst:
            s += t0 + (g + 0.5) * T
        c = s / len(lst)
        return 0.0 if abs(c) < 1e-9 * T else c
    if sel == "all":
        if n <= 512:
            s = 0.0
            for g in range(n):
                s += t0 + (g + 0.5) * T
            c = s / n
        else:
            c = t0 + 0.5 * n * T
        return 0.0 if abs(c) < 1e-9 * T else c
    # Central window: minimize |t0 + (a + 0.5 * N) * T| over a in [0, n - N] (strictly V-shaped in a)
    N = min(st["N"], n)
    if N <= 0:
        return 0.0
    a_max = n - N
    a_real = -t0 / T - 0.5 * N
    a_lo = max(0, min(a_max, int(math.floor(a_real)) - 1))
    a_hi = max(0, min(a_max, int(math.ceil(a_real)) + 1))
    best, bestv = 0, abs(t0 + 0.5 * N * T)
    for a in range(a_lo, a_hi + 1):
        ca = abs(t0 + (a + 0.5 * N) * T)
        if ca < bestv - 1e-9 * T:
            bestv, best = ca, a
    if N <= 512:
        s = 0.0
        for g in range(best, best + N):
            s += t0 + (g + 0.5) * T
        c = s / N
    else:
        c = t0 + (best + 0.5 * N) * T
    return 0.0 if abs(c) < 1e-9 * T else c


def plan_bank_geom(plan, k):
    """ABI 3 (R1) geometry of stage k's bank as the C plan decoder fills it (src/exec/plan.c derive): f_bin_hz,
    step, t_centre, nest_cell. Pass the result as BankTile(..., **geom) or as the twins' ctx['geom']."""
    st = plan["stages"][k]
    spec = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    b = st["bank"]
    lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
    eff_P = 2 if spec["kind"] in ("dib", "h4", "sc_a") else spec["P"]
    g = {"f_bin_hz": 1.0 / (eff_P * spec["T_seg"]), "step": [0.0, 0.0, 0.0], "t_centre": _stage_centre(plan, st),
         "nest_cell": [0.0, 0.0, 0.0], "anchored": False}
    given = list(b.get("step", [])) + [0.0] * 3
    if lk in ("fftgrid", "rect_fmean") and any(x > 0 for x in given[:3]):
        g["step"] = [float(x) for x in given[:3]]                       # I7a: the plan's explicit bank.step
    elif lk in ("fftgrid", "rect_fmean") and st["combine"]["kind"] in ("COH_SEGCOMB", "COH_DIRECT"):
        # I7a: coherent-stage rule (plan.c derive): f 1/(P T_k), fd / fdd from the coherent metric diagonal
        T, P, pi2 = float(st["T"]), float(spec["P"]), 9.869604401089358
        m = b["mu"] if b.get("mu", 0) > 0 else pi2 / (12.0 * P * P)
        g["step"][0] = 1.0 / (P * T)
        if st["combine"]["kind"] == "COH_SEGCOMB" and st["combine"].get("G", 1) > 1 and b["kind"] != "children":
            g["step"][0] = 1.0 / (2.0 * T)                                # full-bank COH_SEGCOMB, G > 1
        g["step"][1] = 2.0 * math.sqrt(m / (pi2 * T * T * T * T / 180.0))
        lo, hi = box_bounds(plan["box"])
        if hi[2] > lo[2]:
            g["step"][2] = 2.0 * math.sqrt(m / (pi2 * T * T * T * T * T * T / 4032.0))
    elif lk in ("fftgrid", "rect_fmean") and (
        st["combine"]["kind"] == "INCOH_TREE"
        or (
            st["combine"]["kind"] == "INCOH_DIRECT"
            and st["N"] > 1
            and (
                (spec.get("cols", {}).get("fd", 1) <= 1 and spec.get("cols", {}).get("fdd", 1) <= 1)
                or (k > 0 and b["kind"] == "children" and plan["stages"][k - 1]["combine"]["kind"] == "INCOH_TREE")
            )
        )
    ):
        # Inter-segment drift lattice (mirrors plan.c derive): 1-bin linear drift and 2-bin CS-FDMT sagitta
        lo, hi = box_bounds(plan["box"])
        fd_span, fdd_span = hi[1] - lo[1], hi[2] - lo[2]
        dt_span = 0.0
        n_leaves = int(st["N"])
        if st["combine"]["kind"] == "INCOH_TREE":
            tr = st["combine"].get("tree", {})
            G_inc = int(tr.get("G_inc", 1))
            if G_inc <= 0:
                G_inc = 1
            L_tree = int(tr.get("L", 0))
            if L_tree == 0:
                leaves = (int(st["N"]) + G_inc - 1) // G_inc
                while (1 << L_tree) < leaves and L_tree < 15:
                    L_tree += 1
            n_leaves = 1 << L_tree
            if n_leaves > 1:
                dt_span = float(n_leaves - 1) * float(G_inc) * float(spec["T_seg"])
        else:
            dt_span = float(int(st["N"]) - 1) * float(spec["T_seg"])
        if dt_span > 0.0 and fd_span > 0.0:
            s_fd = g["f_bin_hz"] / dt_span
            if s_fd < fd_span:
                g["step"][1] = s_fd
        if n_leaves >= 4 and g["step"][1] > 0.0 and dt_span > 0.0 and fdd_span > 0.0:
            s_fdd = 16.0 * g["f_bin_hz"] / (dt_span * dt_span)
            if s_fdd < fdd_span:
                g["step"][2] = s_fdd
    elif lk in ("fftgrid", "rect_fmean"):
        g["anchored"] = True                                              # I4: on the provider's bins / columns
        tsz = plan_tile_size(plan)
        cols = spec.get("cols", {})
        ncol = (1, cols.get("fd", 1), cols.get("fdd", 1))
        for d in (1, 2):
            if ncol[d] > 1 and tsz[d] > 0:
                g["step"][d] = tsz[d] / ncol[d]
        if g["step"][2] > 0 and not g["step"][1] > 0 and tsz[1] > 0:
            g["step"][1] = tsz[1]
        c = st["combine"]
        if c["kind"] == "MAXPLUS_TRACK" and spec["emit"] == "complex" and c.get("G", 1) > 1:
            g["step"][0] = g["f_bin_hz"] / c["G"]                         # fused blocks: bins of T_k (plan.c)
    if lk in ("fftgrid", "rect_fmean") and b.get("shift") == "nested" and k > 0:
        pb = plan["stages"][k - 1]["bank"]
        plk = pb.get("lattice", pb["kind"]) if pb["kind"] == "children" else pb["kind"]
        if plk in ("fftgrid", "rect_fmean"):
            pg = plan_bank_geom(plan, k - 1)
            g["nest_cell"] = [pg["step"][0] if pg["step"][0] > 0 else pg["f_bin_hz"], pg["step"][1],
                              pg["step"][2]]
    g["step"], g["nest_cell"] = tuple(g["step"]), tuple(g["nest_cell"])
    return g


# ------------------------------------------------------------------------------------------------- bank tile
def _even_round(x):
    return 2.0 * math.floor(0.5 * x + 0.5)


def _exact_dot_int(a, b):
    """Exact Python int sum(a_i * b_i) for non-negative int64 arrays (len <= 65536) without int64 overflow."""
    if a.size == 0:
        return 0
    amax = int(a.max())
    bmax = int(b.max())
    if amax == 0 or bmax == 0:
        return 0
    if amax * bmax * a.size < (1 << 62):
        return int(np.sum(a * b, dtype=np.int64))
    # 24-bit limbs: each limb < 2^24, product < 2^48, sum of <= 65536 terms < 2^64 (exact in uint64).
    M = (1 << 24) - 1
    a0 = (a & M).astype(np.uint64)
    a1 = ((a >> 24) & M).astype(np.uint64)
    a2 = (a >> 48).astype(np.uint64)
    b0 = (b & M).astype(np.uint64)
    b1 = ((b >> 24) & M).astype(np.uint64)
    b2 = (b >> 48).astype(np.uint64)
    c0 = int(np.sum(a0 * b0, dtype=np.uint64))
    c1 = int(np.sum(a0 * b1, dtype=np.uint64)) + int(np.sum(a1 * b0, dtype=np.uint64))
    c2 = (int(np.sum(a0 * b2, dtype=np.uint64)) + int(np.sum(a1 * b1, dtype=np.uint64))
          + int(np.sum(a2 * b0, dtype=np.uint64)))
    c3 = int(np.sum(a1 * b2, dtype=np.uint64)) + int(np.sum(a2 * b1, dtype=np.uint64))
    c4 = int(np.sum(a2 * b2, dtype=np.uint64))
    return c0 + (c1 << 24) + (c2 << 48) + (c3 << 72) + (c4 << 96)


def _floor_sum(n, m, a, b):
    """Exact sum_{i=0}^{n-1} floor((a * i + b) / m) for n >= 0, m > 0 via the Euclidean lattice algorithm."""
    ans = 0
    while True:
        if a >= m or a < 0:
            q, a = divmod(a, m)
            ans += (n - 1) * n // 2 * q
        if b >= m or b < 0:
            q, b = divmod(b, m)
            ans += n * q
        y_max = a * n + b
        if y_max < m:
            break
        n, b = divmod(y_max, m)
        m, a = a, m
    return ans


def _float_floor_sum_shifted(n, slope, intercept, k0):
    """Exact sum_{i=0}^{n-1} floor(slope * (k0 + i) + intercept) using exact dyadic rationals."""
    if n <= 0:
        return 0
    if slope == 0.0:
        return n * math.floor(intercept)
    fa = Fraction(slope)
    fb = Fraction(intercept)
    d = max(fa.denominator, fb.denominator)
    a = fa.numerator * (d // fa.denominator)
    b = a * int(k0) + fb.numerator * (d // fb.denominator)
    return _floor_sum(int(n), d, a, b)


def _sum_upper_line(ka, kb, slope, intercept, op):
    n = kb - ka
    if n <= 0:
        return 0
    if not op:
        return _float_floor_sum_shifted(n, slope, intercept, ka)
    return -_float_floor_sum_shifted(n, -slope, -intercept, ka) - n


def _sum_lower_line(ka, kb, slope, intercept, op):
    n = kb - ka
    if n <= 0:
        return 0
    if not op:
        return -_float_floor_sum_shifted(n, -slope, -intercept, ka)
    return _float_floor_sum_shifted(n, slope, intercept, ka) + n


# Tier 4 (analytic polytope volume / cell) is NOT an upper bound of the lattice count (boundary term of either sign),
# and twin counts feed the certificates' K bounds: it is opt-in for planning estimates only (VERNIER_TWIN_VOLUME_COUNT=1).
_VOLUME_COUNT = os.environ.get("VERNIER_TWIN_VOLUME_COUNT", "0") not in ("", "0")


def _clip_polyhedron_volume(box_lo, box_hi, halfspaces):
    """Exact volume of convex 3D polytope {x in [box_lo, box_hi] : a_i . x <= b_i} via Sutherland-Hodgman."""
    x0, y0, z0 = box_lo
    x1, y1, z1 = box_hi
    if x0 >= x1 or y0 >= y1 or z0 >= z1:
        return 0.0
    faces = [
        ((-1.0, 0.0, 0.0), [(x0, y0, z0), (x0, y0, z1), (x0, y1, z1), (x0, y1, z0)]),
        ((1.0, 0.0, 0.0), [(x1, y0, z0), (x1, y1, z0), (x1, y1, z1), (x1, y0, z1)]),
        ((0.0, -1.0, 0.0), [(x0, y0, z0), (x1, y0, z0), (x1, y0, z1), (x0, y0, z1)]),
        ((0.0, 1.0, 0.0), [(x0, y1, z0), (x0, y1, z1), (x1, y1, z1), (x1, y1, z0)]),
        ((0.0, 0.0, -1.0), [(x0, y0, z0), (x0, y1, z0), (x1, y1, z0), (x1, y0, z0)]),
        ((0.0, 0.0, 1.0), [(x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1)]),
    ]
    for (a0, a1, a2), b, op in halfspaces:
        norm = math.sqrt(a0 * a0 + a1 * a1 + a2 * a2)
        if norm == 0.0:
            if (0.0 >= b) if op else (0.0 > b):
                return 0.0
            continue
        na = (a0 / norm, a1 / norm, a2 / norm)
        nb = b / norm
        scale = max(1.0, abs(nb), abs(x1 - x0), abs(y1 - y0), abs(z1 - z0))
        eps = 1e-12 * scale
        new_faces = []
        cap_pts = []
        for fn, verts in faces:
            vals = [na[0] * v[0] + na[1] * v[1] + na[2] * v[2] - nb for v in verts]
            if all(v <= eps for v in vals):
                new_faces.append((fn, verts))
                for v, val in zip(verts, vals):
                    if abs(val) <= eps:
                        cap_pts.append(v)
                continue
            if all(v >= -eps for v in vals):
                continue
            out = []
            nv = len(verts)
            for i in range(nv):
                p1, v1 = verts[i], vals[i]
                p2, v2 = verts[(i + 1) % nv], vals[(i + 1) % nv]
                in1 = v1 <= eps
                in2 = v2 <= eps
                if in1:
                    out.append(p1)
                    if abs(v1) <= eps:
                        cap_pts.append(p1)
                if in1 != in2:
                    t = v1 / (v1 - v2)
                    ip = (p1[0] + t * (p2[0] - p1[0]),
                          p1[1] + t * (p2[1] - p1[1]),
                          p1[2] + t * (p2[2] - p1[2]))
                    out.append(ip)
                    cap_pts.append(ip)
            cleaned = []
            for p in out:
                if not cleaned or (abs(p[0] - cleaned[-1][0]) + abs(p[1] - cleaned[-1][1])
                                   + abs(p[2] - cleaned[-1][2]) > eps):
                    cleaned.append(p)
            if len(cleaned) >= 2 and (abs(cleaned[0][0] - cleaned[-1][0]) + abs(cleaned[0][1] - cleaned[-1][1])
                                      + abs(cleaned[0][2] - cleaned[-1][2]) <= eps):
                cleaned.pop()
            if len(cleaned) >= 3:
                new_faces.append((fn, cleaned))
        if len(cap_pts) >= 3:
            uniq = []
            for p in cap_pts:
                if not any(abs(p[0] - q[0]) + abs(p[1] - q[1]) + abs(p[2] - q[2]) <= 10.0 * eps for q in uniq):
                    uniq.append(p)
            if len(uniq) >= 3:
                cx = sum(p[0] for p in uniq) / len(uniq)
                cy = sum(p[1] for p in uniq) / len(uniq)
                cz = sum(p[2] for p in uniq) / len(uniq)
                ref = (1.0, 0.0, 0.0) if abs(na[0]) < 0.9 else (0.0, 1.0, 0.0)
                ux = ref[1] * na[2] - ref[2] * na[1]
                uy = ref[2] * na[0] - ref[0] * na[2]
                uz = ref[0] * na[1] - ref[1] * na[0]
                un = math.sqrt(ux * ux + uy * uy + uz * uz)
                ux, uy, uz = ux / un, uy / un, uz / un
                wx = na[1] * uz - na[2] * uy
                wy = na[2] * ux - na[0] * uz
                wz = na[0] * uy - na[1] * ux
                uniq.sort(key=lambda p: math.atan2((p[0] - cx) * wx + (p[1] - cy) * wy + (p[2] - cz) * wz,
                                                   (p[0] - cx) * ux + (p[1] - cy) * uy + (p[2] - cz) * uz))
                new_faces.append((na, uniq))
        faces = new_faces
        if not faces:
            return 0.0
    all_v = [v for _, vs in faces for v in vs]
    cx = sum(v[0] for v in all_v) / len(all_v)
    cy = sum(v[1] for v in all_v) / len(all_v)
    cz = sum(v[2] for v in all_v) / len(all_v)
    vol = 0.0
    for _fn, vs in faces:
        v0 = (vs[0][0] - cx, vs[0][1] - cy, vs[0][2] - cz)
        for i in range(1, len(vs) - 1):
            v1 = (vs[i][0] - cx, vs[i][1] - cy, vs[i][2] - cz)
            v2 = (vs[i + 1][0] - cx, vs[i + 1][1] - cy, vs[i + 1][2] - cz)
            det = (v0[0] * (v1[1] * v2[2] - v1[2] * v2[1])
                   - v0[1] * (v1[0] * v2[2] - v1[2] * v2[0])
                   + v0[2] * (v1[0] * v2[1] - v1[1] * v2[0]))
            vol += det / 6.0
    return abs(vol)


class BankTile:
    """Twin of vn_bank_tile + the region logic of bank.c. `stage` is the plan stage dict, `box` the plan box dict
    (with 'pad': 'R2' | 'none', 'rect_at_fmax'), `tile` a dict with f, fd, fdd (pairs) and f_c, fd_c, fdd_c."""

    def __init__(self, stage, box, tile, seed=0, rng=None, f_bin_hz=0.0, step=(0.0, 0.0, 0.0), t_centre=0.0,
                 nest_cell=(0.0, 0.0, 0.0), anchored=False):
        b = stage["bank"]
        self.stage, self.box, self.tile = stage, box, tile
        lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
        self.kind = KIND[lk]
        self.children_bank = b["kind"] == "children"
        gen = [[0.0] * 3 for _ in range(3)]
        if lk in ("a3star", "a2star"):
            n = 3 if lk == "a3star" else 2
            G = stage_metric(stage, b["metric"], t_centre)
            U = chol_upper(G, n)
            Ui = inv_upper(U, n)
            R = math.sqrt(b["mu"])
            if n == 3:
                a = 4.0 * R / math.sqrt(5.0)
                sc = [0.5 * a] * 3
            else:
                a = math.sqrt(3.0) * R
                sc = [0.5 * a, 0.5 * a * math.sqrt(3.0), 0.0]
            gen = [[Ui[i][j] * sc[j] for j in range(3)] for i in range(3)]
            q0, kap = b.get("f_stride_q0", 0), b.get("contraction", 0.0)
            comb = stage.get("combine") or {}
            ck, cv = comb.get("kind", ""), comb.get("variant", "")
            g_comb = int(comb.get("G", 1) or 1)
            need_fbin = (
                (ck == "COH_DIRECT" and cv != "dft" and g_comb <= 1)
                or (ck == "INCOH_DIRECT" and cv == "bcc")
            )
            if f_bin_hz > 0 and (q0 > 0 or kap > 0):
                stp = 2.0 * gen[0][0]
                q = float(q0) if q0 > 0 else math.floor(stp / f_bin_hz)
                q = max(q, 1.0)
                if q * f_bin_hz > stp * (1.0 + 1e-12):
                    raise ValueError("integer stride larger than the lattice step")
                gen[0][0] = 0.5 * (q * f_bin_hz)
                self.f_stride = int(q)
            elif f_bin_hz > 0 and need_fbin:
                stp = 2.0 * gen[0][0]
                if f_bin_hz > stp * (1.0 + 1e-12):
                    raise ValueError("integer stride larger than the lattice step")
            elif kap > 0:
                gen[0][0] = gen[0][0] * kap
            elif q0 > 0:
                raise ValueError("f_stride_q0 needs f_bin_hz")
        else:
            st0 = step[0] if step[0] > 0 else f_bin_hz
            comb = stage.get("combine") or {}
            ck, cv = comb.get("kind", ""), comb.get("variant", "")
            g_comb = int(comb.get("G", 1) or 1)
            if f_bin_hz > 0 and ck == "COH_DIRECT" and cv != "dft" and g_comb <= 1:
                if f_bin_hz > st0 * (1.0 + 1e-12):
                    raise ValueError("FFT bin spacing larger than the lattice step")
            gen[0][0], gen[1][1], gen[2][2] = st0, step[1], step[2]
            if lk == "rect_fmean":
                m1, m2 = t_centre, stage["L"] * stage["L"] / 12.0 + t_centre * t_centre
                gen[0][1] = -m1 * step[1]
                gen[0][2] = -0.5 * m2 * step[2]
        self.gen = gen
        self.active = [gen[d][d] != 0.0 for d in range(3)]
        self.ndim = sum(self.active)
        per = 2.0 if self.parity else 1.0
        self.shift = [0.0, 0.0, 0.0]
        self.anchored = bool(anchored) and not self.parity
        if self.anchored:
            # I4 (bank.c): nodes on the provider's bins (f_c + m f_step) and column centres (box_lo + (j + 1/2) step)
            blo, bhi = box_bounds(box)
            O = [0.5 * (blo[d] + bhi[d]) for d in range(3)]
            for d in (1, 2):
                if self.active[d]:
                    a = blo[d] + 0.5 * gen[d][d]
                    u = (a - O[d]) / gen[d][d]
                    self.shift[d] = u - math.floor(u)
            fa, fo = tile["f_c"], O[0]
            if lk == "rect_fmean":
                m1, m2 = t_centre, stage["L"] * stage["L"] / 12.0 + t_centre * t_centre
                a1, a2 = blo[1] + 0.5 * gen[1][1], blo[2] + 0.5 * gen[2][2]
                fa = tile["f_c"] + (m1 * a1 if self.active[1] else 0.0) + (0.5 * m2 * a2 if self.active[2] else 0.0)
                fo = O[0] + m1 * O[1] + 0.5 * m2 * O[2]
            u0 = (fa - fo) / gen[0][0]
            self.shift[0] = u0 - math.floor(u0)
        elif b.get("shift", "none") != "none":
            if rng is None:
                purpose = "child_shift" if self.children_bank else "bank_shift"
                rng = rng_stream(seed, stage["k"], TILE_BOX, purpose, b.get("rng_stream", 0))
            for d in range(3):
                if self.active[d]:
                    u = rng_u01(rng, d)
                    if b["shift"] == "nested" and nest_cell[d] > 0 and not self.parity:
                        self.shift[d] = (nest_cell[d] / gen[d][d]) * u
                    else:
                        self.shift[d] = per * u
        self.region = self._region(tile_faces=not self.children_bank)
        r = self.region
        self.origin = [(r["O"][d] - r["tc"][d]) + (gen[d][0] * float(r["nt"][0]) + gen[d][1] * float(r["nt"][1])
                                                     + gen[d][2] * float(r["nt"][2])) for d in range(3)]
        self.lo, self.hi = self._cbox(r)

    @property
    def parity(self):
        return self.kind in (1, 2)

    # --- covering geometry
    def cinv(self):
        if self.kind == 1:
            return [1.25, 1.25, 1.25]
        if self.kind == 2:
            return [4.0 / 3.0, 4.0 / 9.0, 0.0]
        return [self.ndim / 4.0 if self.active[d] else 0.0 for d in range(3)]

    def cover_Q(self):
        ci, g = self.cinv(), self.gen
        return [[g[i][0] * ci[0] * g[j][0] + g[i][1] * ci[1] * g[j][1] + g[i][2] * ci[2] * g[j][2]
                 for j in range(3)] for i in range(3)]

    def pad(self, n):
        if self.parity:
            Q = self.cover_Q()
            q = 0.0
            for i in range(3):
                q = q + n[i] * (Q[i][0] * n[0] + Q[i][1] * n[1] + Q[i][2] * n[2])
            return math.sqrt(q if q > 0.0 else 0.0)
        s = 0.0
        g = self.gen
        for k in range(1 if self.anchored else 3):  # anchored (I4): no fd / fdd padding
            if self.active[k]:
                s = s + abs(n[0] * g[0][k] + n[1] * g[1][k] + n[2] * g[2][k])
        return 0.5 * s

    # --- region (bank.c vn__region_make)
    def _region(self, tile_faces):
        box, tile = self.box, self.tile
        lo, hi = box_bounds(box)
        O = [0.5 * (lo[d] + hi[d]) for d in range(3)]
        tc = [tile["f_c"], tile["fd_c"], tile["fdd_c"]]
        pad = box.get("pad", "R2") == "R2"
        rect = bool(box.get("rect_at_fmax", False))
        E = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
        M = [[-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]]
        pp = [self.pad(E[d]) if pad else 0.0 for d in range(3)]
        pm = [self.pad(M[d]) if pad else 0.0 for d in range(3)]
        hs = []
        blo, bhi = [0.0] * 3, [0.0] * 3

        def add(n0, n1, n2, b, op=False):
            hs.append(((float(n0), float(n1), float(n2)), b, op))

        add(-1, 0, 0, -lo[0] + pm[0])
        add(1, 0, 0, hi[0] + pp[0])
        blo[0], bhi[0] = lo[0] - pm[0], hi[0] + pp[0]
        tau = box_tau(box)
        if box["fd"]["rule"] == "age" and not rect:
            n = (-1.0 / tau, -1.0, 0.0)
            p = self.pad(n) if pad else 0.0
            add(n[0], n[1], n[2], p)
            add(0, 1, 0, 0.0 + pp[1])
            blo[1], bhi[1] = -bhi[0] / tau - p, pp[1]
        else:
            add(0, -1, 0, -lo[1] + pm[1])
            add(0, 1, 0, hi[1] + pp[1])
            blo[1], bhi[1] = lo[1] - pm[1], hi[1] + pp[1]
        if box["fdd"]["rule"] == "age" and not rect:
            tf = box_tau_fdd(box)
            kt = box["fdd"]["k_hi"] / (tf * tf)
            n = (-kt, 0.0, 1.0)
            p = self.pad(n) if pad else 0.0
            add(0, 0, -1, 0.0 + pm[2])
            add(n[0], n[1], n[2], p)
            blo[2], bhi[2] = -pm[2], kt * bhi[0] + p
        else:
            add(0, 0, -1, -lo[2] + pm[2])
            add(0, 0, 1, hi[2] + pp[2])
            blo[2], bhi[2] = lo[2] - pm[2], hi[2] + pp[2]
        if tile_faces:
            tl = [tile["f"], tile["fd"], tile["fdd"]]
            for d in range(3):
                tol = 1e-12 * (abs(lo[d]) + abs(hi[d]))
                if tl[d][0] > lo[d] + tol:
                    nl = [0.0, 0.0, 0.0]
                    nl[d] = -1.0
                    add(nl[0], nl[1], nl[2], -tl[d][0])
                    if tl[d][0] > blo[d]:
                        blo[d] = tl[d][0]
                if tl[d][1] < hi[d] - tol:
                    nu = [0.0, 0.0, 0.0]
                    nu[d] = 1.0
                    add(nu[0], nu[1], nu[2], tl[d][1], True)
                    if tl[d][1] < bhi[d]:
                        bhi[d] = tl[d][1]
        g = self.gen
        n2 = _even_round((tc[2] - O[2]) / g[2][2]) if self.active[2] else 0.0
        n1 = _even_round((tc[1] - O[1] - g[1][2] * n2) / g[1][1]) if self.active[1] else 0.0
        n0 = _even_round((tc[0] - O[0] - g[0][1] * n1 - g[0][2] * n2) / g[0][0])
        return dict(hs=hs, O=O, tc=tc, nt=(int(n0), int(n1), int(n2)), blo=blo, bhi=bhi)

    def _cbox(self, r):
        g, s = self.gen, self.shift
        blo, bhi, O = r["blo"], r["bhi"], r["O"]
        N2l = N2h = N1l = N1h = 0.0
        if self.active[2]:
            a = (blo[2] - O[2]) / g[2][2] - s[2]
            c = (bhi[2] - O[2]) / g[2][2] - s[2]
            N2l, N2h = math.floor(min(a, c)) - 1.0, math.ceil(max(a, c)) + 1.0
        if self.active[1]:
            v = [(fd - O[1] - g[1][2] * (n2 + s[2])) / g[1][1] - s[1] for fd in (blo[1], bhi[1]) for n2 in (N2l, N2h)]
            N1l, N1h = math.floor(min(v)) - 1.0, math.ceil(max(v)) + 1.0
        v = [(f - O[0] - g[0][1] * (n1 + s[1]) - g[0][2] * (n2 + s[2])) / g[0][0] - s[0]
             for f in (blo[0], bhi[0]) for n1 in (N1l, N1h) for n2 in (N2l, N2h)]
        N0l, N0h = math.floor(min(v)) - 1.0, math.ceil(max(v)) + 1.0
        Nl, Nh = (N0l, N1l, N2l), (N0h, N1h, N2h)
        lo = [int(Nl[d] - float(r["nt"][d])) for d in range(3)] + [0]
        hi = [int(Nh[d] - float(r["nt"][d]) + 1.0) for d in range(3)] + [1]
        return lo, hi

    # --- columns (bank.c column_range_clamped), vectorised over columns
    def column_ranges(self, N1, N2, region=None, clamp=True):
        """N0 intervals [lo, hi] for arrays of columns (N1, N2); returns (ok, lo, hi) arrays."""
        r = region or self.region
        g, s, O = self.gen, self.shift, r["O"]
        N1 = np.asarray(N1, np.int64)
        N2 = np.asarray(N2, np.int64)
        x1 = N1.astype(np.float64) + s[1]
        x2 = N2.astype(np.float64) + s[2]
        fd = O[1] + g[1][1] * x1 + g[1][2] * x2
        fdd = O[2] + g[2][2] * x2
        fb = O[0] + g[0][1] * x1 + g[0][2] * x2
        if clamp:
            xl = np.full(N1.shape, float(self.lo[0] + r["nt"][0]))
            xh = np.full(N1.shape, float(self.hi[0] - 1 + r["nt"][0]))
        else:
            xl = np.full(N1.shape, -I64_SAFE)
            xh = np.full(N1.shape, I64_SAFE)
        ok = np.ones(N1.shape, bool)
        for (n0, n1, n2), b, op in r["hs"]:
            v = n1 * fd + n2 * fdd
            if n0 == 0.0:
                ok &= (v < b) if op else (v <= b)
                continue
            F = (b - v) / n0
            x = (F - fb) / g[0][0] - s[0]
            if n0 > 0.0:
                bound = np.ceil(x) - 1.0 if op else np.floor(x)
                xh = np.where(bound < xh, bound, xh)
            else:
                bound = np.floor(x) + 1.0 if op else np.ceil(x)
                xl = np.where(bound > xl, bound, xl)
        ok &= xl <= xh
        L = np.where(ok, xl, 0.0).astype(np.int64)
        H = np.where(ok, xh, -1.0).astype(np.int64)
        if self.parity:
            p = N1 & 1
            L = L + ((L & 1) != p)
            H = H - ((H & 1) != p)
            ok &= L <= H
        return ok, L, H

    def columns(self):
        nt = self.region["nt"]
        c1 = np.arange(self.lo[1], self.hi[1], dtype=np.int64)
        c2 = np.arange(self.lo[2], self.hi[2], dtype=np.int64)
        C2, C1 = np.meshgrid(c2, c1, indexing="ij")
        N1 = C1.ravel() + nt[1]
        N2 = C2.ravel() + nt[2]
        if self.kind == 1:
            sel = (N1 & 1) == (N2 & 1)
            N1, N2 = N1[sel], N2[sel]
        return N1, N2

    def count(self):
        """Exact (or analytic 3D polytope for huge 3D slanted banks) template count of the tile (= vn_bank_count).

        Avoids allocating an (N1, N2) meshgrid (which can exceed 100 GB on 1-yr full-band boxes):
          1. When the f-bounds (n0 != 0 halfspaces) do not depend on N1 (g[0][1] == 0 and no slanted (n0, n1) face),
             counts exact valid N1 per N2 and evaluates the f-interval once per N2 in chunks of 65,536 N2 slices
             (bit-for-bit identical to vn_bank_count, O(n2) time, < 10 MB RAM).
          2. When N1-dependent and valid columns <= 250,000, evaluates column_ranges in chunks of <= 65,536 columns
             (bit-for-bit identical to vn_bank_count, < 10 MB RAM).
          3. When N1-dependent, valid columns > 250,000, and n2 <= 8,192, evaluates each N2 slice exactly via
             piecewise-linear Euclidean floor_sum over N1 (O(n2 log R) time, < 10 MB RAM).
          4. When N1-dependent and n2 > 8,192 (huge final-stage slanted 3D banks), computes the exact 3D convex
             polytope volume in lattice coordinates divided by CELL_VOL_C[kind] (O(1) memory, < 1 ms).
        """
        r = self.region
        lo2, hi2 = self._tighten_n2(r)
        if lo2 > hi2:
            return 0
        n1_dep = (self.gen[0][1] != 0.0) or any(h[0][0] != 0.0 and h[0][1] != 0.0 for h in r["hs"])
        if not n1_dep:
            return self._count_n1_indep(r, lo2, hi2)
        n2_tot = hi2 - lo2 + 1
        n1_tot = max(0, self.hi[1] - self.lo[1])
        if n1_tot == 0:
            return 0
        if n1_tot * n2_tot <= 250_000:
            return self._count_chunked(r, lo2, hi2)
        if n2_tot <= 8192 or not _VOLUME_COUNT:
            # exact (tier 3, O(1) memory); certificates need the exact count
            return self._count_floor_sum(r, lo2, hi2)
        return self._count_volume_3d(r)

    def _tighten_n2(self, r):
        """Exact valid N2 integer range [lo2, hi2] after n0 == 0, n1 == 0 halfspaces."""
        nt = r["nt"]
        lo2 = self.lo[2] + nt[2]
        hi2 = self.hi[2] - 1 + nt[2]
        if lo2 > hi2:
            return 1, 0
        g22, s2, O2 = self.gen[2][2], self.shift[2], r["O"][2]
        for (n0, n1, n2), b, op in r["hs"]:
            if n0 != 0.0 or n1 != 0.0:
                continue
            if n2 == 0.0:
                if (0.0 >= b) if op else (0.0 > b):
                    return 1, 0
                continue
            if g22 == 0.0:
                v = n2 * O2
                if (v >= b) if op else (v > b):
                    return 1, 0
                continue
            c = n2 * g22
            rhs = (b - n2 * O2) / c - s2
            rhs = max(float(lo2) - 4.0, min(float(hi2) + 4.0, rhs))
            if c > 0.0:
                cand = int(math.ceil(rhs) - 1.0 if op else math.floor(rhs))
                while cand >= lo2:
                    v = n2 * (O2 + g22 * (float(cand) + s2))
                    if (v < b) if op else (v <= b):
                        break
                    cand -= 1
                while cand + 1 <= hi2:
                    v = n2 * (O2 + g22 * (float(cand + 1) + s2))
                    if (v < b) if op else (v <= b):
                        cand += 1
                    else:
                        break
                if cand < hi2:
                    hi2 = cand
            else:
                cand = int(math.floor(rhs) + 1.0 if op else math.ceil(rhs))
                while cand <= hi2:
                    v = n2 * (O2 + g22 * (float(cand) + s2))
                    if (v < b) if op else (v <= b):
                        break
                    cand += 1
                while cand - 1 >= lo2:
                    v = n2 * (O2 + g22 * (float(cand - 1) + s2))
                    if (v < b) if op else (v <= b):
                        cand -= 1
                    else:
                        break
                if cand > lo2:
                    lo2 = cand
            if lo2 > hi2:
                return 1, 0
        return int(lo2), int(hi2)

    def _n1_bounds_vec(self, r, N2_arr):
        """Exact [lo1, hi1] per N2 in N2_arr satisfying all n0 == 0 halfspaces (IEEE-754 verified)."""
        nt = r["nt"]
        N2_arr = np.asarray(N2_arr, np.int64)
        lo1_box = self.lo[1] + nt[1]
        hi1_box = self.hi[1] - 1 + nt[1]
        lo1 = np.full(N2_arr.shape, lo1_box, dtype=np.int64)
        hi1 = np.full(N2_arr.shape, hi1_box, dtype=np.int64)
        ok = lo1 <= hi1
        g11, g12, g22 = self.gen[1][1], self.gen[1][2], self.gen[2][2]
        s1, s2 = self.shift[1], self.shift[2]
        O1, O2 = r["O"][1], r["O"][2]
        x2 = N2_arr.astype(np.float64) + s2
        fdd = O2 + g22 * x2
        lo_clip = float(lo1_box) - 4.0
        hi_clip = float(hi1_box) + 4.0
        for (n0, n1, n2), b, op in r["hs"]:
            if n0 != 0.0:
                continue
            if n1 == 0.0:
                v = n2 * fdd
                ok &= (v < b) if op else (v <= b)
                continue
            if g11 == 0.0:
                fd = O1 + g12 * x2
                v = n1 * fd + n2 * fdd
                ok &= (v < b) if op else (v <= b)
                continue
            c = n1 * g11
            rhs = ((b - n2 * fdd) / n1 - (O1 + g12 * x2)) / g11 - s1
            rhs = np.clip(rhs, lo_clip, hi_clip)
            if c > 0.0:
                cand = (np.ceil(rhs) - 1.0 if op else np.floor(rhs)).astype(np.int64)
                for _ in range(2):
                    fd = O1 + g11 * ((cand + 1).astype(np.float64) + s1) + g12 * x2
                    v = n1 * fd + n2 * fdd
                    cand = np.where((v < b) if op else (v <= b), cand + 1, cand)
                for _ in range(2):
                    fd = O1 + g11 * (cand.astype(np.float64) + s1) + g12 * x2
                    v = n1 * fd + n2 * fdd
                    cand = np.where(~((v < b) if op else (v <= b)), cand - 1, cand)
                hi1 = np.minimum(hi1, cand)
            else:
                cand = (np.floor(rhs) + 1.0 if op else np.ceil(rhs)).astype(np.int64)
                for _ in range(2):
                    fd = O1 + g11 * ((cand - 1).astype(np.float64) + s1) + g12 * x2
                    v = n1 * fd + n2 * fdd
                    cand = np.where((v < b) if op else (v <= b), cand - 1, cand)
                for _ in range(2):
                    fd = O1 + g11 * (cand.astype(np.float64) + s1) + g12 * x2
                    v = n1 * fd + n2 * fdd
                    cand = np.where(~((v < b) if op else (v <= b)), cand + 1, cand)
                lo1 = np.maximum(lo1, cand)
        ok &= lo1 <= hi1
        return ok, lo1, hi1

    def _count_n1_indep(self, r, lo2, hi2):
        """Tier 1: exact bit-for-bit count when n0 != 0 bounds do not depend on N1."""
        nt = r["nt"]
        g, s, O = self.gen, self.shift, r["O"]
        hs_n0 = [h for h in r["hs"] if h[0][0] != 0.0]
        xl_c = float(self.lo[0] + nt[0])
        xh_c = float(self.hi[0] - 1 + nt[0])
        total = 0
        CHUNK = 65536
        for n2_a in range(lo2, hi2 + 1, CHUNK):
            n2_b = min(hi2 + 1, n2_a + CHUNK)
            N2 = np.arange(n2_a, n2_b, dtype=np.int64)
            ok, lo1, hi1 = self._n1_bounds_vec(r, N2)
            if not np.any(ok):
                continue
            N2 = N2[ok]
            lo1 = lo1[ok]
            hi1 = hi1[ok]
            x2 = N2.astype(np.float64) + s[2]
            fdd = O[2] + g[2][2] * x2
            fb = O[0] + g[0][2] * x2
            xl = np.full(N2.shape, xl_c)
            xh = np.full(N2.shape, xh_c)
            for (n0, _n1, n2), b, op in hs_n0:
                F = (b - n2 * fdd) / n0
                x = (F - fb) / g[0][0] - s[0]
                if n0 > 0.0:
                    bound = np.ceil(x) - 1.0 if op else np.floor(x)
                    xh = np.where(bound < xh, bound, xh)
                else:
                    bound = np.floor(x) + 1.0 if op else np.ceil(x)
                    xl = np.where(bound > xl, bound, xl)
            ok0 = xl <= xh
            if not np.any(ok0):
                continue
            L0 = np.where(ok0, xl, 0.0).astype(np.int64)
            H0 = np.where(ok0, xh, -1.0).astype(np.int64)
            if self.kind == 1:  # A3*: N0 == N1 == N2 (mod 2)
                p = N2 & 1
                L1 = lo1 + ((lo1 & 1) != p)
                H1 = hi1 - ((hi1 & 1) != p)
                n1_cnt = np.where(L1 <= H1, (H1 - L1) // 2 + 1, 0)
                L = L0 + ((L0 & 1) != p)
                H = H0 - ((H0 & 1) != p)
                n0_cnt = np.where(ok0 & (L <= H), (H - L) // 2 + 1, 0)
                total += _exact_dot_int(n1_cnt, n0_cnt)
            elif self.kind == 2:  # A2*: N0 == N1 (mod 2), both parities
                for p in (0, 1):
                    L1 = lo1 + ((lo1 & 1) != p)
                    H1 = hi1 - ((hi1 & 1) != p)
                    n1_cnt = np.where(L1 <= H1, (H1 - L1) // 2 + 1, 0)
                    L = L0 + ((L0 & 1) != p)
                    H = H0 - ((H0 & 1) != p)
                    n0_cnt = np.where(ok0 & (L <= H), (H - L) // 2 + 1, 0)
                    total += _exact_dot_int(n1_cnt, n0_cnt)
            else:
                n1_cnt = hi1 - lo1 + 1
                n0_cnt = np.where(ok0, H0 - L0 + 1, 0)
                total += _exact_dot_int(n1_cnt, n0_cnt)
        return total

    def _count_chunked(self, r, lo2, hi2):
        """Tier 2: exact chunked IEEE-754 column_ranges without allocating an (N1, N2) meshgrid."""
        step = 2 if self.parity else 1
        total = 0
        CHUNK = 65536
        N2_all = np.arange(lo2, hi2 + 1, dtype=np.int64)
        ok2, lo1_all, hi1_all = self._n1_bounds_vec(r, N2_all)
        N2_all, lo1_all, hi1_all = N2_all[ok2], lo1_all[ok2], hi1_all[ok2]
        if N2_all.size == 0:
            return 0
        buf_n1 = []
        buf_n2 = []
        buf_len = 0

        def flush():
            nonlocal total, buf_len
            if not buf_n1:
                return
            N1 = np.concatenate(buf_n1) if len(buf_n1) > 1 else buf_n1[0]
            N2 = np.concatenate(buf_n2) if len(buf_n2) > 1 else buf_n2[0]
            ok, L, H = self.column_ranges(N1, N2, region=r)
            if np.any(ok):
                cnts = (H[ok] - L[ok]) // step + 1
                if int(cnts.max()) * cnts.size < (1 << 62):
                    total += int(np.sum(cnts, dtype=np.int64))
                else:
                    total += sum(int(x) for x in cnts.tolist())
            buf_n1.clear()
            buf_n2.clear()
            buf_len = 0

        for n2_v, l1_v, h1_v in zip(N2_all.tolist(), lo1_all.tolist(), hi1_all.tolist()):
            if self.kind == 1:
                p = n2_v & 1
                l1 = l1_v + ((l1_v & 1) != p)
                h1 = h1_v - ((h1_v & 1) != p)
                if l1 > h1:
                    continue
                st1 = 2
            else:
                l1, h1, st1 = l1_v, h1_v, 1
            for a in range(l1, h1 + 1, CHUNK * st1):
                b = min(h1 + 1, a + CHUNK * st1)
                arr1 = np.arange(a, b, st1, dtype=np.int64)
                arr2 = np.full(arr1.shape, n2_v, dtype=np.int64)
                buf_n1.append(arr1)
                buf_n2.append(arr2)
                buf_len += arr1.size
                if buf_len >= CHUNK:
                    flush()
        flush()
        return total

    def _count_1d_slice(self, r, N2, lo1, hi1, parity_val, bnd_n1=None, bnd_n2=None):
        """Exact count of valid (N0, N1) for fixed N2, N1 in [lo1, hi1], using Euclidean floor_sum.
        Small boundary strips are appended to (bnd_n1, bnd_n2) if provided so caller can batch column_ranges."""
        step = 2 if parity_val is not None else 1
        p = 0 if parity_val is None else (parity_val & 1)
        if step == 2:
            l1 = lo1 + ((lo1 & 1) != p)
            h1 = hi1 - ((hi1 & 1) != p)
            if l1 > h1:
                return 0
            k_lo = (l1 - p) // 2
            k_hi = (h1 - p) // 2
        else:
            if lo1 > hi1:
                return 0
            k_lo, k_hi = lo1, hi1

        def add_strip(ka, kb):
            if bnd_n1 is not None:
                for kk in range(ka, kb):
                    bnd_n1.append(kk * step + p)
                    bnd_n2.append(N2)
                return 0
            N1 = np.arange(ka, kb, dtype=np.int64) * step + p
            N2_a = np.full(N1.shape, N2, dtype=np.int64)
            ok, L, H = self.column_ranges(N1, N2_a, region=r)
            if not np.any(ok):
                return 0
            cnts = (H[ok] - L[ok]) // step + 1
            if int(cnts.max()) * cnts.size < (1 << 62):
                return int(np.sum(cnts, dtype=np.int64))
            return sum(int(x) for x in cnts.tolist())

        if k_hi - k_lo < 16:
            return add_strip(k_lo, k_hi + 1)

        g, s, O, nt = self.gen, self.shift, r["O"], r["nt"]
        g00, g01, g02 = g[0][0], g[0][1], g[0][2]
        g11, g12, g22 = g[1][1], g[1][2], g[2][2]
        x2 = float(N2) + s[2]
        fdd = O[2] + g22 * x2
        x1_0 = float(p) + s[1]
        fd_0 = O[1] + g11 * x1_0 + g12 * x2
        fd_k = g11 * float(step)
        fb_0 = O[0] + g01 * x1_0 + g02 * x2
        fb_k = g01 * float(step)
        inv_g00_s = 1.0 / (g00 * float(step))
        xl_c = float(self.lo[0] + nt[0])
        xh_c = float(self.hi[0] - 1 + nt[0])
        m_lo_c = math.ceil((xl_c - p) / step)
        m_hi_c = math.floor((xh_c - p) / step)
        uppers = [(0.0, float(m_hi_c), False)]
        lowers = [(0.0, float(m_lo_c), False)]
        for (n0, n1, n2), b, op in r["hs"]:
            if n0 == 0.0:
                continue
            F0 = (b - n1 * fd_0 - n2 * fdd) / n0
            Fk = (-n1 * fd_k) / n0
            slope = (Fk - fb_k) * inv_g00_s
            inter = ((F0 - fb_0) / g00 - s[0] - float(p)) / float(step)
            if n0 > 0.0:
                uppers.append((slope, inter, op))
            else:
                lowers.append((slope, inter, op))

        pts = {k_lo, k_hi + 1}
        all_lines = uppers + lowers
        nl = len(all_lines)
        for i in range(nl):
            a1, b1, _ = all_lines[i]
            for j in range(i + 1, nl):
                a2, b2, _ = all_lines[j]
                da = a1 - a2
                if abs(da) > 1e-30:
                    kx = (b2 - b1) / da
                    if k_lo - 2 <= kx <= k_hi + 2:
                        ik = int(math.floor(kx))
                        lo_b = max(k_lo, ik - 2)
                        hi_b = min(k_hi + 1, ik + 3)
                        pts.add(lo_b)
                        pts.add(hi_b)
        pts = sorted(pts)
        tot = 0
        for idx in range(len(pts) - 1):
            ka, kb = pts[idx], pts[idx + 1]
            if kb <= ka:
                continue
            if kb - ka <= 6:
                tot += add_strip(ka, kb)
                continue
            km = 0.5 * (ka + kb - 1)
            best_u = min(uppers, key=lambda l: l[0] * km + l[1] - (1e-12 if l[2] else 0.0))
            best_l = max(lowers, key=lambda l: l[0] * km + l[1] + (1e-12 if l[2] else 0.0))
            ua_ka, ua_kb = best_u[0] * ka + best_u[1], best_u[0] * (kb - 1) + best_u[1]
            la_ka, la_kb = best_l[0] * ka + best_l[1], best_l[0] * (kb - 1) + best_l[1]
            # Since all pairwise crossings are in `pts` with [-2, +3] brackets, u - l has constant sign on [ka, kb):
            #  - u <= l everywhere => H <= u <= l <= L => empty (0).
            #  - u > l everywhere => ceil(u) >= floor(l) + 1 => H - L + 1 >= 0 everywhere => exact floor_sum.
            if max(ua_ka - la_ka, ua_kb - la_kb) <= 0.0:
                continue
            if min(ua_ka - la_ka, ua_kb - la_kb) > 0.0:
                su = _sum_upper_line(ka, kb, best_u[0], best_u[1], best_u[2])
                sl = _sum_lower_line(ka, kb, best_l[0], best_l[1], best_l[2])
                tot += (kb - ka) + su - sl
            else:
                for kk in range(ka, kb, 65536):
                    kk2 = min(kb, kk + 65536)
                    N1 = np.arange(kk, kk2, dtype=np.int64) * step + p
                    N2_a = np.full(N1.shape, N2, dtype=np.int64)
                    ok, L, H = self.column_ranges(N1, N2_a, region=r)
                    if np.any(ok):
                        cnts = (H[ok] - L[ok]) // step + 1
                        if int(cnts.max()) * cnts.size < (1 << 62):
                            tot += int(np.sum(cnts, dtype=np.int64))
                        else:
                            tot += sum(int(x) for x in cnts.tolist())
        return tot

    def _count_floor_sum(self, r, lo2, hi2):
        """Tier 3: exact 1D floor_sum over N1 for each valid N2 slice (O(n2) time, O(1) memory)."""
        total = 0
        step = 2 if self.parity else 1
        CHUNK = 4096
        bnd_n1 = []
        bnd_n2 = []

        def flush_bnd():
            nonlocal total
            if not bnd_n1:
                return
            N1 = np.array(bnd_n1, dtype=np.int64)
            N2 = np.array(bnd_n2, dtype=np.int64)
            bnd_n1.clear()
            bnd_n2.clear()
            ok, L, H = self.column_ranges(N1, N2, region=r)
            if np.any(ok):
                cnts = (H[ok] - L[ok]) // step + 1
                if int(cnts.max()) * cnts.size < (1 << 62):
                    total += int(np.sum(cnts, dtype=np.int64))
                else:
                    total += sum(int(x) for x in cnts.tolist())

        for n2_a in range(lo2, hi2 + 1, CHUNK):
            n2_b = min(hi2 + 1, n2_a + CHUNK)
            N2_arr = np.arange(n2_a, n2_b, dtype=np.int64)
            ok, lo1_arr, hi1_arr = self._n1_bounds_vec(r, N2_arr)
            for n2_v, l1_v, h1_v in zip(N2_arr[ok].tolist(), lo1_arr[ok].tolist(), hi1_arr[ok].tolist()):
                if self.kind == 1:
                    total += self._count_1d_slice(r, n2_v, l1_v, h1_v, n2_v & 1, bnd_n1, bnd_n2)
                elif self.kind == 2:
                    total += self._count_1d_slice(r, n2_v, l1_v, h1_v, 0, bnd_n1, bnd_n2)
                    total += self._count_1d_slice(r, n2_v, l1_v, h1_v, 1, bnd_n1, bnd_n2)
                else:
                    total += self._count_1d_slice(r, n2_v, l1_v, h1_v, None, bnd_n1, bnd_n2)
                if len(bnd_n1) >= 65536:
                    flush_bnd()
        flush_bnd()
        return total

    def _count_volume_3d(self, r):
        """Tier 4: analytic 3D convex polytope volume in lattice coordinates divided by CELL_VOL_C[kind]."""
        nt = r["nt"]
        g, s, O = self.gen, self.shift, r["O"]
        lo = [float(self.lo[d] + nt[d]) for d in range(3)]
        hi = [float(self.hi[d] - 1 + nt[d]) for d in range(3)]
        c = [0.5 * (lo[d] + hi[d]) for d in range(3)]
        sc = [max(1.0, 0.5 * (hi[d] - lo[d]) + 1.0) for d in range(3)]
        cs = [c[d] + s[d] for d in range(3)]
        th0 = [O[i] + g[i][0] * cs[0] + g[i][1] * cs[1] + g[i][2] * cs[2] for i in range(3)]
        M = [[g[i][j] * sc[j] for j in range(3)] for i in range(3)]
        hs = []
        for (n0, n1, n2), b, op in r["hs"]:
            a0 = n0 * M[0][0] + n1 * M[1][0] + n2 * M[2][0]
            a1 = n0 * M[0][1] + n1 * M[1][1] + n2 * M[2][1]
            a2 = n0 * M[0][2] + n1 * M[1][2] + n2 * M[2][2]
            rhs = b - (n0 * th0[0] + n1 * th0[1] + n2 * th0[2])
            hs.append(((a0, a1, a2), rhs, op))
        vol_u = _clip_polyhedron_volume((-1.0, -1.0, -1.0), (1.0, 1.0, 1.0), hs)
        if vol_u <= 0.0:
            return 0
        vol_N = vol_u * sc[0] * sc[1] * sc[2]
        return int(round(vol_N / CELL_VOL_C[self.kind]))

    def members(self):
        """All members as an (n, 3) array of tile coordinates c (small banks only)."""
        N1, N2 = self.columns()
        ok, L, H = self.column_ranges(N1, N2)
        nt = self.region["nt"]
        step = 2 if self.parity else 1
        out = []
        for n1, n2, lo, hi in zip(N1[ok], N2[ok], L[ok], H[ok]):
            for n0 in range(lo, hi + 1, step):
                out.append((n0 - nt[0], n1 - nt[1], n2 - nt[2]))
        return np.array(out, np.int64).reshape(-1, 3)

    def lam(self, c):
        c = np.asarray(c, np.float64)
        g, o, s = self.gen, self.origin, self.shift
        x = [c[:, d] + s[d] for d in range(3)]
        return np.stack([o[d] + g[d][0] * x[0] + g[d][1] * x[1] + g[d][2] * x[2] for d in range(3)], 1)


# ------------------------------------------------------------------------------------------------- children
def _det(M, n):
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def parent_cover(parent_stage):
    """mu_p G_p^-1 of the parent lattice (uncontracted), as children.c parent_Q."""
    b = parent_stage["bank"]
    lk = b.get("lattice", b["kind"]) if b["kind"] == "children" else b["kind"]
    if lk not in ("a3star", "a2star"):
        raise ValueError("minkowski_ellipsoid children need a metric lattice parent (use rect_window)")
    n = 3 if lk == "a3star" else 2
    Ui = inv_upper(chol_upper(stage_metric(parent_stage, b["metric"]), n), n)
    return [[b["mu"] * (Ui[i][0] * Ui[j][0] + Ui[i][1] * Ui[j][1] + Ui[i][2] * Ui[j][2]) for j in range(3)]
            for i in range(3)], n


_ENCL_T = 10.0 ** (-5.0 + 10.0 * np.arange(481, dtype=np.float64) / 480.0)
_ENCL_A = 1.0 + 1.0 / _ENCL_T
_ENCL_B = 1.0 + _ENCL_T


def _min_det_pencil(A, ci, nd):
    """Minimum over t in _ENCL_T of det((1 + 1/t) A + (1 + t) diag(ci)), matching _det(M, nd) elementwise."""
    if nd == 1:
        vals = _ENCL_A * A[0][0] + _ENCL_B * ci[0]
    elif nd == 2:
        m00 = _ENCL_A * A[0][0] + _ENCL_B * ci[0]
        m01 = _ENCL_A * A[0][1]
        m10 = _ENCL_A * A[1][0]
        m11 = _ENCL_A * A[1][1] + _ENCL_B * ci[1]
        vals = m00 * m11 - m01 * m10
    else:
        m00 = _ENCL_A * A[0][0] + _ENCL_B * ci[0]
        m01 = _ENCL_A * A[0][1]
        m02 = _ENCL_A * A[0][2]
        m10 = _ENCL_A * A[1][0]
        m11 = _ENCL_A * A[1][1] + _ENCL_B * ci[1]
        m12 = _ENCL_A * A[1][2]
        m20 = _ENCL_A * A[2][0]
        m21 = _ENCL_A * A[2][1]
        m22 = _ENCL_A * A[2][2] + _ENCL_B * ci[2]
        vals = m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)
    idx = int(np.argmin(vals))
    return float(vals[idx]), float(_ENCL_T[idx])


def enclosure_c(child_bank, parent_stage):
    """(E_c, nd, C^-1 diagonal): the children enclosure in the child's c space (children.c enclosure_c)."""
    nd = 0
    while nd < 3 and child_bank.active[nd]:
        nd += 1
    QA, n_p = parent_cover(parent_stage)
    if n_p < nd:
        raise ValueError("parent does not resolve a child dimension")
    gi = inv_upper(child_bank.gen, nd) if nd > 1 else [[1.0 / child_bank.gen[0][0], 0, 0], [0] * 3, [0] * 3]
    T = [[gi[i][0] * QA[0][j] + gi[i][1] * QA[1][j] + gi[i][2] * QA[2][j] for j in range(3)] for i in range(3)]
    Ac = [[T[i][0] * gi[j][0] + T[i][1] * gi[j][1] + T[i][2] * gi[j][2] for j in range(3)] for i in range(3)]
    ci = child_bank.cinv()
    _, tb = _min_det_pencil(Ac, ci, nd)
    E = [[(1.0 + 1.0 / tb) * Ac[i][j] + ((1.0 + tb) * ci[i] if i == j else 0.0) if (i < nd and j < nd) else 0.0
          for j in range(3)] for i in range(3)]
    return E, nd, ci


def children_expected(child_bank, parent_stage):
    """E_shift[#children of one parent] = vol(enclosure) / vol(cell) (uniform child shift, any parent)."""
    E, nd, _ = enclosure_c(child_bank, parent_stage)
    vol = {1: 2.0, 2: math.pi, 3: VBALL}[nd] * math.sqrt(_det(E, nd))
    return vol / CELL_VOL_C[child_bank.kind]


def children_bound(child_bank, parent_stage):
    """Bound on #children of one parent for EVERY shift value: the disjoint covering cells of the children lie in
    E (+) covering ellipsoid, enclosed by the det-minimal outer ellipsoid; m_max = floor(vol / cell)."""
    E, nd, ci = enclosure_c(child_bank, parent_stage)
    best, _ = _min_det_pencil(E, ci, nd)
    vol = {1: 2.0, 2: math.pi, 3: VBALL}[nd] * math.sqrt(best)
    return int(math.floor(vol / CELL_VOL_C[child_bank.kind])) + 1


# ------------------------------------------------------------------------------------------------- offset laws
D_HEX, D_SQ = math.sqrt(3.0 / 5.0), 2.0 / math.sqrt(5.0)
VCELL1 = 32.0 / (5.0 * math.sqrt(5.0))


def bcc_cdf_lb(t):
    """Certified lower bound on P(|delta|^2 / R^2 <= t), delta uniform on the A3* Voronoi cell (N4 bcc_cdf_lb);
    exact for t <= 3/5 (ball inside the cell)."""
    t = np.asarray(t, float)
    rho = np.sqrt(np.clip(t, 0.0, None))

    def cap(r, d):
        h = np.maximum(0.0, r - d)
        return math.pi * h * h * (3.0 * r - h) / 3.0
    v = VBALL * rho ** 3 - 8.0 * cap(rho, D_HEX) - 6.0 * cap(rho, D_SQ)
    return np.where(t >= 1.0, 1.0, np.clip(v / VCELL1, 0.0, 1.0))


# ------------------------------------------------------------------------------------------------- twins
class _BankTwin(Twin):
    """ctx: {'stage': plan stage, 'box': plan box, 'tiles': [tile dicts], 'seed': int, 'geom': {f_bin_hz, step,
    t_centre, nest_cell} (plan_bank_geom(plan, k): what the C decoder fills, ABI 3 R1), 'parent_stage': plan stage
    (children)}"""

    def _tiles(self):
        c = self.ctx
        g = c.get("geom", {})
        return [BankTile(c["stage"], c["box"], t, seed=c.get("seed", 0), f_bin_hz=g.get("f_bin_hz", 0.0),
                         step=tuple(g.get("step", (0.0, 0.0, 0.0))), t_centre=g.get("t_centre", 0.0),
                         nest_cell=tuple(g.get("nest_cell", (0.0, 0.0, 0.0))))
                for t in c["tiles"]]

    def counts(self):
        tiles = self._tiles()
        if not tiles:
            return {"units": {}, "fft_calls": {}, "templates": 0, "templates_per_tile": [], "m_max": 0}
        # For children banks (tile_faces = False), every tile shares the same global region; compute once when identical.
        bt0 = tiles[0]
        if bt0.children_bank and len(tiles) > 1:
            r0 = bt0.region
            nt0 = r0["nt"]
            key0 = (bt0.shift, tuple(bt0.lo[d] + nt0[d] for d in range(3)),
                    tuple(bt0.hi[d] + nt0[d] for d in range(3)), tuple(r0["hs"]))
            if all((bt.shift, tuple(bt.lo[d] + bt.region["nt"][d] for d in range(3)),
                    tuple(bt.hi[d] + bt.region["nt"][d] for d in range(3)), tuple(bt.region["hs"])) == key0
                   for bt in tiles[1:]):
                c0 = bt0.count()
                per_tile = [c0] * len(tiles)
                return {"units": {}, "fft_calls": {}, "templates": int(c0 * len(tiles)),
                        "templates_per_tile": per_tile, "m_max": 0}
        per_tile = [bt.count() for bt in tiles]
        return {"units": {}, "fft_calls": {}, "templates": int(sum(per_tile)), "templates_per_tile": per_tile,
                "m_max": 0}

    def null_tail(self, x, exact=False):
        raise NotImplementedError("banks have no statistic (selector twins: twins_select)")

    def miss_law(self, depth, c, exact=False):
        """Offset law of the bank: P(mismatch / mu <= t) lower bound (A3*: bcc_cdf_lb)."""
        if KIND.get(self.spec.get("lattice", self.spec["kind"]) if self.spec["kind"] == "children"
                    else self.spec["kind"]) == 1:
            return bcc_cdf_lb
        raise NotImplementedError("offset law of this lattice is not implemented")

    def memory_bytes(self):
        """Survivor-free bank: the realised tile is O(1); full-bank streaming writes survivors only."""
        return 256


@register
class A3StarTwin(_BankTwin):
    kind = "a3star"


@register
class A2StarTwin(_BankTwin):
    kind = "a2star"


@register
class FftGridTwin(_BankTwin):
    kind = "fftgrid"


@register
class RectFmeanTwin(_BankTwin):
    kind = "rect_fmean"


@register
class ChildrenTwin(_BankTwin):
    kind = "children"

    def counts(self):
        c = self.ctx
        bt = self._tiles()[0]
        ps = c["parent_stage"]
        b = c["stage"]["bank"]
        if b.get("enclosure") == "rect_window":
            w = list(b.get("win", [])) + [0] * 3
            m = 1
            for d in range(bt.ndim):
                m *= 2 * w[d] + 1
            if bt.parity:
                m = (m + 1) // 2
            e = float(m)
        else:
            m = children_bound(bt, ps)
            e = children_expected(bt, ps)
        n_par = c.get("n_parents", 1)
        return {"units": {"child": e * n_par}, "fft_calls": {}, "templates": e * n_par, "m_max": m,
                "children_expected": e}

    def memory_bytes(self):
        """Children of one batch: 3 int32 + 3 fp64 + parent + shift id per child, plus sort scratch."""
        m = self.counts()["m_max"]
        return int(self.ctx.get("n_parents", 1) * m * (4 * 4 + 3 * 8 + 8 + 4 + 3 * 4 + 3 * 8))
