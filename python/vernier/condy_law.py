# SPDX-License-Identifier: GPL-3.0-or-later
"""condY/1: conditional union bound of the stage misses on the common signal-direction noise (opt-in).

Model (the closed-form stage law's own assumptions: Gaussian white noise after whitening with known floors, exact
timing): every stage statistic is a projection T_k = ||P_k y||^2 of the SAME whitened data y = s + n, n ~ N(0, I),
P_k an orthogonal projector of rank d_k (the stage dof). Let Lam = ||s||^2 (signal energy in the data read by the
plan: snr_rate g(c) L_max / D^2, L_max the largest stage span) and u = s / ||s||, Y = <u, n> ~ N(0, 1). Then
n = Y u + n' with n' independent of Y, and with v_k = P_k u, r_k = ||v_k||^2 = lambda_k / Lam in [0, 1]:

    T_k | Y  =d  (sqrt(r_k) (sqrt(Lam) + Y) + sqrt(1 - r_k) G)^2 + chi2_{d_k - 1},   G ~ N(0, 1) independent  (exact)

so P(stage k misses | Y) = p(b; r_k, d_k, x_k) with b = sqrt(Lam) + Y. The template offsets are independent of the
noise (random shifts), hence P(miss_k | Y) = E_offsets p(b; r_k(t)) and, since P(U A_k | Y) <= min(1, sum_k P(A_k | Y)),

    P(miss | c)  <=  E_Y min(1, sum_k pbar_k(sqrt(Lam) + Y))                    (Lean: GwReach.CondUnion.cond_union)

No correlation inequality is used. r_k is known only from below (retained-power law, offset law, sub-bin mixture):
pbar_k uses sup over r in [r_lo, 1]. Each stage's bound is the pointwise min over its valid atom sets (C-4 mixture v1,
cross-term law v2 without its inner min, both upper bounds). Per class c the certificate takes min(union miss, condY
miss) (both are upper bounds of the same probability).

Numerics (float, conservative, the same standard as plan_law's certification mode):
  p(b; r) for r in a cell [r1, r2] of a fixed r grid <= min of two upper Riemann sums: over equal-mass N(0,1) cells
  of G, each bounded by the exact chi2_{d-1} CDF at x - min W^2 over the box (cell_bounds_w), and over chi2_{d-1}
  cells with the Anderson bound of the Gaussian part (cell_bounds_chi);
  S(b, r_lo) = max over cells at or above the cell of r_lo (suffix max); atoms are binned to the cell's lower edge;
  pbar is nonincreasing in b (Anderson), tabulated at grid points and read at the grid point below b;
  Y: cells of width DY on [Y_LO, Y_HI], each bounded at its left edge, tails bounded by 1 (below) / the edge value.
Not used with a gap layout (gap_law changes dof and L per detector; the union law stays) and lmax2 stages (not a
projection) enter by their marginal miss outside the min.
"""
import math
import os

import numpy as np
from scipy import special

LAW = "condy/1"
NR = int(os.environ.get("VERNIER_CONDY_NR", "400"))          # r cells on [0, 1]
DB = float(os.environ.get("VERNIER_CONDY_DB", "0.02"))       # b grid step
DY = float(os.environ.get("VERNIER_CONDY_DY", "0.01"))       # Y cell width
Y_LO, Y_HI = -10.0, 9.0
SLACK = 1e-12


def enabled():
    return os.environ.get("VERNIER_JOINT_LAW", "union") == LAW


def _phi(z):
    return special.ndtr(z)


NG = int(os.environ.get("VERNIER_CONDY_NG", "160"))         # equal-mass N(0,1) cells on [-G_MAX, G_MAX]
G_MAX = 8.0


def cell_bounds_w(dof, x, bgrid, j0r=0):
    """(B, NR - j0r) upper bounds of p(b; r) = P(W^2 + C < x), W = sqrt(r) b + sqrt(1 - r) G, C ~ chi2_{dof-1}, for r in
    cell j = [j/NR, (j+1)/NR]: upper Riemann sum over equal-mass G cells, each bounded by the exact chi2 CDF at
    x - min W^2 over the (r cell) x (G cell) box (min at a corner, or 0 if the corner signs differ: W is increasing in G
    and, with r = cos^2 th, W = b cos th + G sin th is a sinusoid in th, so no interior zero without a sign change on
    the corners); the two tails |G| > G_MAX count as misses."""
    q = np.linspace(_phi(-G_MAX), _phi(G_MAX), NG + 1)
    ge = special.ndtri(q)
    mass = np.diff(q) * (1.0 + 1e-9)
    tail = 2.0 * float(_phi(-G_MAX)) * (1.0 + 1e-9) + 1e-300
    r1 = np.arange(j0r, NR) / NR
    r2 = (np.arange(j0r, NR) + 1) / NR
    sr = np.stack([np.sqrt(r1), np.sqrt(r2)])                        # (2, R)
    cr = np.sqrt(np.maximum(1.0 - np.stack([r1, r2]), 0.0))          # (2, R)
    g_lo, g_hi = ge[:-1], ge[1:]
    d1 = dof - 1
    out = np.empty((bgrid.size, NR - j0r))
    for j0 in range(0, bgrid.size, 32):
        b = bgrid[j0:j0 + 32]
        # corners: (2 r) x (2 g) -> W (B, R, G)
        Ws = [sr[i][None, :, None] * b[:, None, None] + cr[i][None, :, None] * gg[None, None, :]
              for i in (0, 1) for gg in (g_lo, g_hi)]
        Wmin = np.minimum.reduce(Ws)
        Wmax = np.maximum.reduce(Ws)
        m2 = np.where((Wmin <= 0.0) & (Wmax >= 0.0), 0.0, np.minimum(Wmin * Wmin, Wmax * Wmax))
        arg = np.maximum(x - m2, 0.0)
        F = special.chdtr(d1, arg) if d1 > 0 else (arg > 0).astype(float)
        out[j0:j0 + 32] = F @ mass + tail
    return np.clip(out * (1.0 + SLACK), 0.0, 1.0)


NCHI = int(os.environ.get("VERNIER_CONDY_NCHI", "128"))


def _chi_cells(dof1, x):
    """Left edges and masses of equal-mass cells of chi2_{dof1} on [0, x] (more cells for wide laws); the mass above x
    is a pass (p = 0)."""
    Fx = float(special.chdtr(dof1, x))
    K = int(min(8 * NCHI, max(NCHI, NCHI * math.sqrt(dof1) / 8.0)))
    q = np.linspace(0.0, Fx, K + 1)
    edges = special.chdtri(dof1, 1.0 - np.clip(q, 0.0, 1.0))
    edges[0] = 0.0
    edges[-1] = x
    edges = np.maximum.accumulate(np.clip(edges, 0.0, x))
    mass = np.clip(np.diff(special.chdtr(dof1, edges)), 0.0, None) * (1.0 + 1e-9) + 1e-300
    return edges[:-1], mass


def cell_bounds_chi(dof, x, bgrid, j0r=0):
    """(B, NR - j0r) upper bounds of p(b; r) for r cells: upper Riemann sum over chi2_{dof-1} cells (the miss is
    nondecreasing in a = sqrt(x - C): cell left edges), and per r cell [r1, r2]: P(|N(m, s^2)| < a) <=
    Phi((a - m1)/s_a) - Phi((-a - m1)/s2), m >= m1 = sqrt(r1) b (Anderson), s in [s2, s1], s_a = s2 if a >= m1 else s1."""
    lo_edges, mass = _chi_cells(dof - 1, x)
    a = np.sqrt(np.maximum(x - lo_edges, 0.0))
    r1 = np.arange(j0r, NR) / NR
    r2 = (np.arange(j0r, NR) + 1) / NR
    s1 = np.sqrt(np.maximum(1.0 - r1, 0.0))
    s2 = np.sqrt(np.maximum(1.0 - r2, 0.0))
    out = np.empty((bgrid.size, NR - j0r))
    for j0 in range(0, bgrid.size, 32):
        b = bgrid[j0:j0 + 32]
        M = (np.sqrt(r1)[None, :] * b[:, None])[:, :, None]
        A = a[None, None, :]
        sa = np.where(A >= M, s2[None, :, None], s1[None, :, None])
        s2b = s2[None, :, None]
        with np.errstate(divide="ignore", invalid="ignore"):
            t1 = np.where(sa > 0, _phi((A - M) / np.where(sa > 0, sa, 1.0)), (A >= M).astype(float))
            t2 = np.where(s2b > 0, _phi((-A - M) / np.where(s2b > 0, s2b, 1.0)), (-A > M).astype(float))
        out[j0:j0 + 32] = np.clip(t1 - t2, 0.0, 1.0) @ mass
    return np.clip(out * (1.0 + SLACK), 0.0, 1.0)


def cell_bounds(dof, x, bgrid, j0r=0):
    """Pointwise min of the two valid upper bounds (chi2-cell sum: tight for small dof; G-cell sum: tight for large)."""
    return np.minimum(cell_bounds_chi(dof, x, bgrid, j0r), cell_bounds_w(dof, x, bgrid, j0r))


def stage_table(st, A_max, bgrid, atom_sets):
    """pbar_k(b) upper bounds on bgrid: min over atom sets of sum_cells W_j suffixmax_j(b) + rem."""
    A_k = float(st["A"])
    cells = []
    for r, w in atom_sets:
        rr = np.clip(A_k * np.asarray(r, float) / A_max, 0.0, 1.0)
        j = np.clip(np.floor(rr * NR * (1.0 - 1e-12)).astype(int), 0, NR - 1)
        cells.append((j, np.asarray(w, float)))
    j0r = int(min(int(j[np.asarray(w) > 0].min()) if np.any(np.asarray(w) > 0) else NR - 1 for j, w in cells))
    cb = cell_bounds(int(st["dof"]), float(st["x"]), bgrid, j0r)         # only the cells the atoms can reach
    suf = np.maximum.accumulate(cb[:, ::-1], axis=1)[:, ::-1]          # S(b, edge_j) = max_{j' >= j}
    best = None
    for j, w in cells:
        keep = w > 0
        W = np.bincount(j[keep] - j0r, weights=w[keep], minlength=NR - j0r)
        rem = max(0.0, 1.0 - float(np.sum(w)))
        tab = suf @ W + rem
        best = tab if best is None else np.minimum(best, tab)
    return np.clip(best, 0.0, 1.0)


def atom_sets(st, nq=400):
    """Atom sets (r_lo, w) of a plan_law stage row, as plan_law.ladder_pdet uses them (v1 mixture; v2 items)."""
    from . import plan_law as _pl
    from . import retained as _rt
    from . import subbin_law as _sbl
    if st.get("cross") is not None:                      # cross_ant/1 atoms (cross_law.py)
        return [(np.asarray(st["cross"][0], float), np.asarray(st["cross"][1], float))]
    # A pattern stage (bank enclosure 'pattern', pattern_law) carries its own certified offset atoms (plan_law.ladder_miss uses
    # them); the default A3* lattice law would be optimistic there (pattern t reaches t_max > 1). The pattern law's
    # missing mass 1 - sum(w) is a miss: stage_table adds rem = 1 - sum(w) per atom set.
    mt, mw = st["law"] if st.get("law") is not None else _pl._law(nq)
    mt, mw = np.asarray(mt, float), np.asarray(mw, float)
    amp = float(st.get("amp", 1.0))
    mix = st.get("sigma_mix") or [(st["sigma"], 1.0)]
    sets = [(np.concatenate([_rt.retained(st["mu"], mt, s, amp=amp) for s, _ in mix]),
             np.concatenate([pj * mw for _, pj in mix]))]
    if st.get("shift_geo") is not None and amp == 1.0:
        for items in _sbl.shift_item_sets(st["shift_geo"], st["mu"], mt):
            sets.append((np.concatenate([_rt.retained(st["mu"], te, sg, amp=amp) for te, sg, _ in items]),
                         np.concatenate([mw * pw for _, _, pw in items])))
    return sets


class CondY:
    """condY tables of a plan_law ladder (stages with keys dof, x, L, mu, sigma[, sigma_mix, shift_geo, amp] plus
    L_raw (stage span before window factors) and nonquad)."""

    def __init__(self, stages, D_lo, snr_rate=0.24, nq=400, g_max=None):
        self.stages = stages
        self.snr = float(snr_rate)
        # Lam = signal energy of ALL data read: union of the stage spans when known, else the largest span
        self.A_max = self.snr * max(max(float(s.get("L_raw", s["L"])), float(s.get("L_union", 0.0))) for s in stages)
        from .plan_law import c_grid_lo
        gmax = float(np.max(c_grid_lo(400))) if g_max is None else float(g_max)
        bmax = math.sqrt(self.A_max * gmax) / D_lo + Y_HI + 1.0
        self.bgrid = np.arange(0.0, bmax + DB, DB)
        self.tabs = []
        for s in stages:
            if s.get("nonquad"):
                self.tabs.append(None)
                continue
            row = dict(s, A=self.snr * float(s["L"]))
            self.tabs.append(stage_table(row, self.A_max, self.bgrid, atom_sets(s, nq)))
        ye = np.arange(Y_LO, Y_HI + 1e-9, DY)
        self.y_left = ye[:-1]
        self.y_mass = np.diff(_phi(ye)) * (1.0 + 1e-9)
        self.p_lo_tail = float(_phi(Y_LO)) * (1.0 + 1e-9) + 1e-300
        self.p_hi_tail = float(1.0 - _phi(Y_HI)) * (1.0 + 1e-9) + 1e-300

    def miss(self, D, g, marg_nonquad=None):
        """(nc,) upper bounds of P(miss | c) at depth D for SNR factors g (left-endpoint c grid)."""
        Lam = self.A_max * np.asarray(g, float) / (D * D)
        out = np.empty(Lam.size)
        sq = np.sqrt(Lam)
        for i, sl in enumerate(sq):
            bl = np.maximum(sl + self.y_left, 0.0)                     # smallest b in each Y cell (b >= 0 side)
            straddle = (sl + self.y_left < 0.0)
            idx = np.clip(np.floor(bl / DB + 1e-12).astype(int), 0, self.bgrid.size - 1)
            tot = np.zeros(bl.size)
            for t in self.tabs:
                if t is not None:
                    tot += t[idx]
            tot = np.where(straddle, 1.0, np.minimum(1.0, tot))
            top = min(1.0, sum(float(t[min(int(math.floor(max(sl + Y_HI, 0.0) / DB)), self.bgrid.size - 1)])
                               for t in self.tabs if t is not None))
            out[i] = float(tot @ self.y_mass) + self.p_lo_tail + top * self.p_hi_tail
        if marg_nonquad is not None:
            out = out + marg_nonquad
        return np.clip(out * (1.0 + SLACK), 0.0, 1.0)
