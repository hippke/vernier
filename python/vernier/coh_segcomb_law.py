# SPDX-License-Identifier: GPL-3.0-or-later
"""Retained-power law of an EXECUTED COH_SEGCOMB child stage on a rectangular (fftgrid) child lattice.

Executor (src/combine/coh_segcomb.c, every variant): a stage with N_k blocks of G consecutive fine segments combines the
segments of a block COHERENTLY (per-segment complex (Fa, Fb) read at the nearest fine bin of the template's track at the
segment midpoint, rotated by the template phase) and sums the blocks' 2F INCOHERENTLY (stat += 2F_block), dof 4 N_k.
For a source the noncentrality is therefore sum_b rho_b^2 (independent noise on disjoint data per block), and a lower
bound of each block's rho_b^2 / (lambda hb) bounds the stage: lambda T mean_b a2_b.

Per block the bound is the families' coherent-block Lemma C2 (R15 opt_r15_v3.coh_block_stage_orth, AUDIT_R9
aud_designs.coh_stage) with BLOCK-LOCAL offsets. A source with raw offsets (f, fd, fdd) from its child template at the
bank's reference time (|f| <= df_e, |fd| <= dfd_e, |fdd| <= dfdd_e: half the plan step, or half the box span for an
inactive child dimension, which sits at the box centre - children.c) has, in block b centred at t_b,
    delta_b = f + fd t_b + fdd t_b^2 / 2      (frequency offset at the block centre)
    fd_b    = fd + fdd t_b                     (local fd offset)
and the segment phase residual inside the block is 2 pi (delta_b tau + fd_b tau^2 / 2 + fdd tau^3 / 6) + const exactly
(cubic phase model). Lemma C2: block amplitude >= re_s - V / 2 - im_s sqrt(V) with
    x_s = 1/4 + (|delta_b| + |fd_b| hb / 2 + |fdd| hb^2 / 8) h   (largest segment-bin offset in the block: nearest fine
          P = 2 bin <= 1/4 bin, plus the instantaneous offset at the block edge),
    re_s / im_s = lower Re / upper |Im| of the segment amplitude over all offsets <= x_s (caller's tables),
    V = (sqrt v_f + sqrt v_fdd)^2 + v_fd,  v_f = (2 pi delta_b hb)^2 / 12,  v_fd = (pi fd_b hb^2)^2 / 180,
        v_fdd = (pi fdd hb^3 / 3)^2 / 448   (odd linear + cubic parts, even quadratic part, orthogonal).
The families use the stage-EDGE offset df_s >= |delta_b| in every block's v_f; the block-centre value is the quantity the
lemma needs (that substitution and the incoherent block sum are the only changes).

Rigour between grid points (interval arithmetic): the source box is cut into cells; delta_b and fd_b are AFFINE in the raw
offsets, so |delta_b|, |fd_b|, |fdd| are convex and their maxima over a cell are attained at its 8 corners. The bound is
nonincreasing in each of |delta_b|, |fd_b|, |fdd|: x_s, v_f, v_fd, v_fdd and hence V are nondecreasing in them, re_s(x)
is a running minimum (nonincreasing in x), im_s(x) a running maximum (nondecreasing), and re - V/2 - im sqrt(V) is
nonincreasing in V and in im. So a2_b evaluated at the corner maxima bounds a2_b of every source in the cell, and
a2_eff = min over cells of mean_b a2_b(cell) bounds the stage for every source in the box.
Not in Lean: Lemma C2 itself (family lemma, AUDIT_R9 / AUDIT_R15) and the per-block summation (noncentralities of
independent blocks add)."""
import math

import numpy as np


def child_half_offsets(step_f, step_fd, step_fdd, span_fd, span_fdd):
    """(df_e, dfd_e, dfdd_e): half the executed child step, or half the box span for an inactive (step 0) dimension."""
    return (0.5 * float(step_f), 0.5 * (float(step_fd) if step_fd > 0 else float(span_fd)),
            0.5 * (float(step_fdd) if step_fdd > 0 else float(span_fdd)))


def block_times(N, G, h, t_c=0.0):
    """block-centre times (relative to the bank reference time) of N blocks of G consecutive segments of length h,
    centred on the stage centre t_c."""
    return float(t_c) + (np.arange(int(N)) - 0.5 * (int(N) - 1)) * (int(G) * float(h))


def cell_corners(half, n, shift=None):
    """corners [n_cells, 8, 3] of the box prod_d [-half_d, half_d] cut into n_d cells per dimension (one cell for a
    zero half-width), translated by shift (3,) if given."""
    eds = [np.linspace(-hh, hh, nn + 1) if hh > 0 else np.zeros(2) for hh, nn in zip(half, n)]
    out = []
    for i in range(len(eds[0]) - 1):
        for j in range(len(eds[1]) - 1):
            for k in range(len(eds[2]) - 1):
                out.append([[eds[0][i + a], eds[1][j + b], eds[2][k + c]] for a in (0, 1) for b in (0, 1) for c in (0, 1)])
    out = np.array(out)
    if shift is not None:
        out = out + np.asarray(shift, dtype=float)[None, None, :]
    return out


def perblock_offsets(half, t_b, n_cells=(16, 16, 8), shift=None):
    """corner maxima per (cell, block) of |delta_b|, |fd_b|, |fdd| (see the module doc); cells translated by shift."""
    C = cell_corners(half, n_cells, shift)
    tb = np.asarray(t_b, dtype=float)[None, None, :]
    f, fd, fdd = C[:, :, 0:1], C[:, :, 1:2], C[:, :, 2:3]
    delta = np.abs(f + fd * tb + 0.5 * fdd * tb ** 2).max(axis=1)
    fdb = np.abs(fd + fdd * tb).max(axis=1)
    fddm = np.abs(C[:, :, 2]).max(axis=1)[:, None] * np.ones_like(delta)
    return delta, fdb, fddm


def a2_blocks(delta, fdb, fdd, hb, h, re_im):
    """Lemma C2 squared amplitude per block at block-local offsets (arrays broadcast); re_im(x) -> (re_s, im_s)."""
    df_s = delta + fdb * 0.5 * hb + fdd * hb * hb / 8.0
    xs = 0.25 + df_s * h
    re_s, im_s = re_im(xs)
    v_f = (2.0 * math.pi * delta * hb) ** 2 / 12.0
    v_fd = (math.pi * fdb * hb ** 2) ** 2 / 180.0
    v_fdd = (math.pi * fdd * hb ** 3 / 3.0) ** 2 / 448.0
    V = (np.sqrt(v_f) + np.sqrt(v_fdd)) ** 2 + v_fd
    amp = np.maximum(0.0, re_s - 0.5 * V - im_s * np.sqrt(V))
    return amp * amp


def executed_block_times(plan, k):
    """block-centre times (relative to the reference time, where the fftgrid child lattice's raw coordinates live) of
    stage k's executed blocks (gap_law.stage_segments: executor rule s_start = (n_seg - N G) // 2)."""
    from . import gap_law as _gl
    ref = float(plan["box"]["ref_time_gps"])
    return np.array([0.5 * (a + b) - ref for a, b, _ in _gl.stage_segments(plan, k)])


def stage_a2_eff(h, G, t_b, half, re_im, n_cells=(16, 16, 8), log=None):
    """a2_eff = min over source cells of mean_b a2_b over the blocks centred at t_b: the stage noncentrality is
    >= lambda (len(t_b) G h) a2_eff."""
    hb = int(G) * float(h)
    N = len(t_b)
    delta, fdb, fdd = perblock_offsets(half, t_b, n_cells)
    a2 = a2_blocks(delta, fdb, fdd, hb, float(h), re_im)
    m = a2.mean(axis=1)
    i = int(np.argmin(m))
    out = float(max(0.0, m[i] - 1e-12))
    if log is not None:
        log.update(a2_eff=out, a2_worst_block=float(a2[i].min()), a2_best_block=float(a2[i].max()),
                   n_cells=list(n_cells), B=int(N))
    return out


def stage_from_plan(plan, k):
    """executed geometry of COH_SEGCOMB child stage k on an fftgrid / rect child lattice: dict(h, G, N, t_c, half,
    T, x, dof, steps). Raises for anything else (other combiners, A3* banks, fine spectra with columns)."""
    from . import twins_bank as tb
    st = plan["stages"][k]
    c = st["combine"]
    if c["kind"] != "COH_SEGCOMB":
        raise ValueError(f"stage {k} is {c['kind']}")
    b = st["bank"]
    lk = b.get("lattice", b.get("kind"))
    if lk not in ("fftgrid", "rect") or b.get("enclosure", "rect_window") not in ("rect_window",):
        raise ValueError(f"stage {k}: child lattice {lk} / enclosure {b.get('enclosure')} not covered")
    sp = {x["id"]: x for x in plan["spectra"]}[st["spectra"]]
    if sp["kind"] != "fstat_seg" or int(sp.get("P", 2)) != 2 or sp.get("subbin_shift", "none") != "none":
        raise ValueError(f"stage {k}: fine spectrum must be fstat_seg P=2 without sub-bin shift")
    cols = sp.get("cols") or {}
    if int(cols.get("fd", 1) or 1) != 1 or int(cols.get("fdd", 1) or 1) != 1:
        raise ValueError(f"stage {k}: fine spectrum with columns not covered")
    g = tb.plan_bank_geom(plan, k)
    lo, hi = tb.box_bounds(plan["box"])
    stp = [float(x) for x in g["step"]]
    if not stp[0] > 0:
        raise ValueError(f"stage {k}: no f step")
    h = float(sp["T_seg"])
    G, N = int(c["G"]), int(st["N"])
    sel = st["select"]
    t_b = executed_block_times(plan, k)
    if len(t_b) != N:
        raise ValueError(f"stage {k}: {len(t_b)} executed blocks, plan N {N}")
    return dict(k=k, h=h, G=G, N=N, T=N * G * h, t_b=t_b, steps=stp,
                half=child_half_offsets(stp[0], stp[1], stp[2], hi[1] - lo[1], hi[2] - lo[2]),
                x=float(sel.get("x") or 0.0), dof=int(sel["dof"]))


# ---------------------------------------------------------------------------------------------------------------------
# Exact-phase block bound (tight for long / single coherent blocks, where Lemma C2's variance bound
# 1 - V/2 - im sqrt(V) is loose at V ~ 1). Same executor model (coh_segcomb.c, pinned to the C library by
# tests/unit/test_coh_segcomb_law.py): block statistic |sum_s z_s|^2 with z_s = mu(x_s, y) exp(i 2 pi (Phi_src - Phi_tmpl)(t_s)),
# mu the segment amplitude at bin offset x_s (|mu| <= 1, Re mu >= re_s(x), |Im mu| <= im_s(x) by the caller's tables).
# Per source cell (centre o_c, half-widths w) and block b (centre t_b), block-local offsets are affine in the raw offsets:
#   delta_b = f + fd t_b + fdd t_b^2 / 2,  fd_b = fd + fdd t_b,  fdd;
#   phase of segment s at tau_s (relative to t_b): Phi_s = 2 pi (delta_b tau_s + fd_b tau_s^2 / 2 + fdd tau_s^3 / 6);
#   instantaneous offset nu_s = delta_b + fd_b tau_s + fdd tau_s^2 / 2, bin offset |x_s| <= 1/4 + |nu_s| h.
# For any theta:  |sum z_s| / G >= (1/G) sum_s [c_s cos(Phi_s - theta) - im_s |sin(Phi_s - theta)|],
#   c_s = re_s if cos(Phi_s - theta) >= 0 else 1   (Re(mu e^{i psi}) = Re mu cos psi - Im mu sin psi).
# Over the cell: re_s / im_s at the corner maximum of |nu_s| (bounds for every source in the cell); the bracket is
# Lipschitz in Phi_s with constant <= 1 + im_s, and |Phi_s(o) - Phi_s(o_c)| <= DPhi_s = 2 pi (Ddelta_b |tau_s| +
# Dfd_b tau_s^2 / 2 + w_fdd |tau_s|^3 / 6) with Ddelta_b = w_f + w_fd |t_b| + w_fdd t_b^2 / 2, Dfd_b = w_fd + w_fdd |t_b|.
# So A_b(o) >= L_b(o_c) - (1/G) sum_s (1 + im_s) DPhi_s for every o in the cell (theta fixed per cell, block).

def cell_centres(half, n, shift=None):
    """centres [n_cells, 3] and half-widths (3,) of the box prod_d [-half_d, half_d] cut into n_d cells per dimension,
    centres translated by shift (3,) if given."""
    w = np.array([hh / nn if hh > 0 else 0.0 for hh, nn in zip(half, n)])
    axes = [(-hh + (2 * np.arange(nn) + 1) * (hh / nn)) if hh > 0 else np.zeros(1) for hh, nn in zip(half, n)]
    F, FD, FDD = np.meshgrid(*axes, indexing="ij")
    c = np.stack([F.ravel(), FD.ravel(), FDD.ravel()], axis=1)
    if shift is not None:
        c = c + np.asarray(shift, dtype=float)[None, :]
    return c, w


def a2_blocks_phase(t_b, G, h, half, re_im, n_cells=(16, 16, 8), shift=None):
    """exact-phase lower bound of a2 per (cell, block): array [n_cells, N] (cells translated by shift)."""
    c, w = cell_centres(half, n_cells, shift)
    tau = (np.arange(int(G)) - 0.5 * (int(G) - 1)) * float(h)               # [G]
    at = np.abs(tau)
    out = np.empty((c.shape[0], len(t_b)))
    for ib, tb in enumerate(np.asarray(t_b, dtype=float)):
        d = c[:, 0] + c[:, 1] * tb + 0.5 * c[:, 2] * tb * tb                  # [n_c]
        fdb = c[:, 1] + c[:, 2] * tb
        fdd = c[:, 2]
        Dd = w[0] + w[1] * abs(tb) + 0.5 * w[2] * tb * tb
        Dfdb = w[1] + w[2] * abs(tb)
        nu = d[:, None] + fdb[:, None] * tau[None, :] + 0.5 * fdd[:, None] * tau[None, :] ** 2
        Dnu = Dd + Dfdb * at + 0.5 * w[2] * tau ** 2                         # [G]
        xs = 0.25 + (np.abs(nu) + Dnu[None, :]) * float(h)
        re_s, im_s = re_im(xs)
        re_s = np.asarray(re_s, dtype=float); im_s = np.asarray(im_s, dtype=float)
        ph = 2.0 * math.pi * (d[:, None] * tau[None, :] + 0.5 * fdb[:, None] * tau[None, :] ** 2
                              + fdd[:, None] * tau[None, :] ** 3 / 6.0)
        theta = np.angle((np.maximum(re_s, 0.0) * np.exp(1j * ph)).sum(axis=1))
        psi = ph - theta[:, None]
        cs = np.cos(psi)
        L = (np.where(cs >= 0.0, re_s, 1.0) * cs - im_s * np.abs(np.sin(psi))).mean(axis=1)
        DPhi = 2.0 * math.pi * (Dd * at + 0.5 * Dfdb * tau ** 2 + w[2] * at ** 3 / 6.0)   # [G]
        margin = ((1.0 + im_s) * DPhi[None, :]).mean(axis=1)
        A = np.maximum(0.0, L - margin - 1e-12)
        out[:, ib] = A * A
    return out


def stage_a2_eff_best(h, G, t_b, half, re_im, n_cells=(16, 16, 8), log=None):
    """a2_eff with, per (cell, block), the larger of the two valid lower bounds: Lemma C2 at the cell's corner maxima
    (stage_a2_eff's) and the exact-phase bound (a2_blocks_phase); min over cells of the block mean."""
    hb = int(G) * float(h)
    delta, fdb, fdd = perblock_offsets(half, t_b, n_cells)
    a2c = a2_blocks(delta, fdb, fdd, hb, float(h), re_im)                     # same cell order (i, j, k)
    a2p = a2_blocks_phase(t_b, G, h, half, re_im, n_cells)
    a2 = np.maximum(a2c, a2p)
    m = a2.mean(axis=1)
    i = int(np.argmin(m))
    out = float(max(0.0, m[i] - 1e-12))
    if log is not None:
        log.update(a2_eff=out, a2_eff_c2=float(max(0.0, a2c.mean(axis=1).min())),
                   a2_eff_phase=float(max(0.0, a2p.mean(axis=1).min())),
                   a2_worst_block=float(a2[i].min()), a2_best_block=float(a2[i].max()), n_cells=list(n_cells),
                   B=int(len(t_b)))
    return out


# ------------------------------------------------------------------------------------------------ neighbour children
# A child stage keeps EVERY child above its threshold (chi2_tail / union_final), so a source is found if ANY child in the
# executed window clears it, not only the nearest one. Executor window rule (children.c rect_window): children c with
# c_d - round(y_par,d) in [-win_d, win_d]. With |source - parent|_d <= par_d the nearest child c* has
# |c*_d - round(y_par,d)| <= floor(par_d / step_d + 1), so
#   par_d < (win_d - 1) step_d  ->  c*_d - 1 and c*_d + 1 are both in the window;
#   par_d <  win_d step_d, win_d >= 1  ->  at least one of them is (c*_d + 1 missing => c*_d = round(y_par,d) + win_d
#   => c*_d - 1 in the window; and vice versa);
#   otherwise (or step_d = 0: the child IS the parent's coordinate) only c*_d is guaranteed.
# The window is a product of per-dimension ranges, so the guaranteed set is prod_d S_d with S_d one of {-1,0,1},
# {-1,0} or {0,1} (unknown which: take the worse), {0}. For a source at offset o from c*, child c* + s sits at offset
# o + s * step from the source. Bound: min over the unknown choices of max over guaranteed s of a valid lower bound at
# o + s step. Valid only for the FINAL stage: a surviving neighbour sits up to 1.5 steps from the source, which an
# intermediate stage would have to pass to the next stage's parent box.

def neighbour_options(step, par, win):
    """per-dimension lists of candidate shift sets (see above)."""
    out = []
    for s_, p_, w_ in zip(step, par, win):
        s_, p_, w_ = float(s_), float(p_), int(w_)
        if not s_ > 0 or w_ < 1:
            out.append([(0,)])
        elif p_ < (w_ - 1) * s_ * (1.0 - 1e-12):
            out.append([(-1, 0, 1)])
        elif p_ < w_ * s_ * (1.0 - 1e-12):
            out.append([(-1, 0), (0, 1)])
        else:
            out.append([(0,)])
    return out


def _worst_best(vals, options):
    """vals: dict shift(3-tuple) -> array over cells; min over option choices of max over the guaranteed shifts."""
    import itertools
    worst = None
    for choice in itertools.product(*options):
        best = None
        for s in itertools.product(*choice):
            v = vals[s]
            best = v if best is None else np.maximum(best, v)
        worst = best if worst is None else np.minimum(worst, best)
    return worst


def stage_a2_eff_nb(h, G, t_b, half, step, options, re_im_of, n_cells=(16, 16, 8), log=None):
    """final-stage a2_eff with neighbour children: per source cell, per shift s the block mean of max(C2, phase bound)
    at the cell shifted by s * step (re_im_of(s) -> the segment bounds valid for that template offset), then
    _worst_best over the guaranteed shift sets, min over cells."""
    import itertools
    hb = int(G) * float(h)
    shifts = set()
    for choice in itertools.product(*options):
        for s in itertools.product(*choice):
            shifts.add(tuple(int(x) for x in s))
    vals = {}
    for s in sorted(shifts):
        sh = np.array([s[d] * float(step[d]) for d in range(3)])
        delta, fdb, fdd = perblock_offsets(half, t_b, n_cells, shift=sh)
        ri = re_im_of(s)
        a2c = a2_blocks(delta, fdb, fdd, hb, float(h), ri)
        a2p = a2_blocks_phase(t_b, G, h, half, ri, n_cells, shift=sh)
        vals[s] = np.maximum(a2c, a2p).mean(axis=1)
    m = _worst_best(vals, options)
    out = float(max(0.0, m.min() - 1e-12))
    if log is not None:
        log.update(a2_eff_nb=out, a2_eff_nearest=float(max(0.0, vals[(0, 0, 0)].min() - 1e-12)),
                   nb_options=[[list(o) for o in od] for od in options], n_shifts=len(shifts))
    return out
