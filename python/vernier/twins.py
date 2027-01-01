# SPDX-License-Identifier: GPL-3.0-or-later
"""Model twins: the Python model of every C primitive (twin rule, docs/SPEC.md section 3), and their composition into
the generic ladder evaluator `ladder_model(plan)`.

Planner and certifier use only twins. Each primitive twin has the same parameters as its kernel (the decoded plan
entries) and answers four questions (counts, null tail, miss law, memory). CI checks twin = kernel. Primitive twins:
spectra, combiners, banks, and selectors. This module holds the registry, the stage laws and the
composition: a plan becomes a `LadderModel` (stage k: bank bound K_k, children per parent m_k, statistic law
chi2_dof / ncx2_dof, threshold x_k, retained-power law of the signal, units per evaluated template and per survivor).
The certifier (`vernier.cert`) evaluates a LadderModel rigorously (arb); the planner uses float search mode.

Signal model (paper convention, R2/R8/N1-N4): at depth D = sqrt(S)/h0 and population node c = cos(iota) the
non-centrality of stage k's statistic is

    lambda_k(D, c, offset) = snr_rate * L_k * g(c) * r_k(offset) / D^2,   g(c) = ((1 + c^2)^2 / 4 + c^2) / 0.8,

with snr_rate = 0.24 per second (two detectors, duty 0.75; R_of_D = 0.24 T / D^2) and r_k the retained power
fraction, a random variable through the uniform offset law of the random shifts (Q14 3a-3e). The stage miss is
beta_k(D, c) = E_offset[ P(ncx2_dof(lambda_k) < x_k) ]; the power bound is mean_c max(0, 1 - sum_k beta_k(D, c))
over left endpoints c_j = j/n (power is nondecreasing in c: a lower bound), Q14 `design_guarantee`.

Where primitive twins are not registered for a stage, the plan's `model` block (part of the plan hash)
supplies what the twins would compute (`MODEL_KEYS`): bank bounds, child bounds, retained-power laws and unit
counts. Adapters of the rounds' evaluators (N1-N4, R2, R13) write this block; it is the migration path named in
adapter convention. A certificate records which source each stage law came from (`miss[k].capture_lemma`).
"""
import math
import os
from dataclasses import dataclass, field

import numpy as np
from scipy import special, stats

from . import retained as _retained

FTAB_RATIO = 1.0005       # float search tables: geometric lambda grid
SNR_RATE = 0.24          # per second; lambda = SNR_RATE * L * g(c) / D^2 (2 detectors, duty 0.75)
THRESH_GUARD = 1.0e-6    # prec.h VN_THRESH_GUARD: the kernel passes stat >= x (1 - guard)
FP16_U = 2.0 ** -11      # IEEE 754 binary16 unit roundoff (prec.h R4/R5 centred fp16 storage)
FP16_CENTRE = 4.0        # VN_GPU_FP16_CENTRE: stores (val - 4.0) in __half
FP16_CLAMP_MAX = 65504.0


def stage_fp16_rel_err(plan, stage_idx):
    """Deterministic worst-case relative quantization error eps_k for APPROXIMATE centred fp16 storage
    (|stat_fp16 - stat_fp32| <= eps_k * (stat_fp32 + dof), for segment powers <= FP16_CLAMP_MAX + 4).
    Returns 0.0 when stage `stage_idx` uses exact fp32 storage/combiner."""
    st = plan["stages"][stage_idx]
    specs = {s["id"]: s for s in plan.get("spectra", [])}
    sp = specs.get(st.get("spectra"), {})
    if sp.get("emit", "power") != "power":
        return 0.0
    sp_impl = str(sp.get("impl", "") or "")
    cb = st.get("combine", {})
    cb_impl = str(cb.get("impl", "") or "")
    uses_fp16 = (sp.get("storage") == "f16c") or sp_impl.endswith("_fp16") or cb_impl.endswith("_fp16")
    if not uses_fp16:
        return 0.0
    if cb.get("kind") == "INCOH_TREE":
        tree = cb.get("tree", {}) if isinstance(cb.get("tree"), dict) else {}
        L = int(tree.get("L", 0) or cb.get("tree_L", 0) or 0)
        if L <= 0:
            N = max(1, int(st.get("N", 1)))
            L = max(1, int(math.ceil(math.log2(N))))
        # L fp16 storage stages (1 leaf spectrum + L-1 intermediate slabs; root butterfly in fp32) with 1.5x margin
        return 1.5 * ((1.0 + FP16_U) ** L - 1.0)
    # 1 fp16 storage stage (leaf spectrum) + fp32 accumulator (INCOH_DIRECT, MAXPLUS_TRACK) with 2x margin
    return 2.0 * FP16_U
VBALL = 4.0 * math.pi / 3.0
VCELL_A3STAR = 32.0 / (5.0 * math.sqrt(5.0))     # A3* Voronoi cell volume at covering radius 1
D_HEX = math.sqrt(3.0 / 5.0)                     # A3* cell: distances of the hexagonal and square faces
D_SQ = 2.0 / math.sqrt(5.0)


class Twin:
    """Interface of a primitive twin. `spec` is the plan entry (dict) of the primitive; `ctx` holds stage geometry,
    box, data layout (timestamps, weights) and the stage index. Exact (arb) and search (float) modes share code."""

    kind = None  # plan kind string, e.g. "fstat_seg", "INCOH_TREE", "a3star", "chi2_tail"

    def __init__(self, spec, ctx):
        self.spec, self.ctx = spec, ctx

    def counts(self):
        """Deterministic counts per tile and per box: templates, children per parent (m), units per call.
        Returns {'units': {unit name: count}, 'fft_calls': {class: count}, 'templates': K, 'm_max': m}."""
        raise NotImplementedError

    def null_tail(self, x, exact=False):
        """P0(stat >= x (1 - VN_THRESH_GUARD)) for one template (upper bound; arb ball if exact)."""
        raise NotImplementedError

    def miss_law(self, depth, c, exact=False):
        """Retained power / miss probability law at depth D and population node c, over the stage's offset law."""
        raise NotImplementedError

    def memory_bytes(self):
        """Peak arena bytes of the primitive on one tile (planner RAM limit)."""
        raise NotImplementedError


REGISTRY = {}


def register(cls):
    """Class decorator: REGISTRY[cls.kind] = cls. Package agents register their twins in their own modules."""
    if not cls.kind:
        raise ValueError("twin without kind")
    REGISTRY[cls.kind] = cls
    return cls


def twin_for(kind):
    try:
        return REGISTRY[kind]
    except KeyError:
        raise NotImplementedError(f"no twin registered for {kind!r}") from None


# ---------------------------------------------------------------------------------------------- population, offsets
def g_pop(c):
    """Amplitude factor of the population node c = cos(iota) (psi, phi0 averaged): ((1+c^2)^2/4 + c^2) / 0.8."""
    c = np.asarray(c, dtype=float)
    return ((1.0 + c * c) ** 2 / 4.0 + c * c) / 0.8


def c_nodes(n=400):
    """Left endpoints c_j = j / n (power nondecreasing in c: the Riemann sum is a lower bound)."""
    return np.arange(n, dtype=float) / n


def _cap(rho, d):
    h = np.maximum(0.0, rho - d)
    return math.pi * h * h * (3.0 * rho - h) / 3.0


def a3star_cdf_lower(t):
    """Certified lower bound on P(|delta|^2 <= t) for delta uniform on the A3* (BCC) Voronoi cell of covering radius 1:
    ball volume minus the caps cut by the 8 hexagonal and 6 square faces (inclusion-exclusion lower bound)."""
    t = np.asarray(t, dtype=float)
    rho = np.sqrt(np.clip(t, 0.0, None))
    v = VBALL * rho ** 3 - 8.0 * _cap(rho, D_HEX) - 6.0 * _cap(rho, D_SQ)
    return np.where(t >= 1.0, 1.0, np.clip(v / VCELL_A3STAR, 0.0, 1.0))


def offset_law(lattice="a3star", n=400):
    """Atoms (t_j, w_j) of a law of m' = |delta|^2 / R^2 that is stochastically larger than the true one: right
    endpoints t_j = j/n with P(m' <= t_j) = running max of a certified CDF lower bound (AUDIT_R2 offset_law, N4
    offset_dist). Used with retained power r(t) nonincreasing in t, so every miss is an upper bound."""
    t = np.arange(1, n + 1, dtype=float) / n
    if lattice == "a3star":
        F = np.maximum.accumulate(a3star_cdf_lower(t))
    elif lattice == "point":     # no offset (deterministic worst case is given in the law itself)
        return np.array([0.0]), np.array([1.0])
    else:
        raise NotImplementedError(f"offset law of lattice {lattice!r}")
    F = np.clip(F - 1e-13, 0.0, 1.0)
    F[-1] = 1.0
    w = np.diff(np.concatenate([[0.0], F]))
    keep = w > 0.0
    return t[keep], w[keep]


def sigma_e(Ps, ys, zs):
    """R5 Lemma S2: RMS piecewise phase error of segment spectra (zero-mean segment referencing): oversampling Ps,
    fd and fdd column residuals ys, zs (in units of 1/T_s^2, 1/T_s^3)."""
    sd = math.pi / (Ps * math.sqrt(12.0))
    se = math.pi * ys / (2.0 * math.sqrt(180.0))
    sz = math.pi * zs / (6.0 * math.sqrt(448.0))
    return math.sqrt((sd + sz) ** 2 + se ** 2)


# ---------------------------------------------------------------------------------------------- stage laws
BERNSTEIN_DGRID = (0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0)


@dataclass
class StageLaw:
    """Retained-power law of one stage.

    mode = "atoms": discrete retained-power atoms r_a (fraction of nominal non-centrality) with weights w_a, shape (A,)
      or (classes, A) (the guarantee is per source: minimum over classes).
    mode = "tail_bound": Chernoff / Bernstein lower-tail envelope per offset cell:
      r: shape (cells, G) or (classes, cells, G) — retained power lower bounds r_{i,j} >= 0,
      p: same shape as r — certified lower bounds p_{i,j} <= P(R >= r_{i,j} | cell i) in [0, 1],
      w: shape (cells,) or (classes, cells) — cell weights >= 0 summing to <= 1 (default uniform 1/cells).
      Per cell i and node c: P(detect | i, c) >= max_j [ p_{i,j} * Q_dof(x; lam(D, c) * r_{i,j}) ].
    """
    r: np.ndarray                      # atoms: (A,) or (classes, A); tail_bound: (cells, G) or (classes, cells, G)
    w: np.ndarray                      # atoms: same as r; tail_bound: (cells,) or (classes, cells)
    lemma: str = "atoms"
    offset_law: str = "Q14.3a"
    describe: str = ""
    mode: str = "atoms"
    p: np.ndarray = None               # tail_bound only: same shape as r
    lattice_params: dict = None        # law_lattice only: mu, sigma, offsets t and retained-power law (gap amplification)

    def classes(self):
        r = np.atleast_2d(self.r)
        w = np.atleast_2d(self.w)
        return r, w

    def tail_classes(self):
        r = np.asarray(self.r, dtype=float)
        p = np.asarray(self.p, dtype=float)
        w = np.asarray(self.w, dtype=float)
        if r.ndim == 2:
            r = r[None, :, :]
            p = p[None, :, :]
        if w.ndim == 1:
            w = w[None, :]
        return r, p, w


def law_lattice(mu, sigma=0.0, lattice="a3star", n=400, lemma="SC-BCC (N4) / R2 lattice mismatch", law=None):
    """Lattice mismatch law: retained >= R(m), m = (sqrt(mu t) + sigma)^2, t ~ offset_law(lattice) (N4 Lemma SC-BCC,
    R2/AUDIT_R2 with sigma = 0, R13 with R5 Lemma S2's sigma_e). R is the retained-power law in force
    (vernier.retained: linear/1 = max(0, 1 - m), cos2/1 = cos^2(sqrt m) for m <= (pi/2)^2, else 0)."""
    law = _retained.check(law or _retained.current())
    t, w = offset_law(lattice, n)
    r = _retained.retained(mu, t, sigma, law=law)
    describe = f"lattice {lattice} mu={mu} sigma={sigma} n={n}"
    if law != _retained.LINEAR:
        describe += f" law={law}"
    return StageLaw(r=r, w=w, lemma=lemma, offset_law=f"Q14.3a {lattice}", describe=describe,
                    lattice_params={"mu": float(mu), "sigma": float(sigma), "t": t, "law": law})


def law_atoms(r, w, lemma="atoms", offset_law="Q14.3a"):
    r = np.asarray(r, dtype=float)
    w = np.asarray(w, dtype=float)
    if r.shape != w.shape:
        raise ValueError("law atoms: r and w differ in shape")
    if np.any(w < 0) or np.any(np.atleast_2d(w).sum(axis=1) > 1 + 1e-12):
        raise ValueError("law atoms: weights must be >= 0 and sum to <= 1 per class")
    return StageLaw(r=r, w=w, lemma=lemma, offset_law=offset_law)


def law_tail_bound(r, p, cell_w=None, lemma="Chernoff / Bernstein tail bound",
                   offset_law="Q14.3a cell partition"):
    """Lower-tail envelope law: P(R >= r[.., i, j] | cell i) >= p[.., i, j]."""
    r = np.asarray(r, dtype=float)
    p = np.asarray(p, dtype=float)
    if r.shape != p.shape or r.ndim not in (2, 3):
        raise ValueError("law tail_bound: r and p must share shape (cells, G) or (classes, cells, G)")
    if np.any(r < 0) or np.any(p < 0) or np.any(p > 1 + 1e-12):
        raise ValueError("law tail_bound: require r >= 0 and 0 <= p <= 1")
    p = np.clip(p, 0.0, 1.0)
    if cell_w is None:
        cell_w = np.full(r.shape[:-1], 1.0 / r.shape[-2], dtype=float)
    else:
        cell_w = np.asarray(cell_w, dtype=float)
    if cell_w.shape != r.shape[:-1]:
        raise ValueError("law tail_bound: cell_w shape mismatch")
    if np.any(cell_w < 0) or np.any(np.atleast_2d(cell_w).sum(axis=-1) > 1 + 1e-12):
        raise ValueError("law tail_bound: cell weights must be >= 0 and sum to <= 1")
    return StageLaw(r=r, w=cell_w, p=p, mode="tail_bound", lemma=lemma, offset_law=offset_law,
                    describe=f"tail_bound cells={r.shape[-2]} grid={r.shape[-1]}")


def law_bernstein(mu, V, M=1.0, b=1.0, dgrid=None, cell_w=None, margin=True, chernoff=None,
                  lemma="R8 Theorem S (Bernstein / Lemma S8 Chernoff)",
                  offset_law="Q14.3a cell partition"):
    """Bernstein lower-tail bound per offset cell (R8 Theorem S / Lemma S8), optionally combined with
    per-cell Chernoff (r, p) pairs by pointwise max (concatenation along the grid axis)."""
    mu_a = np.asarray(mu, dtype=float)
    V_a = np.asarray(V, dtype=float)
    if mu_a.shape != V_a.shape or mu_a.ndim not in (1, 2):
        raise ValueError("law bernstein: mu and V must share shape (cells,) or (classes, cells)")
    squeeze = mu_a.ndim == 1
    mu2 = np.atleast_2d(mu_a)
    V2 = np.atleast_2d(V_a)
    b2 = np.broadcast_to(np.asarray(b, dtype=float), mu2.shape).copy()
    if margin:
        mu2 = mu2 * (1.0 - 1e-9)
        V2 = V2 * (1.0 + 1e-9) + 1e-12
        b2 = b2 * (1.0 + 1e-9)
    kk = np.asarray(BERNSTEIN_DGRID if dgrid is None else dgrid, dtype=float)
    dl = kk[None, None, :] * (np.sqrt(np.maximum(V2, 0.0))[:, :, None] + b2[:, :, None] / 3.0)
    denom = 2.0 * (V2[:, :, None] + b2[:, :, None] * dl / 3.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        pb = np.where(dl > 0.0, 1.0 - np.exp(-dl * dl / np.where(denom > 0.0, denom, 1.0)), 0.0)
    if margin:
        pb = np.clip(pb * (1.0 - 1e-12) - 1e-15, 0.0, 1.0)
    rb = np.clip(mu2[:, :, None] - dl, 0.0, None) / float(M)
    if chernoff is not None:
        rc = np.asarray(chernoff["r"], dtype=float)
        pc = np.asarray(chernoff["p"], dtype=float)
        if rc.ndim == 2:
            rc = rc[None, :, :]
            pc = pc[None, :, :]
        rb = np.concatenate([rb, rc], axis=2)
        pb = np.concatenate([pb, pc], axis=2)
    if squeeze:
        rb, pb = rb[0], pb[0]
    return law_tail_bound(rb, pb, cell_w=cell_w, lemma=lemma, offset_law=offset_law)


def _tb_stride_mu(stage, mu=None):
    from .twins_bank import stride_mu
    return stride_mu(stage, mu)


def law_from_spec(spec, stage):
    """Law from a `meta.model.stages[k].law` entry."""
    kind = spec["kind"]
    if kind == "lattice":
        return law_lattice(_tb_stride_mu(stage, spec.get("mu", stage["bank"].get("mu"))), spec.get("sigma", 0.0),
                           spec.get("lattice", "a3star"), spec.get("n", 400),
                           lemma=spec.get("lemma", "SC-BCC (N4) / R2 lattice mismatch"))
    if kind == "atoms":
        return law_atoms(spec["r"], spec["w"], spec.get("lemma", "atoms"), spec.get("offset_law", "Q14.3a"))
    if kind == "point":
        return law_atoms([spec["r"]], [1.0], spec.get("lemma", "worst-case capture"), "worst case")
    if kind == "tail_bound":
        return law_tail_bound(spec["r"], spec["p"], spec.get("cell_w"),
                              lemma=spec.get("lemma", "Chernoff / Bernstein tail bound"),
                              offset_law=spec.get("offset_law", "Q14.3a cell partition"))
    if kind == "bernstein":
        return law_bernstein(spec["mu"], spec["V"], spec.get("M", 1.0), spec.get("b", 1.0),
                             spec.get("dgrid"), spec.get("cell_w"), spec.get("margin", True),
                             spec.get("chernoff"),
                             lemma=spec.get("lemma", "R8 Theorem S (Bernstein / Lemma S8 Chernoff)"),
                             offset_law=spec.get("offset_law", "Q14.3a cell partition"))
    raise NotImplementedError(f"law kind {kind!r}")


# ---------------------------------------------------------------------------------------------- float statistics
def chi2_sf(x, dof):
    return float(stats.chi2.sf(x, dof))


def chi2_isf(q, dof):
    return float(stats.chi2.isf(q, dof))


def ncx2_cdf(x, dof, lam):
    """P(ncx2_dof(lam) <= x), float (search mode); lam = 0 gives the central CDF."""
    lam = np.asarray(lam, dtype=float)
    out = special.chndtr(x, dof, np.maximum(lam, 1e-300))
    return np.where(lam <= 0.0, special.chdtr(dof, x), out)


def theoremF_logP(M, s, t):
    """log P(X + W >= s, X >= t), X ~ chi2_4, W ~ chi2_{4M-4} independent (R11 Lemma F0, closed form)."""
    if M == 1:
        x = max(s, t)
        return -0.5 * x + math.log1p(0.5 * x)
    a = s - t
    if a <= 0.0:
        return -0.5 * t + math.log1p(0.5 * t)
    m = 2 * M - 2
    lq4 = -0.5 * t + math.log1p(0.5 * t)
    q2m = float(special.gammaincc(m, 0.5 * a))
    lt1 = lq4 + math.log(q2m) if q2m > 0.0 else -1e300
    bracket = (1.0 + 0.5 * s) / m - a / (2.0 * (m + 1))
    lt2 = (-0.5 * s + m * math.log(0.5 * a) - math.lgamma(m) + math.log(bracket)) if bracket > 0.0 else -1e300
    hi = max(lt1, lt2)
    if hi <= -1e290:
        return -1e300
    return hi + math.log(math.exp(lt1 - hi) + math.exp(lt2 - hi))


def theoremF_threshold(Kp, desc, M, s, alpha):
    """Smallest t with Kp * min(Q_{4M}(s), desc * P_M(s, t)) <= alpha (R11 Theorem F); (t, ok)."""
    if math.log(Kp) + float(stats.chi2.logsf(s, 4 * M)) <= math.log(alpha):
        return 0.0, True
    target = math.log(alpha) - math.log(Kp) - math.log(desc)
    if theoremF_logP(M, s, 0.0) <= target:
        return 0.0, True
    lo, hi = 0.0, max(s + 50.0, -2.0 * target + 20.0)
    while theoremF_logP(M, s, hi) > target:
        hi *= 1.5
        if hi > 1e6:
            return float("inf"), False
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if theoremF_logP(M, s, mid) <= target:
            hi = mid
        else:
            lo = mid
    return hi, True


# ---------------------------------------------------------------------------------------------- ladder model
@dataclass
class StageModel:
    """One stage of the ladder as the certifier sees it (Q14 objects of stage k)."""
    k: int
    K: float                         # bound on |B_k u| for every shift u (bank / child bank)
    dof: int                         # statistic ~ chi2_dof under H0, ncx2_dof under H1
    x: float                         # threshold (plan select.x)
    L: float                         # span entering the non-centrality (s)
    law: StageLaw
    m: float = 0.0                   # children per parent (worst case, Q14 hch; conformance m_max) for k < K
    m_exp: float = None              # expected children per parent with the random shift (cost; R2 exp_eval_succ_le_indep)
    units_eval: dict = field(default_factory=dict)     # unit -> count per evaluated template
    fft_eval: dict = field(default_factory=dict)       # fft class -> count per evaluated template
    units_surv: dict = field(default_factory=dict)     # unit -> count per survivor
    fft_surv: dict = field(default_factory=dict)
    lineage: str = "R8 5.2 / Q14 IsRChain"
    select: dict = field(default_factory=dict)          # plan select entry
    q_override: float = None         # pass probability upper bound if the statistic is not chi2 (adapter)
    K_tile: float = None             # bound on the templates of any one tile (cert survivor_bounds, B5)
    fp16_rel_err: float = 0.0        # APPROXIMATE centred fp16 storage error bound eps_k (0.0 for fp32)
    dof_miss: int = None             # gap-aware law (gap_law): dof of the covered segments for the miss (null: dof)
    stat: str = "2f"                 # COH_SEGCOMB block statistic ("2f" or "lmax2", lmax_law.py)
    kappa: float = 1.0               # alignment factor of the lmax2 projection bound (L already scaled by it)
    am_psi: object = None            # psi-cell AM law (am_capture.PsiCells): miss = cell mixture, factors <= 1

    @property
    def dof_power(self):
        """Degrees of freedom of the miss law: the covered segments' dof under the gap-aware law, else dof."""
        return self.dof if self.dof_miss is None else int(min(self.dof, self.dof_miss))

    @property
    def m_cost(self):
        return self.m if self.m_exp is None else self.m_exp

    @property
    def x_size_float(self):
        """Conservative lower threshold for null tail P0(stat_fp16 >= x(1 - guard)) <= Q(x_size_float)."""
        xg = self.x * (1.0 - THRESH_GUARD)
        if self.fp16_rel_err > 0.0:
            return max(0.0, (xg - self.fp16_rel_err * self.dof) / (1.0 + self.fp16_rel_err))
        return xg

    @property
    def x_power_float(self):
        """Conservative upper threshold for miss P1(stat_fp16 < x) <= F(x_power_float)."""
        if self.fp16_rel_err > 0.0:
            return (self.x + self.fp16_rel_err * self.dof) / (1.0 - self.fp16_rel_err)
        return self.x


@dataclass
class LadderModel:
    stages: list
    snr_rate: float = SNR_RATE
    population: str = "per_source"
    fixed_units: dict = field(default_factory=dict)    # deterministic part c0 (pass, full-band FFTs, column work)
    fixed_fft: dict = field(default_factory=dict)
    final_rule: dict = field(default_factory=lambda: {"rule": "union"})
    sources: list = field(default_factory=list)        # per stage: where the law/counts came from
    pass_samples_convention: float = None
    surv_rule: str = "min"           # "min" | "tail" (Q14 hSv) | "correlated" (SVD twin) | "correlated_bound" (arb UB)
    pass_mismatch: float = 0.0       # PASS-1: power loss bound of the resampler, already applied to snr_rate
    plan_ref: dict = field(default=None, repr=False)   # source vernier-plan/1 dict (for correlated survivor twin)
    antenna_ab: list = field(default_factory=list)     # per 'ab' (2-dof) stage the certified retained fraction record
    antenna_f: list = field(default_factory=list)      # per antenna 'f' stage the window factor record

    # ---- float evaluation (search mode; the certifier has the rigorous twin of each function)
    def tails(self):
        out = []
        for st in self.stages:
            if st.q_override is not None:
                out.append(st.q_override)
            else:
                out.append(chi2_sf(st.x_size_float, st.dof))
        return out

    def expected_counts(self, tails=None, surv_rule=None):
        """Expected evaluated templates E_k and survivors Sv_k per stage.

        surv_rule:
          - "min" / "tail": Q14 recursion E_0 = K_0, Sv_k = min(K_k q_k, E_k) (or K_k q_k), E_{k+1} = m_k Sv_k.
          - "correlated": correlation-aware SVD survivor twin (requires plan_ref; falls back to aligned pair law).
          - "correlated_bound": rigorous arb upper bound (min of Q14, SVD-monotone pair bounds, and Ky Fan chains).
        """
        rule = self.surv_rule if surv_rule is None else surv_rule
        q = self.tails() if tails is None else tails
        if rule in ("correlated", "correlated_bound") and any(st.stat == "lmax2" for st in self.stages):
            rule = "min"     # lmax2: the correlation laws are chi2 laws of 2F sums; Q14 recursion with exact tails
        if rule == "correlated":
            from . import twins_survivor as _tsurv
            E, Sv = [], []
            for i, st in enumerate(self.stages):
                if i == 0:
                    e = st.K
                    sv = st.K * q[0]
                else:
                    m_prev = self.stages[i - 1].m_cost
                    e = m_prev * Sv[-1]
                    if self.plan_ref is not None and i < len(self.plan_ref.get("stages", [])):
                        res = _tsurv.conditional_stage_survival(
                            self.plan_ref, i, K_prev=self.stages[i - 1].K, K_cur=st.K, prev_surv=Sv[-1],
                        )
                        sv = res["E_surv"]
                    else:
                        pr = self.stages[i - 1]
                        p_j = _tsurv.pair_joint_tail(pr.x_size_float, st.x_size_float, pr.dof, st.dof, rho2=1.0)
                        p_c = p_j / max(q[i - 1], 1e-300)
                        sv = min(st.K * q[i], e * min(1.0, p_c))
                E.append(e)
                Sv.append(sv)
            return E, Sv
        if rule == "correlated_bound":
            from . import cert as _cert
            from . import twins_survivor as _tsurv
            if self.plan_ref is not None and len(self.plan_ref.get("stages", [])) == len(self.stages):
                K_fulls = [st.K for st in self.stages]
                m_maxs = [1.0] + [self.stages[i - 1].m for i in range(1, len(self.stages))]
                x_effs = [_cert.x_eff(st.x, st.dof, st.fp16_rel_err) for st in self.stages]
                dofs = [st.dof for st in self.stages]
                q_arbs = [
                    (_cert._flint().arb(st.q_override) if st.q_override is not None
                     else _cert.arb_chi2_sf(x_effs[i], st.dof))
                    for i, st in enumerate(self.stages)
                ]
                bnds = _tsurv.certify_survivor_bounds_arb(self.plan_ref, K_fulls, m_maxs, x_effs, dofs, q_arbs=q_arbs)
                Sv = [b["Sv_hi"] for b in bnds]
                E = [self.stages[0].K] + [self.stages[i - 1].m_cost * Sv[i - 1] for i in range(1, len(self.stages))]
                return E, Sv
        E, Sv = [], []
        for i, st in enumerate(self.stages):
            e = st.K if i == 0 else self.stages[i - 1].m_cost * Sv[-1]
            E.append(e)
            Sv.append(st.K * q[i] if rule == "tail" else min(st.K * q[i], e))
        return E, Sv

    def counted_units(self, tails=None):
        """Predicted units (whole box) and per stage, in the prices.cost format."""
        E, Sv = self.expected_counts(tails)
        tot = {"units": dict(self.fixed_units), "fft_calls": {str(c): n for c, n in self.fixed_fft.items()}}
        per = []
        for st, e, s in zip(self.stages, E, Sv):
            u = {}
            f = {}
            for name, n in st.units_eval.items():
                u[name] = u.get(name, 0.0) + n * e
            for name, n in st.units_surv.items():
                u[name] = u.get(name, 0.0) + n * s
            for cls, n in st.fft_eval.items():
                f[str(cls)] = f.get(str(cls), 0.0) + n * e
            for cls, n in st.fft_surv.items():
                f[str(cls)] = f.get(str(cls), 0.0) + n * s
            per.append({"units": u, "fft_calls": f})
            for name, n in u.items():
                tot["units"][name] = tot["units"].get(name, 0.0) + n
            for cls, n in f.items():
                tot["fft_calls"][cls] = tot["fft_calls"].get(cls, 0.0) + n
        return tot, per, E, Sv

    def _ftable(self, k):
        """Float CDF table of stage k on a geometric lambda grid (search mode; interpolation in log lambda)."""
        cache = self.__dict__.setdefault("_ftabs", {})
        if k not in cache:
            st = self.stages[k]
            xp = st.x_power_float
            scale = max(float(xp), float(st.dof), 1.0)
            lam_hi = min(1e7, max(1e4, 4.0 * scale + 400.0 * math.sqrt(scale)))
            grid = np.exp(np.arange(math.log(1e-8), math.log(lam_hi), math.log(FTAB_RATIO)))
            cache[k] = (np.log(grid), ncx2_cdf(xp, st.dof_power, grid), float(ncx2_cdf(xp, st.dof_power, 0.0)))
        return cache[k]

    def _miss_curve(self, k, lam0):
        """Float offset-averaged miss of stage k at base non-centralities lam0 (1-d): array (classes, len(lam0))."""
        st = self.stages[k]
        lg, tab, cdf0 = self._ftable(k)

        def cdf(lam):
            with np.errstate(divide="ignore"):
                v = np.interp(np.log(lam), lg, tab, left=cdf0, right=0.0)
            return np.where(lam > 0, v, cdf0)

        m = lam0.size
        if st.law.mode == "tail_bound":
            r, p, cw = st.law.tail_classes()
            ncls = r.shape[0]
            res = np.empty((ncls, m), dtype=float)
            for cls in range(ncls):
                rc, pc, wc = r[cls], p[cls], cw[cls]
                p_cls = np.empty(m, dtype=float)
                step = max(1, min(50, int(4e6 // max(1, rc.size))))
                for c0 in range(0, m, step):
                    lc = lam0[c0:c0 + step, None, None] * rc[None, :, :]
                    p_cell = np.max((1.0 - cdf(lc)) * pc[None, :, :], axis=2)
                    p_cls[c0:c0 + step] = p_cell @ wc
                res[cls] = np.clip(1.0 - p_cls, 0.0, 1.0)
            return res
        r, w = st.law.classes()
        rem = np.maximum(0.0, 1.0 - w.sum(axis=1))[:, None]
        out = np.empty((r.shape[0], m), dtype=float)
        step = max(1, int(4e6 // max(1, r.size)))
        for c0 in range(0, m, step):
            lam = lam0[None, c0:c0 + step, None] * r[:, None, :]
            out[:, c0:c0 + step] = np.clip(np.einsum("cna,ca->cn", cdf(lam), w) + rem, 0.0, 1.0)
        return out

    def _psi_curve(self, k):
        """Psi-cell AM law (search mode): the offset-averaged miss h(lam0) of a psi-cell stage on a log grid, interpolated."""
        cache = self.__dict__.setdefault("_psi_curves", {})
        if k not in cache:
            st = self.stages[k]
            lg, _, _ = self._ftable(k)
            r = st.law.tail_classes()[0] if st.law.mode == "tail_bound" else st.law.classes()[0]
            rpos = r[r > 0]
            rmin = max(float(rpos.min()) if rpos.size else 1.0, 1e-6)
            top = math.log(math.exp(lg[-1]) / rmin) + 1.0
            grid = np.arange(lg[0], top, math.log(FTAB_RATIO))
            cache[k] = (grid, self._miss_curve(k, np.exp(grid)), self._miss_curve(k, np.zeros(1))[:, 0])
        return cache[k]

    def misses(self, D, n=400):
        """beta_k(D, c_j) per stage (float search mode), per source class: list of arrays (classes, n)."""
        from .am_capture import psi_factors
        g = g_pop(c_nodes(n))
        out = []
        for k, st in enumerate(self.stages):
            lam0 = self.snr_rate * st.L * g / (D * D)
            psi = psi_factors(st, n)           # psi-cell law: (rel [n, N], w [N]) or None
            if psi is None:
                out.append(self._miss_curve(k, lam0))
                continue
            prel, pw = psi
            grid, h, h0 = self._psi_curve(k)
            lb = lam0[:, None] * prel
            with np.errstate(divide="ignore"):
                ll = np.log(lb)
            v = np.stack([np.where(lb > 0, np.interp(ll, grid, h[c], left=h0[c], right=h[c, -1]), h0[c])
                          for c in range(h.shape[0])])
            out.append(np.clip(v @ pw, 0.0, 1.0))
        return out

    def power(self, D, n=400):
        mi = self.misses(D, n)
        ncls = max(m.shape[0] for m in mi)
        tot = np.zeros((ncls, n))
        for m in mi:
            tot = tot + m           # broadcast: a stage with one class applies to all
        return float(np.min(np.mean(np.clip(1.0 - tot, 0.0, None), axis=1)))

    def depth(self, p_det=0.9, n=400, lo=None, hi=None, rtol=1e-6):
        """Float D_P (largest D with power >= p_det), bisection in log D."""
        lo = lo or 0.05
        hi = hi or 1000.0
        if self.power(lo, n) < p_det:
            return 0.0
        while self.power(hi, n) >= p_det:
            hi *= 2.0
        while hi / lo > 1.0 + rtol:
            mid = math.sqrt(lo * hi)
            if self.power(mid, n) >= p_det:
                lo = mid
            else:
                hi = mid
        return lo

    def size_float(self, alpha=0.01):
        q = self.tails()
        return self.stages[-1].K * q[-1]


# ---------------------------------------------------------------------------------------------- composition
MODEL_KEYS = ("K", "m", "m_exp", "law", "dof", "L", "units_eval", "fft_eval", "units_surv", "fft_surv", "q", "lineage",
              "K_tile")


def stage_dof(stage, plan=None):
    """2F per segment is chi2_4 under H0; incoherent / block sums of N terms give chi2_{4N} (single-detector-pair
    F-statistic convention used throughout). COH_DIRECT over the span: N = 1. A stage on an antenna 'ab'
    power provider sums one chi2_2 term per segment: 2N."""
    if plan is not None and antenna_ab_stage(plan, stage):
        return 2 * int(stage["N"])
    if plan is not None and keep_mask_stage(plan, stage):
        # Keep-masked provider: one chi2_2 term per KEPT (segment, detector) term (per-detector power) or one
        # chi2_4 term per KEPT segment (antenna 'f')
        from . import antenna_keep as _ak
        k = next(i for i, s in enumerate(plan["stages"]) if s is stage)
        return _ak.keep_dof(plan, k)
    return 4 * int(stage["N"])


def keep_mask_stage(plan, stage):
    """True if the stage reads a per-detector power provider with a keep_mask."""
    for sp in plan.get("spectra", []):
        if sp.get("id") == stage.get("spectra"):
            return bool(sp.get("keep_mask")) and sp.get("antenna", "per_detector") in ("per_detector", "f")
    return False


def antenna_f_stage(plan, stage):
    """True if the stage reads an antenna 'f' (4-dof F-statistic channels of sc_a) power provider."""
    for sp in plan.get("spectra", []):
        if sp.get("id") == stage.get("spectra"):
            return sp.get("antenna", "per_detector") == "f"
    return False


def antenna_ab_stage(plan, stage):
    """True if the stage reads an antenna 'ab' (dominant-response, 2-dof) power provider."""
    for sp in plan.get("spectra", []):
        if sp.get("id") == stage.get("spectra"):
            return sp.get("antenna", "per_detector") == "ab"
    return False


def box_bounds(box):
    """Physical box [lo, hi] in (f, fd, fdd); the fdd age rule uses its own tau (ABI 2, B3 `vn_box.tau_fdd_s`,
    falling back to fd's tau_s). Shared with the bank twin (twins_bank.box_bounds)."""
    try:
        from .twins_bank import box_bounds as _bb
        return _bb(box)
    except ImportError:                       # pragma: no cover
        f0, f1 = box["f"]
        fd, fdd = box["fd"], box["fdd"]
        tau = fd.get("tau_s", fdd.get("tau_s"))
        tau_fdd = fdd.get("tau_s") or tau
        lo = [f0, fd["lo"] if fd["rule"] == "range" else -f1 / tau, 0.0]
        hi = [f1, fd["hi"] if fd["rule"] == "range" else 0.0, 0.0]
        if fdd["rule"] == "range":
            lo[2], hi[2] = fdd["lo"], fdd["hi"]
        elif fdd["rule"] == "age":
            hi[2] = fdd["k_hi"] * f1 / (tau_fdd * tau_fdd)
        else:
            raise NotImplementedError("braking-index fdd rule without twins_bank")
        return lo, hi


def _primitive_stage(plan, i, ctx):
    """Stage model from registered primitive twins. Raises NotImplementedError naming the missing twin.

    Contract: the bank twin gives templates (over ctx['tiles']) and its offset law
    (`miss_law` -> CDF lower bound of |delta|^2 / R^2); the spectra twin gives the segment phase error
    (`sigma_e()`, default 0) and units per call; the combiner twin gives units per template and may override the
    stage law (`miss_law` -> StageLaw); the selector twin gives the threshold and dof."""
    st = plan["stages"][i]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    bank_kind = st["bank"]["kind"] if i == 0 else st["bank"]["lattice"]
    bctx = dict(ctx, stage=st, box=plan["box"], seed=plan["rng"]["seed"])
    try:  # integration: the bank twin's tiles and R1 geometry, as the executor's tiler and plan decoder make them
        from .twins_bank import plan_bank_geom, plan_tiles
        bctx.setdefault("tiles", plan_tiles(plan))
        bctx.setdefault("geom", plan_bank_geom(plan, i))
    except ImportError:                       # pragma: no cover
        pass
    if i > 0:
        bctx["parent_stage"] = plan["stages"][i - 1]
    # Plan-derived context of the combiner twin (reads N, T, L, x, mu, G, T_seg, emit, dof, m_max)
    cctx = dict(ctx, N=int(st["N"]), T=float(st["T"]), L=float(st["L"]), x=float(st["select"]["x"]),
                mu=float(st["bank"].get("mu", 0.0)), G=int(st["combine"].get("G", 1)), T_seg=float(sp["T_seg"]),
                emit=sp["emit"], dof=stage_dof(st, plan), m_max=int(st["bank"].get("m_max", 0)))
    tw_spec = twin_for(sp["kind"])(sp, ctx)
    tw_comb = twin_for(st["combine"]["kind"])(st["combine"], cctx)
    tw_bank = twin_for(bank_kind)(st["bank"], bctx)
    twin_for(st["select"]["kind"])
    cb = tw_bank.counts()
    try:
        law = tw_comb.miss_law(None, None)
    except (NotImplementedError, TypeError, ValueError):
        # Combiner twins may implement miss_law(depth, c) -> probability instead of
        # miss_law() -> StageLaw; fall back to the lattice law in that case.
        law = None
    if not isinstance(law, StageLaw):
        sig = float(getattr(tw_spec, "sigma_e", lambda: 0.0)())
        if st["bank"].get("mu") is None:
            # rectangular grids carry no mu: their retained-power law must come from the combiner / spectra twins
            # (docs/INTEGRATION.md issue 10) or from the plan's `model` block
            raise NotImplementedError(f"stage {i}: no retained-power law for a {bank_kind} bank without mu "
                                      "(combiner twin gives no StageLaw; use the plan's model block)")
        if st["bank"].get("enclosure") == "pattern":
            from .pattern_law import plan_stage_law   # certified pattern offset law (pattern enclosure)
            law, _ = plan_stage_law(plan, i, sigma=sig)
        else:
            law = law_lattice(_tb_stride_mu(st), sig, "a3star" if bank_kind == "a3star" else bank_kind)
    units, fft = {}, {}
    for t in (tw_spec, tw_comb):
        c = t.counts()
        for name, n in c.get("units", {}).items():
            units[name] = units.get(name, 0.0) + n
        for cls, n in c.get("fft_calls", {}).items():
            fft[str(cls)] = fft.get(str(cls), 0.0) + n
    m = 0.0
    if i + 1 < len(plan["stages"]):
        m = float(plan["stages"][i + 1]["bank"].get("m_max", 0))
    kt = cb.get("templates_per_tile")
    return StageModel(k=i, K=float(cb["templates"]), dof=stage_dof(st, plan), x=float(st["select"]["x"]), L=float(st["L"]),
                      law=law, m=m, units_eval=units, fft_eval=fft, select=st["select"],
                      K_tile=float(max(kt)) if kt else None, fp16_rel_err=stage_fp16_rel_err(plan, i))


# PASS-1 (APPROXIMATE): worst-case fractional power (2F) loss of the band-series resampler relative to
# sinc_ref, bounded from measured worst cases with margin. Rows (kind, impl, taps_min, fs_over_band_min, bound): a plan
# uses the smallest bound whose taps and fs_over_band are <= its own (more taps and a wider guard band lose less).
# Evidence: MFD carrier-offset sweeps over the tile passband (incoherent 1 h and coherent 16 h):
# wls(12) fob 1.445 worst 3.44e-5, wls(16) fob 2.0 worst 2.66e-5; sweep at the planner's fob 1.25
# with wls(12) (noise-free MFD tones at 10 offsets u = -0.49..0.49 of the
# box, I40K 30-d semicoherent plan): worst 2.2e-5. Bounds keep >= 9x margin over every measured worst case.
PASS_MISMATCH_TABLE = (
    ("wls", "ref", 12, 1.25, 5.0e-4),
    ("wls", "ref", 12, 1.445, 5.0e-4),
    ("wls", "ref", 16, 2.0, 2.5e-4),
)


def pass_mismatch(plan, meta=None):
    """Certified resampler power-loss bound for the plan's prep (0 for sinc_ref; ValueError if no measured bound
    covers the resampler, taps and fs_over_band). An explicit model value (`model.pass_mismatch`) overrides it if
    it is larger (a plan may be more conservative, never less)."""
    prep = plan.get("prep", {})
    rs = prep.get("resampler", {})
    kind, impl = rs.get("kind", "sinc_ref"), rs.get("impl", "ref") or "ref"
    if kind == "sinc_ref":
        m = 0.0
    else:
        taps, fob = int(rs.get("taps", 0)), float(prep.get("fs_over_band", 0.0))
        rows = [b for (k, i, t, f, b) in PASS_MISMATCH_TABLE
                if k == kind and i == impl and taps >= t and fob >= f - 1e-12]
        if not rows:
            raise ValueError(f"pass_mismatch: no measured bound for resampler {kind}/{impl} taps {taps} "
                             f"fs_over_band {fob}")
        m = min(rows)
    explicit = float((meta or {}).get("pass_mismatch", 0.0))
    return max(m, explicit)


def ladder_model(plan, layout=None):
    """Compose the generic ladder model of a plan (twin composition).

    Per stage, the source is the plan's `meta.model.stages[k]` block where present (adapter migration path: K, m,
    law, units), otherwise the registered primitive twins. Plan fields always define the structure: N (dof), L
    (non-centrality span), select.x (threshold), bank.mu (lattice law), bank.m_max (child bound)."""
    # Top-level plan block `model`; `meta.model` is accepted as an alias for compatibility
    meta = plan.get("model") or plan.get("meta", {}).get("model", {})
    mstages = meta.get("stages", [])
    ctx = {"plan": plan, "layout": layout}
    stages, sources = [], []
    for i, st in enumerate(plan["stages"]):
        blk = mstages[i] if i < len(mstages) else None
        if blk is None:
            stages.append(_primitive_stage(plan, i, ctx))
            sources.append("twins")
            continue
        for key in blk:
            if key not in MODEL_KEYS:
                raise ValueError(f"meta.model.stages[{i}]: unknown key {key!r}")
        if "law" in blk:
            law = law_from_spec(blk["law"], st)
        elif st["bank"].get("mu") is not None:
            law = law_lattice(_tb_stride_mu(st))
        else:
            raise ValueError(f"stage {i}: no law (meta.model.stages[{i}].law or bank.mu)")
        last = i + 1 == len(plan["stages"])
        m = 0 if last else blk.get("m", plan["stages"][i + 1]["bank"].get("m_max", 0))
        dof_i = int(blk.get("dof", stage_dof(st, plan)))
        if keep_mask_stage(plan, st):
            # A keep-masked stage sums only the kept terms; the model block carries the base (all-term) dof
            from . import antenna_keep as _ak
            dk = stage_dof(st, plan)
            if "dof" in blk and _ak.keep_dof(plan, i, base_dof=int(blk["dof"])) != dk:
                raise ValueError(f"stage {i}: keep_mask dof {dk} inconsistent with the model block dof {blk['dof']}")
            dof_i = dk
        stages.append(StageModel(
            k=i, K=float(blk["K"]), dof=dof_i, x=float(st["select"]["x"]),
            L=float(blk.get("L", st["L"])), law=law, m=float(m),
            m_exp=(float(blk["m_exp"]) if "m_exp" in blk else None),
            units_eval=dict(blk.get("units_eval", {})), fft_eval=dict(blk.get("fft_eval", {})),
            units_surv=dict(blk.get("units_surv", {})), fft_surv=dict(blk.get("fft_surv", {})),
            lineage=blk.get("lineage", "R8 5.2 / Q14 IsRChain"), select=st["select"],
            q_override=(float(blk["q"]) if "q" in blk else None),
            K_tile=(float(blk["K_tile"]) if "K_tile" in blk else None),
            fp16_rel_err=stage_fp16_rel_err(plan, i)))
        sources.append("meta.model")
    apply_lmax2(plan, stages)
    fixed = meta.get("fixed", {})
    pm = pass_mismatch(plan, meta)
    model = LadderModel(stages=stages, snr_rate=float(meta.get("snr_rate", SNR_RATE)) * (1.0 - pm), pass_mismatch=pm,
                       population=meta.get("population", "per_source"),
                       fixed_units=dict(fixed.get("units", {})), fixed_fft=dict(fixed.get("fft_calls", {})),
                       final_rule=dict(meta.get("final", {"rule": "union"})), sources=sources,
                       pass_samples_convention=meta.get("pass_samples_convention"),
                       surv_rule=meta.get("surv_rule", "min"), plan_ref=plan)
    # Gap-aware stage law: a layout with per-detector SFT start times replaces the uniform
    # duty convention by the per-segment coverage (L_eff), the covered segments' dof and the mismatch amplification
    from . import gap_law as _gl
    if _gl.is_gap_layout(layout):
        if any(st.stat == "lmax2" for st in model.stages):
            raise NotImplementedError("lmax2 stages with a gap layout: kappa assumes the uniform duty convention")
        model, _ = _gl.apply_to_model(model, plan, layout)
    # Dominant-response (antenna 'ab') stages: certification fails closed (antenna_ab.NOT_CERTIFIABLE)
    if any(antenna_ab_stage(plan, st) for st in plan["stages"]):
        from . import antenna_ab as _ab
        _ab.apply_to_model(model, plan, layout if _gl.is_gap_layout(layout) else None)
    # Per-detector power stages (fft_seg / sc_a / dib / h4, no a/b demodulation) keep only the certified
    # antenna-pattern capture fraction of the F-statistic non-centrality (am_capture.py); VERNIER_AM_CAPTURE=off
    # reproduces the earlier law without AM capture (unsound for long segments) for comparisons only.
    if os.environ.get("VERNIER_AM_CAPTURE", "on") != "off":
        from . import am_capture as _am
        if any(_am.is_per_detector_power(_am.stage_provider(plan, k) or {}) for k in range(len(plan["stages"]))):
            _am.apply_to_model(model, plan, layout if _gl.is_gap_layout(layout) else None)
    # Block-table stages (demodulated fstat_seg, so disjoint from the AM stages above) keep the certified
    # capture fraction of the cell offset and the reference drift (blocktab.stage_capture), applied to L_k
    if any("blocktab" in (st.get("combine") or {}) for st in plan["stages"]):
        from . import blocktab as _bt
        _bt.apply_to_model(model, plan)
    # Antenna 'f' (4-dof F-statistic channels of sc_a) stages keep the certified window factor kappa_F
    if any(antenna_f_stage(plan, st) for st in plan["stages"]):
        from . import antenna_f as _af
        _af.apply_to_model(model, plan, layout if _gl.is_gap_layout(layout) else None)
    # Stages that see only part of the read window keep the worst-orientation window antenna factor
    # (antenna_window.py); VERNIER_WINDOW_ANTENNA=off reproduces the constant-rate law for comparisons only
    if os.environ.get("VERNIER_WINDOW_ANTENNA", "on") != "off" and plan.get("box", {}).get("sky"):
        from . import antenna_window as _aw
        recs = []
        for st, (r, rec) in zip(model.stages, _aw.plan_factors(plan)):
            if r < 1.0:
                st.L = st.L * r
            recs.append(rec)
        model.antenna_window = recs
    return model


def apply_lmax2(plan, stages):
    """Stages with combine.stat = 'lmax2' (lmax_law.py): exact null tail S_n (certified arb upper bound at
    the guarded threshold, as q_override), miss law ncx2_{2n}(kappa lambda) by the projection bound (dof_miss = 2n,
    L scaled by kappa). n = N blocks."""
    from . import lmax_law as _lm
    kap = None
    for i, st in enumerate(plan["stages"]):
        if not _lm.is_lmax2(st):
            continue
        if kap is None:
            kap = _lm.plan_kappas(plan)
        sm, n = stages[i], int(st["N"])
        if sm.fp16_rel_err:
            raise NotImplementedError("lmax2 is CPU-only (no fp16 storage)")
        sm.stat, sm.kappa = "lmax2", float(kap[i])
        sm.q_override = _lm.tail_upper(sm.x, n)
        sm.dof_miss = 2 * n
        sm.L = sm.L * sm.kappa


# Primitive twins register themselves on import (twins.py imports them). Imported
# last: they import Twin and register from this module. A package that has not landed yet is skipped.
for _mod in ("twins_spectra", "twins_combine", "twins_bank", "twins_select", "twins_survivor"):
    try:
        __import__(f"{__package__}.{_mod}")
    except ModuleNotFoundError as _e:
        if _e.name != f"{__package__}.{_mod}":
            raise
del _mod
