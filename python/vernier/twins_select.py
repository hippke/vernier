# SPDX-License-Identifier: GPL-3.0-or-later
"""Twins of the selectors (src/select/select.c): null tails with the R7 guard, expected survivors, cap terms.

Selector kinds (plan stages[].select.kind): chi2_tail, fixed, union_final (rigid sums: chi2 with dof = 4 N_k under H0)
and empirical (no certified tail). The stage statistic passes when stat >= x (1 - VN_THRESH_GUARD) (prec.h R7), so
the twin's tail is evaluated at the guarded threshold: rounding can only add survivors, never lose them.

Caps: with overflow 'declare' a cap never drops a parent; the certificate adds the
Markov term P0(#surv > cap) <= E0 #surv / cap for each capped stage (per tile: E0 #surv_tile / cap_per_tile; per
cluster: E0 #surv_tile / cap_per_cluster, since a cluster can only overflow if the tile has > cap survivors).
"""
from .twins import Twin, register

THRESH_GUARD = 1.0e-6   # prec.h VN_THRESH_GUARD (float 1e-6f)


def guarded(x):
    """x (1 - VN_THRESH_GUARD) as the C compare sees it (fp32 product)."""
    import numpy as np
    return float(np.float32(x) * (np.float32(1.0) - np.float32(THRESH_GUARD)))


def chi2_sf(x, dof, exact=False):
    """P(chi2_dof >= x): float (scipy) or an mpmath upper bound (exact=True: 50 digits, rounded up)."""
    if exact:
        import mpmath as mp
        with mp.workdps(50):
            v = mp.gammainc(mp.mpf(dof) / 2, mp.mpf(x) / 2, mp.inf, regularized=True)
            return float(v) * (1 + 1e-15) + 1e-300
    from scipy import stats
    return float(stats.chi2.sf(x, dof))


def markov_cap_term(expected_survivors, cap):
    """P0(#surv > cap) <= E0 #surv / cap (Markov); 0 without a cap."""
    if not cap:
        return 0.0
    return min(1.0, expected_survivors / float(cap))


class _SelectTwin(Twin):
    """spec: the plan's stages[].select entry; ctx: {'templates': K_k per tile (from the bank/children twin),
    'n_tiles': tiles per box}."""

    def x(self):
        return float(self.spec["x"])

    def dof(self):
        return int(self.spec["dof"])

    def null_tail(self, x=None, exact=False):
        x = self.x() if x is None else x
        return chi2_sf(guarded(x), self.dof(), exact=exact)

    def expected_survivors(self):
        """E0 #survivors per tile = K q (q = null tail at the guarded threshold)."""
        return float(self.ctx.get("templates", 0)) * self.null_tail()

    def cap_terms(self):
        """Markov size terms of the caps (per box: summed over tiles), for cert.py."""
        cap = self.spec.get("cap", {})
        if cap.get("overflow") != "declare":
            return []
        e = self.expected_survivors()
        nt = int(self.ctx.get("n_tiles", 1))
        out = []
        for key in ("per_tile", "per_cluster"):
            if cap.get(key):
                out.append({"kind": "cap_markov", "cap": key, "E_surv": e, "value": min(1.0, nt * markov_cap_term(e, cap[key]))})
        return out

    def counts(self):
        e = self.expected_survivors()
        return {"units": {"survivor": e}, "fft_calls": {}, "templates": 0, "m_max": 0}

    def miss_law(self, depth, c, exact=False):
        raise NotImplementedError("selector miss: P(ncx2 < x) is composed by the ladder model")

    def memory_bytes(self):
        """Survivor arrays (c 4 x int32, lam 3 x fp64, parent, shift id, stat, flags, cluster, aux) + select scratch
        (keep, index, sort, cluster ids: ~ 6 x 8 B per survivor), at the per-tile cap or the expectation."""
        cap = self.spec.get("cap", {}).get("per_tile")
        n = cap if cap else self.expected_survivors()
        return int(n * (16 + 24 + 8 + 4 + 4 + 4 + 4 + 4 + 1 + 6 * 8))


@register
class Chi2TailTwin(_SelectTwin):
    kind = "chi2_tail"


@register
class FixedTwin(_SelectTwin):
    kind = "fixed"


@register
class UnionFinalTwin(_SelectTwin):
    kind = "union_final"

    def union_bound(self, K_box):
        """Full-box union bound K_K Q_dof(x (1 - guard)) (the Theorem F alternative lives in cert.py)."""
        return K_box * self.null_tail()


@register
class EmpiricalTwin(_SelectTwin):
    kind = "empirical"

    def null_tail(self, x=None, exact=False):
        raise NotImplementedError("empirical selector: measured only (uncertifiable)")

    def expected_survivors(self):
        return float(self.ctx.get("templates", 0)) * float(self.spec.get("q", 0.0))


# Correlation-aware survivor pair laws and arb upper bounds (twins_survivor.py)
from .twins_survivor import (  # noqa: E402
    arb_chernoff_pair_upper,
    arb_kyfan_chain_upper,
    arb_pair_tail_upper,
    certify_survivor_bounds_arb,
    conditional_stage_survival,
    pair_joint_tail,
    pair_tail_recombination,
    predict_plan_survivors,
    stage_is_refinement,
    stage_pair_overlap_bound,
)

__all__ = [
    "THRESH_GUARD",
    "arb_chernoff_pair_upper",
    "arb_kyfan_chain_upper",
    "arb_pair_tail_upper",
    "certify_survivor_bounds_arb",
    "conditional_stage_survival",
    "pair_joint_tail",
    "pair_tail_recombination",
    "predict_plan_survivors",
    "stage_is_refinement",
    "stage_pair_overlap_bound",
]
