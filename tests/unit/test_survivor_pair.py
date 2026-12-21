# SPDX-License-Identifier: GPL-3.0-or-later
"""Prototype pair law of the correlation-aware survivor twin (coherent recombination of the same segments)."""
import numpy as np
from scipy import stats

from vernier.twins_select import pair_tail_recombination


def test_recombination_pair_tail_matches_monte_carlo():
    rng = np.random.default_rng(7)
    G, blocks, ncomp = 4, 3, 2                      # 3 child blocks of 4 parent segments, 2 complex components
    n = 60000
    z = (rng.standard_normal((n, blocks, G, ncomp)) + 1j * rng.standard_normal((n, blocks, G, ncomp)))
    sp = (np.abs(z) ** 2).sum(axis=(1, 2, 3))                        # chi2(2 ncomp G blocks) = 48 dof
    sc = (np.abs(z.sum(axis=2)) ** 2 / G).sum(axis=(1, 2))           # chi2(2 ncomp blocks) = 12 dof
    a, b = stats.chi2.isf(0.02, 48), stats.chi2.isf(0.02, 12)
    mc = float(np.mean((sp >= a) & (sc >= b)))
    th = pair_tail_recombination(a, b, 12, 36)
    assert abs(th - mc) < 4 * np.sqrt(mc / n) + 1e-4
    assert th < 0.02 and th > 0.02 * 0.02                            # between independence and the marginal


def test_recombination_pair_tail_g1e14_stage2_is_far_below_the_marginal():
    # g1e14 (fdmt_subcoh_zoom n2-cert-067) stage 1 -> 2: dof 4096 -> 512, x 4462.75 -> 660.09
    p = pair_tail_recombination(4462.75, 660.09, 512, 3584)
    assert 1e-8 < p < 2e-7                                          # 7.4e-8 vs q_b = 1e-5
