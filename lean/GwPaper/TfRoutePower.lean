-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TdMain

/-!
# Tf package `TfRoutePower` (route, `hπ` of `design_guarantee`)

Statement: the left Riemann sum hypothesis `hpow` gives `π0 ≤ ∫ (1 - Σ_k tfBetaFun ..) dγ`, `γ` = Lebesgue on [0,1].

Proof plan (~30 lines): `refine (td_ladder_power K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hpow).trans (le_of_eq ?_)`;
`setLIntegral_congr_fun measurableSet_Icc` (Mathlib; the `Filter.Eventually`/pointwise form of the current Mathlib):
on `c ∈ Icc 0 1`, `tfBetaFun .. c .. = ENNReal.ofReal (betaLat ..)` by `unfold tfBetaFun; rw [if_pos hc]`, so the two
integrands agree (`Finset.sum_congr rfl`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tf_hpi (K n nc : ℕ) (hn : 1 ≤ n) (hnc : 1 ≤ nc) (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k)
    (x L amp μ σ : ℕ → ℝ) (D : ℝ) (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) (π0 : ℝ≥0∞)
    (hpow : π0 ≤ ∑ i ∈ range nc, ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D ((i : ℝ) / nc) (amp k) (μ k) (σ k)) / nc) :
    π0 ≤ ∫⁻ c, (1 - ∑ k ∈ range (K + 1), tfBetaFun n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine (td_ladder_power K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hpow).trans (le_of_eq ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  simp only [tfBetaFun, if_pos hc]

end GwPaper.Ct
