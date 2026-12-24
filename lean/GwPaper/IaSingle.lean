-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaBridge
import GwPaper.IaCapW

/-!
# Ia (group Ik), package `IaSingle`: single-orientation capped bound (instance of GWCeiling T3)

(one application of an existing theorem plus rewriting).

Paper Sect. 4.1, Eq. (capped) in its sharp form
`E₁[φ] ≤ (1 - E₀ w) + α E₀ w + √(α(1-α)) √(Var₀(w)/N)`, `w = min(Λ, Λ(t))`
(the displayed form in the paper lacks the factor `(1-α)` on `E₀[(Λ-τ)₊]`; see the design notes of part Ik, item 1).

## Statements
* `ia_power_le_one`: power `≤ 1` (probability measure `altLam n λ`).
* `ia_power_le_capBound`: power `≤ capBound n α λ t` (no hypothesis on `t`).
* `ia_single_capped_core`: power `≤ min 1 (capBound n α λ t)` (= interface `ia_single_capped` of `IaMain`).

## Proof plan
* `ia_power_le_one`: `haveI := ia_altLam_isProb hn lam`; `exact (hψ.integral_mem_Icc _).2`
  (`TauCeti.IsStatisticalTest.integral_mem_Icc` needs `[IsProbabilityMeasure μ]`).
* `ia_power_le_capBound`:
  ```
  rw [ia_altLam_eq]
  have h := GWCeiling.integral_test_indepCellMixture_le_truncated_cov hn GwQ2.chi4
    (GwQ1.measurable_ncx2LR lam) (GwQ1.ncx2LR_nonneg lam) (ia_integrable_ncx2LR lam) (ia_integral_ncx2LR lam)
    (ia_measurable_capW lam t) (ia_capW_nonneg lam t) (ia_capW_le lam t) (ia_integrable_capW_sq lam t)
    hψ hα0 hα (by rw [← ia_nullLaw_eq]; exact hsize)
  exact h
  ```
  Tested: `rw [ia_altLam_eq]; exact GWCeiling.integral_test_indepCellMixture_le_truncated_cov hn
  GwQ2.chi4 ... hψ hα0 hα hsize` closes the goal (`capBound`, `capMean`, `capSq` match by `rfl`; `hsize` can be passed
  directly since `ia_nullLaw_eq` is `rfl`).
* `ia_single_capped_core`: `le_min (ia_power_le_one hn lam hψ) (ia_power_le_capBound hn lam t hα0 hα hψ hsize)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_power_le_one {n : ℕ} (hn : 0 < n) (lam : ℝ≥0) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) : ∫ x, ψ x ∂altLam n lam ≤ 1 := by
  have := ia_altLam_isProb hn lam
  exact (hψ.integral_mem_Icc _).2

theorem ia_power_le_capBound {n : ℕ} (hn : 0 < n) (lam : ℝ≥0) (t : ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / 2) {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂altLam n lam ≤ capBound n α lam t := by
  rw [ia_altLam_eq]
  exact GWCeiling.integral_test_indepCellMixture_le_truncated_cov hn GwQ2.chi4
    (GwQ1.measurable_ncx2LR lam) (GwQ1.ncx2LR_nonneg lam) (ia_integrable_ncx2LR lam) (ia_integral_ncx2LR lam)
    (ia_measurable_capW lam t) (ia_capW_nonneg lam t) (ia_capW_le lam t) (ia_integrable_capW_sq lam t)
    hψ hα0 hα (by rw [← ia_nullLaw_eq]; exact hsize)

theorem ia_single_capped_core {n : ℕ} (hn : 0 < n) (lam : ℝ≥0) (t : ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ 1 / 2) {ψ : (Fin n → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂altLam n lam ≤ min 1 (capBound n α lam t) := by
  exact le_min (ia_power_le_one hn lam hψ) (ia_power_le_capBound hn lam t hα0 hα hψ hsize)

end GwPaper.Ik
