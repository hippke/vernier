-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuRegimeCost`: the grid size `K T⁶` is `O(D¹² log⁶ D)` and at most `D¹³`

Source: THEOREM.md sect. 8 ("Work ... O(T⁶ log T) ... or Õ(D¹²)"); here the cost is the number of gates.

Statement.
* `yu_regime_cost`: for `K ≥ 0`, `C₁ > 0` there is `D₂ ≥ 3` with, for `D ≥ D₂` and `0 ≤ T ≤ 2C₁ D² log D`,
  `K T⁶ ≤ K (2C₁)⁶ D¹² (log D)⁶` and `K T⁶ ≤ D^13`.

Proof plan.
* First bound (any `D ≥ 3`): `log D ≥ 0` (`Real.log_nonneg`), `T⁶ ≤ (2C₁ D² log D)⁶` (`pow_le_pow_left₀`),
  `(2C₁ D² log D)⁶ = (2C₁)⁶ D¹² (log D)⁶` (`ring`), `mul_le_mul_of_nonneg_left hK`.
* Second: `log D ≤ D^(1/12) / (1/12) = 12 D^(1/12)` (`Real.log_le_rpow_div`), so
  `(log D)⁶ ≤ 12⁶ (D^(1/12))⁶ = 12⁶ D^(1/2)` (`pow_le_pow_left₀`, `← Real.rpow_natCast`, `← Real.rpow_mul`).
  With `M = K (2C₁)⁶ 12⁶` and `D₂ = max 3 ((M + 1)²)`: `D^(1/2) = √D ≥ M + 1 ≥ M` (`Real.sqrt_eq_rpow`,
  `Real.le_sqrt`, `Real.sqrt_le_sqrt`), hence `K T⁶ ≤ M D¹² D^(1/2) ≤ D^(1/2) D^(1/2) D¹² = D^13`
  (`Real.rpow_natCast`, `← Real.rpow_add`, `norm_num`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `(log D)⁶ ≤ 12⁶ √D` for `D ≥ 1`. -/
private lemma log_pow_six_le {D : ℝ} (hD : 1 ≤ D) :
    Real.log D ^ 6 ≤ 12 ^ 6 * Real.sqrt D := by
  have hD0 : 0 < D := by linarith
  have h1 : Real.log D ≤ D ^ (1 / 12 : ℝ) / (1 / 12) :=
    Real.log_le_rpow_div hD0.le (by norm_num)
  have h2 : Real.log D ≤ 12 * D ^ (1 / 12 : ℝ) := by
    have : D ^ (1 / 12 : ℝ) / (1 / 12) = 12 * D ^ (1 / 12 : ℝ) := by ring
    linarith
  have h3 : (12 * D ^ (1 / 12 : ℝ)) ^ 6 = 12 ^ 6 * Real.sqrt D := by
    have : (D ^ (1 / 12 : ℝ)) ^ 6 = D ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (D ^ (1 / 12 : ℝ)) 6, ← Real.rpow_mul hD0.le]
      norm_num
    rw [mul_pow, Real.sqrt_eq_rpow, this]
  calc Real.log D ^ 6 ≤ (12 * D ^ (1 / 12 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg hD) h2 6
    _ = _ := h3

theorem yu_regime_cost {K C₁ : ℝ} (hK : 0 ≤ K) (hC : 0 < C₁) :
    ∃ D₂ : ℝ, 3 ≤ D₂ ∧ ∀ D : ℝ, D₂ ≤ D → ∀ T : ℝ, 0 ≤ T → T ≤ 2 * C₁ * D ^ 2 * Real.log D →
      K * T ^ 6 ≤ K * (2 * C₁) ^ 6 * D ^ 12 * Real.log D ^ 6 ∧ K * T ^ 6 ≤ D ^ (13 : ℝ) := by
  set M : ℝ := K * (2 * C₁) ^ 6 * 12 ^ 6 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max 3 ((M + 1) ^ 2), le_max_left _ _, fun D hD T hT0 hT => ?_⟩
  have hD3 : 3 ≤ D := le_trans (le_max_left _ _) hD
  have hD0 : 0 < D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hfirst : K * T ^ 6 ≤ K * (2 * C₁) ^ 6 * D ^ 12 * Real.log D ^ 6 := by
    have hp : T ^ 6 ≤ (2 * C₁ * D ^ 2 * Real.log D) ^ 6 := pow_le_pow_left₀ hT0 hT 6
    calc K * T ^ 6 ≤ K * (2 * C₁ * D ^ 2 * Real.log D) ^ 6 := mul_le_mul_of_nonneg_left hp hK
      _ = _ := by ring
  refine ⟨hfirst, ?_⟩
  have hsq : M + 1 ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_max_right _ _) hD
  have hlg := log_pow_six_le (show 1 ≤ D by linarith)
  have hpos : 0 ≤ K * (2 * C₁) ^ 6 * D ^ 12 := by positivity
  have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hss : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have h13 : D ^ (13 : ℝ) = D ^ 12 * (Real.sqrt D * Real.sqrt D) := by
    rw [hss, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  calc K * T ^ 6 ≤ K * (2 * C₁) ^ 6 * D ^ 12 * Real.log D ^ 6 := hfirst
    _ ≤ K * (2 * C₁) ^ 6 * D ^ 12 * (12 ^ 6 * Real.sqrt D) :=
        mul_le_mul_of_nonneg_left hlg hpos
    _ = D ^ 12 * (M * Real.sqrt D) := by rw [hM]; ring
    _ ≤ D ^ 12 * (Real.sqrt D * Real.sqrt D) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hs0
    _ = _ := h13.symm

end GwExponent.Algebra
