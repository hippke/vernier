-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# Shd package: scalar and label-fraction auxiliaries (threshold algebra, monotonicity)

## the threshold `s_τ = (τ sd_0)^{1/d} / σ` (scalar algebra for Cor D1 and Thm CB)

Statements `shd_rpow_threshold` (and `shd_rpow_threshold8`, the same with `16` replaced by `8`): for `σ > 0`, `x > 0`, `d ≥ 1` and `s := x^{1/d} / σ`:
`0 < s`, `(s σ)^d = x`, and `K' / s^16 = K' (σ^d / x)^{16/d}` for every real `K'`.

Proof plan (about 60 lines). `s > 0`: `Real.rpow_pos_of_pos`, `div_pos`. `(s σ)^d = (x^{1/d})^d = x`:
`div_mul_cancel₀`, `Real.rpow_inv_natCast_pow` (write `1/d` as `(d : ℝ)⁻¹`, `one_div`). Last claim:
`(σ^d / x)^{16/d} = σ^16 / x^{16/d}` (`Real.div_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul`, `d * (16/d) = 16`
by `field_simp`), and `s^16 = x^{16/d} / σ^16` (`div_pow`, `← Real.rpow_natCast`, `← Real.rpow_mul`, `1/d * 16 = 16/d`);
then `field_simp`.

## monotonicity of label fractions

Statements: `shd_labelFrac_mono` (`p → q` pointwise gives `labelFrac p ≤ labelFrac q`) and
`shd_labelFrac_nonneg`.

Proof plan (about 30 lines): unfold `labelFrac`, `eθ`; `div_le_div_of_nonneg_right` with
`Fintype.card Θ ≥ 0` (`Nat.cast_nonneg`); `Finset.sum_le_sum`, `split_ifs` (the case `p θ`, `¬ q θ` contradicts the
hypothesis). Nonnegativity: `div_nonneg (sum_nonneg …) (Nat.cast_nonneg _)`.
(The same lemma exists privately in `SpkBlockTail` as `labelFrac_mono_of`; it is private, hence restated.)
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- Common identity behind the threshold: `K' / s^n = K' (σ^d / x)^{n/d}` for `s = x^{1/d} / σ`. -/
private lemma shd_threshold_pow (n : ℕ) {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d)
    (K' : ℝ) :
    K' / (x ^ ((1 : ℝ) / d) / σ) ^ n = K' * (σ ^ d / x) ^ ((n : ℝ) / d) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hA : (x ^ ((1 : ℝ) / d)) ^ n = x ^ ((n : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have hB : (σ ^ d / x) ^ ((n : ℝ) / d) = σ ^ n / x ^ ((n : ℝ) / d) := by
    rw [Real.div_rpow (pow_nonneg hσ.le d) hx.le, ← Real.rpow_natCast σ d,
      ← Real.rpow_mul hσ.le, show (d : ℝ) * ((n : ℝ) / d) = (n : ℝ) by field_simp,
      Real.rpow_natCast]
  rw [div_pow, hA, hB, div_div_eq_mul_div, mul_div_assoc]

theorem shd_rpow_threshold {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (K' : ℝ) :
    0 < x ^ ((1 : ℝ) / d) / σ ∧ (x ^ ((1 : ℝ) / d) / σ * σ) ^ d = x ∧
      K' / (x ^ ((1 : ℝ) / d) / σ) ^ 16 = K' * (σ ^ d / x) ^ ((16 : ℝ) / d) := by
  refine ⟨div_pos (Real.rpow_pos_of_pos hx _) hσ, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hσ.ne', one_div, Real.rpow_inv_natCast_pow hx.le (by omega)]
  · exact_mod_cast shd_threshold_pow 16 hσ hx hd K'

/-- The same threshold with the moment-8 exponent (sharp Thm CB). -/
theorem shd_rpow_threshold8 {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (K' : ℝ) :
    K' / (x ^ ((1 : ℝ) / d) / σ) ^ 8 = K' * (σ ^ d / x) ^ ((8 : ℝ) / d) := by
  exact_mod_cast shd_threshold_pow 8 hσ hx hd K'

end GwExponent.Algebra

open Finset Matrix

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ]

/-- Label fractions are monotone under pointwise implication of the events. -/
theorem shd_labelFrac_mono {p q : Θ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ θ, p θ → q θ) :
    labelFrac p ≤ labelFrac q := by
  unfold labelFrac eθ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro θ _
  by_cases hp : p θ
  · have hq := h θ hp
    simp [hp, hq]
  · by_cases hq : q θ <;> simp [hp, hq]

/-- Label fractions are nonnegative. -/
theorem shd_labelFrac_nonneg (p : Θ → Prop) [DecidablePred p] : 0 ≤ labelFrac p := by
  unfold labelFrac eθ
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro θ _
  split_ifs <;> norm_num

end GwExponent.Algebra
