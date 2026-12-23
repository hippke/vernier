-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Ya, package YaCS: Cauchy-Schwarz for `ℝ≥0∞`-valued functions with natural squares

Statement: `∫⁻ a b ≤ (∫⁻ a²)^{1/2} (∫⁻ b²)^{1/2}` for a.e.-measurable `a, b : α → ℝ≥0∞` (no finiteness needed).
Source: standard (used in `EXTENSION.md` sect. A, fibre Cauchy-Schwarz; in `ya_box_trivial`). Users: YaDualBound, YaTrivial.

Proof plan (about 15 lines).
1. `have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb`
   (statement `∫⁻ a, (f * g) a ∂μ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * (∫⁻ a, g a ^ q ∂μ) ^ (1 / q)` with `p = q = (2 : ℝ)`).
2. `simp only [Pi.mul_apply, ENNReal.rpow_two] at h` turns `f a ^ (2 : ℝ)` into `f a ^ 2` (ℕ power);
   `1 / (2 : ℝ)` stays, matching the target `(1 / 2 : ℝ)`. `exact h`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Cauchy-Schwarz in `ℝ≥0∞` with natural squares. -/
theorem ya_lintegral_mul_le_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (a b : α → ℝ≥0∞)
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ x, a x * b x ∂μ ≤ (∫⁻ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  exact h

end GwExponent.Algebra
