-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Ya, package YaAbsorb: absorption of a square root, and the self-pairing identity

Statements.
1. `ya_absorb_sqrt`: in `ℝ≥0∞`, `A ≠ ⊤` and `A ≤ N^{1/2} (C A)^{1/2}` give `A ≤ C N` (any `N, C`, also `0` and `⊤`).
2. `ya_enorm_integral_mul_conj`: if `ψ λ · conj φ(λ) = |φ(λ)|²` pointwise and `|φ|²` is integrable, then
   `‖∫ ψ conj φ‖ₑ = ∫⁻ |φ|²`.
Source: `EXTENSION.md` sect. A (final step of the duality argument). Template for 2: the private
`OneSided.enorm_integral_conj_eq` (OneSided.lean lines 466-476), verbatim up to names.

Proof plans.
* `ya_absorb_sqrt` (about 20 lines): `rcases eq_or_ne A 0 with h0 | h0`; if `A = 0`: `simp [h0]`.
  Otherwise square `h`: `have h2 : A ^ 2 ≤ (N ^ (1/2:ℝ) * (C * A) ^ (1/2:ℝ)) ^ 2 := pow_le_pow_left₀ zero_le h 2`;
  the right side equals `N * (C * A)`: `mul_pow`, and `(x ^ (1/2:ℝ)) ^ 2 = x` for every `x : ℝ≥0∞`
  (`← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`, `(1/2:ℝ) * (2:ℕ) = 1` by `norm_num`, `ENNReal.rpow_one`).
  So `A * A ≤ (C * N) * A` (`sq`, `ring_nf`/`mul_comm`), and `(ENNReal.mul_le_mul_iff_left h0 hA).1`
  (or `ENNReal.mul_le_mul_right h0 hA`, whichever name exists) cancels `A`.
* `ya_enorm_integral_mul_conj` (11 lines): copy of `OneSided.enorm_integral_conj_eq`: `simp only [hψ]`, `integral_ofReal`,
  `Complex.norm_real`, `Real.norm_of_nonneg (integral_nonneg ...)`, `ofReal_integral_eq_lintegral_ofReal hint`,
  `ENNReal.ofReal_pow (norm_nonneg _)`, `ofReal_norm`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Squaring and taking the `1/2`-power cancel in `ℝ≥0∞`: `(x ^ (1/2)) ^ 2 = x`. -/
private lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Absorbing a square root: `A ≤ √N · √(C A)`, `A < ∞` ⇒ `A ≤ C N`. -/
theorem ya_absorb_sqrt (A N C : ℝ≥0∞) (hA : A ≠ ⊤)
    (h : A ≤ N ^ (1 / 2 : ℝ) * (C * A) ^ (1 / 2 : ℝ)) : A ≤ C * N := by
  rcases eq_or_ne A 0 with h0 | h0
  · simp [h0]
  have h2 : A ^ 2 ≤ (N ^ (1 / 2 : ℝ) * (C * A) ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ zero_le h 2
  rw [mul_pow, rpow_half_sq, rpow_half_sq] at h2
  have h3 : A * A ≤ A * (C * N) := by
    calc A * A = A ^ 2 := (sq A).symm
    _ ≤ N * (C * A) := h2
    _ = A * (C * N) := by ring
  exact (ENNReal.mul_le_mul_iff_right h0 hA).1 h3

/-- For `ψ conj φ = |φ|²` pointwise, the pairing has modulus `∫⁻ |φ|²`. -/
theorem ya_enorm_integral_mul_conj (ψ φ : ℝ × ℝ × ℝ → ℂ)
    (hψ : ∀ lam, ψ lam * starRingEnd ℂ (φ lam) = ((‖φ lam‖ ^ 2 : ℝ) : ℂ))
    (hint : Integrable (fun l => ‖φ l‖ ^ 2)) :
    ‖∫ lam, ψ lam * starRingEnd ℂ (φ lam)‖ₑ = ∫⁻ l, ‖φ l‖ₑ ^ 2 := by
  simp only [hψ]
  have hI : ∫ lam, ((‖φ lam‖ ^ 2 : ℝ) : ℂ) = ((∫ lam, ‖φ lam‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hI]
  have hr : 0 ≤ ∫ l, ‖φ l‖ ^ 2 := integral_nonneg fun l => by positivity
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun l => by positivity)]
  exact lintegral_congr fun l => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end GwExponent.Algebra
