-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClip
import GwExponent.Algebra.YoGaussDens

/-!
# Gaussian clipping error (package `YoTail`, part Yo)

Statement. For `L > 0`, `γ = N(0,1)`: `∫ (clip(t,-L,L) - t)² dγ ≤ 4 e^{-L²/2}/L²`
(ONE_BIT.md: "`E_φ (|Y|-L)_+²` ... by Gaussian tails"; this is the explicit form).

Proof plan.
* Pointwise: `(clip(t) - t)² = (max(|t| - L, 0))²` (`clipL_sub_sq`) `≤ (2/L²) exp(L|t| - L²)`: for `s = |t| - L ≥ 0`,
  `(Ls)²/2 ≤ exp(Ls)` (`Real.pow_div_factorial_le_exp` with `n = 2`, or `Real.quadratic_le_exp_of_nonneg`), and
  `exp(Ls) = exp(L|t| - L²)`; for `s < 0` the left side is `0`.
* `exp(L|t| - L²) ≤ exp(Lt - L²) + exp(-Lt - L²)` (`abs` cases, `Real.exp_pos`).
* `∫ exp(±Lt - L²) dγ = exp(L²/2 - L²) = exp(-L²/2)` (`yo_gauss_int_q (±L)` times `exp(-L²/2)`:
  `exp(cy - L²) = exp(-L²/2) · exp(cy - c²/2)` with `c² = L²`; `integral_mul_left`).
* Total: `(2/L²) · 2 exp(-L²/2)`. Integrability: `yo_integrable_exp`; measurability `continuous_clipL`;
  `integral_mono`, `integral_add`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_tail_integrable (L : ℝ) : Integrable (fun t => (clipL L t - t) ^ 2) (gaussianReal 0 1) := by
  have hc : Continuous fun t => (clipL L t - t) ^ 2 := ((continuous_clipL L).sub continuous_id).pow 2
  refine ((yo_integrable_sq.const_mul 8).add (integrable_const (2 * L ^ 2))).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h1 : |clipL L t| ≤ |t| + |L| := by
    unfold clipL
    rcases le_total t L with h | h
    · rw [min_eq_left h]
      rcases le_total (-L) t with h' | h'
      · rw [max_eq_right h']; linarith [abs_nonneg L]
      · rw [max_eq_left h']; rw [abs_neg]; linarith [abs_nonneg t]
    · rw [min_eq_right h]
      rcases le_total (-L) L with h' | h'
      · rw [max_eq_right h']; linarith [abs_nonneg t]
      · rw [max_eq_left h']; rw [abs_neg]; linarith [abs_nonneg t]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h2 : |clipL L t - t| ≤ 2 * |t| + |L| := by
    calc |clipL L t - t| ≤ |clipL L t| + |t| := abs_sub _ _
      _ ≤ 2 * |t| + |L| := by linarith
  have h3 : (clipL L t - t) ^ 2 ≤ (2 * |t| + |L|) ^ 2 := by
    rw [← sq_abs (clipL L t - t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp only [Pi.add_apply]
  nlinarith [sq_abs t, sq_abs L, sq_nonneg (2 * |t| - |L|)]

/-- Pointwise Gaussian-tail majorant of the clipping error. -/
private lemma yo_tail_pointwise {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (clipL L t - t) ^ 2 ≤ 2 / L ^ 2 *
      (Real.exp (-(L ^ 2) / 2) * Real.exp (L * t - L ^ 2 / 2)
        + Real.exp (-(L ^ 2) / 2) * Real.exp ((-L) * t - (-L) ^ 2 / 2)) := by
  rw [clipL_sub_sq hL.le]
  have hE1 : Real.exp (-(L ^ 2) / 2) * Real.exp (L * t - L ^ 2 / 2) = Real.exp (L * t - L ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp (-(L ^ 2) / 2) * Real.exp ((-L) * t - (-L) ^ 2 / 2)
      = Real.exp (-(L * t) - L ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE1, hE2]
  have hpos : 0 ≤ 2 / L ^ 2 * (Real.exp (L * t - L ^ 2) + Real.exp (-(L * t) - L ^ 2)) := by positivity
  rcases le_total (|t| - L) 0 with hs | hs
  · rw [max_eq_right hs]; simpa using hpos
  · rw [max_eq_left hs]
    have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hL.le hs)
    have hq2 : (L * (|t| - L)) ^ 2 / 2 ≤ Real.exp (L * (|t| - L)) := by
      nlinarith [mul_nonneg hL.le hs]
    have hex : Real.exp (L * (|t| - L)) ≤ Real.exp (L * t - L ^ 2) + Real.exp (-(L * t) - L ^ 2) := by
      have : L * (|t| - L) = L * |t| - L ^ 2 := by ring
      rw [this]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(L * t) - L ^ 2)]
      · rw [abs_of_nonpos ht]
        have : L * -t = -(L * t) := by ring
        rw [this]; linarith [Real.exp_pos (L * t - L ^ 2)]
    have hL2 : 0 < L ^ 2 := by positivity
    have : (|t| - L) ^ 2 ≤ 2 / L ^ 2 * Real.exp (L * (|t| - L)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL2]
      nlinarith
    calc (|t| - L) ^ 2 ≤ 2 / L ^ 2 * Real.exp (L * (|t| - L)) := this
      _ ≤ _ := by gcongr

theorem yo_tail_sq {L : ℝ} (hL : 0 < L) :
    ∫ t, (clipL L t - t) ^ 2 ∂(gaussianReal 0 1) ≤ 4 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by
  have hi1 : ∀ c : ℝ, Integrable (fun t : ℝ => Real.exp (-(L ^ 2) / 2) * Real.exp (c * t - c ^ 2 / 2))
      (gaussianReal 0 1) := fun c => (yo_integrable_exp c (-(c ^ 2) / 2) |>.congr
        (Filter.Eventually.of_forall fun t => by simp [sub_eq_add_neg, neg_div])).const_mul _
  have hi : Integrable (fun t : ℝ => 2 / L ^ 2 *
      (Real.exp (-(L ^ 2) / 2) * Real.exp (L * t - L ^ 2 / 2)
        + Real.exp (-(L ^ 2) / 2) * Real.exp ((-L) * t - (-L) ^ 2 / 2))) (gaussianReal 0 1) :=
    ((hi1 L).add (hi1 (-L))).const_mul _
  refine (integral_mono (yo_tail_integrable L) hi (yo_tail_pointwise hL)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hi1 L) (hi1 (-L)), integral_const_mul, integral_const_mul,
    yo_gauss_int_q, yo_gauss_int_q]
  ring

end GwExponent.Algebra
