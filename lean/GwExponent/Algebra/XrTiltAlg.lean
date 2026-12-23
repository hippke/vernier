-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Algebraic identities for the cumulants (package `XrTiltAlg`)

Source: G1RC.md sect. 1 (tilted law: `bᵢ = aᵢ/(1 - 2taᵢ)`, `W = ∑ bᵢ(wᵢ² - 1)`), G1CLASS_S.md sect. 3.
Pure algebra, no measure theory. With `bᵢ = aᵢ/(1 - 2 t aᵢ)`:
* `xr_cgf_shift`: `Λ(t + λ) - Λ(t) - λ Λ'(t) = ∑ xrB(2 λ bᵢ)` (cumulant of `Y - Λ'(t)` under the tilt `t`), valid when
  `2taᵢ < 1` and `2(t + λ)aᵢ < 1`.
* `xr_rate_eq`: `I(t) = ∑ xrF(2 t aᵢ)` (when `2taᵢ < 1`).
* `xr_sig2_eq`: `t² σ_t² = ∑ xrG(2 t aᵢ)`.
* `xr_cgf_zero`: `Λ(0) = 0`, `xr_cgfD_zero`: `Λ'(0) = 0`, `xr_rate_zero`: `I(0) = 0`.

Proof plan. Termwise (`Finset.sum_congr`, `Finset.sum_sub_distrib`, `Finset.mul_sum`).
* `1 - 2(t+λ)a = (1 - 2ta)(1 - 2λb)` (`field_simp`), both factors positive (the second is the quotient of two positive
  numbers), `Real.log_mul`; then `-(t+λ)a + ta - λ · 2ta²/(1-2ta) = -λ b` (`field_simp; ring`).
* `xr_rate_eq`: `t · 2ta²/(1-2ta) + ta + ½ log(1-2ta) = u/(2(1-u)) + ½ log(1-u)` with `u = 2ta` (`field_simp; ring`).
* `xr_sig2_eq`: `t² · 2 (a/(1-2ta))² = (2ta)²/(2(1-2ta)²)` (`field_simp; ring`; if `1 - 2ta = 0` both sides are `0`
  by `div_zero`, so no hypothesis is needed).
* zeros: `simp [xrCgf, xrCgfD, xrRate]` (`Real.log_one`).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- Termwise identity behind `xr_cgf_shift`: with `c = 1 - 2ta > 0` and `1 - 2(t+λ)a > 0`,
the summand of `Λ(t+λ) - Λ(t) - λΛ'(t)` equals `xrB (2λ b)`, `b = a/c`. -/
private lemma xr_term_shift (a t lam : ℝ) (ht : 2 * t * a < 1) (htl : 2 * (t + lam) * a < 1) :
    (-((t + lam) * a) - Real.log (1 - 2 * (t + lam) * a) / 2) - (-(t * a) - Real.log (1 - 2 * t * a) / 2)
        - lam * (2 * t * a ^ 2 / (1 - 2 * t * a)) =
      xrB (2 * lam * (a / (1 - 2 * t * a))) := by
  have hc0 : (0 : ℝ) < 1 - 2 * t * a := by linarith
  have hd0 : (0 : ℝ) < 1 - 2 * (t + lam) * a := by linarith
  have hb : a / (1 - 2 * t * a) * (1 - 2 * t * a) = a := div_mul_cancel₀ a hc0.ne'
  have hk : 1 - 2 * lam * (a / (1 - 2 * t * a)) = (1 - 2 * (t + lam) * a) / (1 - 2 * t * a) := by
    rw [eq_div_iff hc0.ne']
    linear_combination (-2 * lam) * hb
  have hk0 : (0 : ℝ) < 1 - 2 * lam * (a / (1 - 2 * t * a)) := by
    rw [hk]
    exact div_pos hd0 hc0
  have hlog : Real.log (1 - 2 * (t + lam) * a) =
      Real.log (1 - 2 * t * a) + Real.log (1 - 2 * lam * (a / (1 - 2 * t * a))) := by
    rw [← Real.log_mul hc0.ne' hk0.ne', hk, mul_div_cancel₀ _ hc0.ne']
  unfold xrB
  rw [hlog, show 2 * t * a ^ 2 / (1 - 2 * t * a) = 2 * t * a * (a / (1 - 2 * t * a)) by ring]
  generalize a / (1 - 2 * t * a) = b at hb ⊢
  linear_combination lam * hb

theorem xr_cgf_shift (a : ι → ℝ) {t lam : ℝ} (ht : ∀ i, 2 * t * a i < 1)
    (htl : ∀ i, 2 * (t + lam) * a i < 1) :
    xrCgf a (t + lam) - xrCgf a t - lam * xrCgfD a t =
      ∑ i, xrB (2 * lam * (a i / (1 - 2 * t * a i))) := by
  unfold xrCgf xrCgfD
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact xr_term_shift (a i) t lam (ht i) (htl i)

/-- Termwise identity behind `xr_rate_eq`: `t · 2ta²/(1-2ta) + ta + ½ log(1-2ta) = xrF(2ta)`. -/
private lemma xr_term_rate (a t : ℝ) (ht : 2 * t * a < 1) :
    t * (2 * t * a ^ 2 / (1 - 2 * t * a)) - (-(t * a) - Real.log (1 - 2 * t * a) / 2) =
      xrF (2 * t * a) := by
  have hc0 : (0 : ℝ) < 1 - 2 * t * a := by linarith
  unfold xrF
  rw [show t * (2 * t * a ^ 2 / (1 - 2 * t * a)) = (t * a) * (2 * t * a) / (1 - 2 * t * a) by ring]
  generalize hc : 1 - 2 * t * a = c at hc0 ⊢
  have hu : 2 * t * a = 1 - c := by linarith
  rw [hu, show t * a = (1 - c) / 2 by linarith]
  have : c ≠ 0 := hc0.ne'
  field_simp
  ring

theorem xr_rate_eq (a : ι → ℝ) {t : ℝ} (ht : ∀ i, 2 * t * a i < 1) :
    xrRate a t = ∑ i, xrF (2 * t * a i) := by
  unfold xrRate xrCgfD xrCgf
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact xr_term_rate (a i) t (ht i)

/-- Termwise identity behind `xr_sig2_eq`: `t² · 2(a/(1-2ta))² = xrG(2ta)`. -/
private lemma xr_term_sig2 (a t : ℝ) :
    t ^ 2 * (2 * (a / (1 - 2 * t * a)) ^ 2) = xrG (2 * t * a) := by
  unfold xrG
  rcases eq_or_ne (1 - 2 * t * a) 0 with h | h
  · simp [h]
  · field_simp

theorem xr_sig2_eq (a : ι → ℝ) (t : ℝ) : t ^ 2 * xrSig2 a t = ∑ i, xrG (2 * t * a i) := by
  unfold xrSig2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => xr_term_sig2 (a i) t

theorem xr_cgf_zero (a : ι → ℝ) : xrCgf a 0 = 0 := by
  simp [xrCgf]

theorem xr_cgfD_zero (a : ι → ℝ) : xrCgfD a 0 = 0 := by
  simp [xrCgfD]

theorem xr_rate_zero (a : ι → ℝ) : xrRate a 0 = 0 := by
  simp [xrRate, xrCgf, xrCgfD]

end GwExponent.Algebra
