-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrTiltAlg
import GwExponent.Algebra.XrScalar
import GwExponent.Algebra.XrMgf

/-!
# The rate controls the tilt (package `XrRate`)

Source: G1CLASS_S.md sect. 3 (with the corrected inequality of `XrScalar`), sect. 4 Case R' (Chernoff at the optimal
tilt), Case U (rate lower bound); G1RC.md sect. 3 (monotonicity of `φ`).

* `xr_rate_nonneg`: `0 ≤ I(t)` (`2taᵢ < 1`).
* `xr_tF2_le`: `t² ‖A⁺‖_F² ≤ I(t)` (`t ≥ 0`, `2taᵢ < 1`).
* `xr_tsig_le`: `t σ_t ≤ 2 √(I(t))` when `t ≥ 0` and `4 t aᵢ ≤ 1` for all `i` (tilt cap `t ≤ 1/(4 a₊)`).
* `xr_null_chernoff`: if `t ≥ 0`, `2taᵢ < 1` and `Λ'(t) ≤ η` then `P₀(η ≤ Y) ≤ exp(-I(t))`.
* `xr_phi_mask_le`: `φ_{m⁺}(t) ≤ 2 t d` when `t ≥ 0` and `4 t aᵢ ≤ 1` (`d = xrD a m`).

Proof plan.
* `xr_rate_eq` and `xrF_nonneg` termwise. `xr_tF2_le`: termwise `t² (aᵢ)₊² ≤ xrF(2taᵢ)`: for `aᵢ > 0`
  `xrF_ge_sq` (`(2taᵢ)²/4 = t² aᵢ²`); for `aᵢ ≤ 0` the left side is `0` (`max_eq_right`) and `xrF_nonneg`.
* `xr_tsig_le`: `xr_sig2_eq` and `xrG_le_four_xrF` termwise (`2taᵢ ≤ 1/2`) give `t² σ² ≤ 4 I`;
  `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`, `t σ = √(t² σ²)` (`Real.sqrt_mul`, `Real.sqrt_sq`, `t ≥ 0`).
* `xr_null_chernoff`: `xr_chernoff a 0` (`xrPm_zero`, `xrPhi a 0 t = 0` by `simp [xrPhi]`), then
  `-tη + Λ(t) ≤ -tΛ'(t) + Λ(t) = -I(t)` (`mul_le_mul_of_nonneg_left`), `Real.exp_le_exp`.
* `xr_phi_mask_le`: termwise: if `aᵢ > 0` then `1 - 2taᵢ ≥ 1/2`, so `t aᵢ mᵢ²/(1-2taᵢ) ≤ 2 t aᵢ mᵢ²`
  (`div_le_iff₀`), and `max (aᵢ) 0 = aᵢ`; else the mask is `0` and both sides are `0`.
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- Termwise bound behind `xr_tF2_le`: `t² (x)₊² ≤ xrF (2 t x)` for `t ≥ 0` and `2 t x < 1`. -/
private lemma xr_term_tF2 {x t : ℝ} (ht0 : 0 ≤ t) (hx : 2 * t * x < 1) :
    t ^ 2 * max x 0 ^ 2 ≤ xrF (2 * t * x) := by
  rcases lt_or_ge 0 x with h | h
  · rw [max_eq_left h.le]
    have hu : 0 ≤ 2 * t * x := mul_nonneg (mul_nonneg (by norm_num) ht0) h.le
    have h2 := xrF_ge_sq hu hx
    have h3 : (2 * t * x) ^ 2 / 4 = t ^ 2 * x ^ 2 := by ring
    linarith
  · rw [max_eq_right h]
    have h4 := xrF_nonneg hx
    nlinarith

theorem xr_rate_nonneg (a : ι → ℝ) {t : ℝ} (ht : ∀ i, 2 * t * a i < 1) : 0 ≤ xrRate a t := by
  rw [xr_rate_eq a ht]
  exact Finset.sum_nonneg fun i _ => xrF_nonneg (ht i)

theorem xr_tF2_le (a : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 2 * t * a i < 1) :
    t ^ 2 * xrF2 a ≤ xrRate a t := by
  rw [xr_rate_eq a ht]
  unfold xrF2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => xr_term_tF2 ht0 (ht i)

theorem xr_tsig_le (a : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 4 * t * a i ≤ 1) :
    t * Real.sqrt (xrSig2 a t) ≤ 2 * Real.sqrt (xrRate a t) := by
  have hu : ∀ i, 2 * t * a i ≤ 1 / 2 := fun i => by linarith [ht i]
  have hu1 : ∀ i, 2 * t * a i < 1 := fun i => by linarith [hu i]
  have hS : 0 ≤ xrSig2 a t := by
    unfold xrSig2
    positivity
  have hI : 0 ≤ xrRate a t := xr_rate_nonneg a hu1
  have h1 : t ^ 2 * xrSig2 a t ≤ 4 * xrRate a t := by
    rw [xr_sig2_eq a t, xr_rate_eq a hu1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => xrG_le_four_xrF (hu i)
  have h2 : (t * Real.sqrt (xrSig2 a t)) ^ 2 = t ^ 2 * xrSig2 a t := by
    rw [mul_pow, Real.sq_sqrt hS]
  have h3 : (2 * Real.sqrt (xrRate a t)) ^ 2 = 4 * xrRate a t := by
    rw [mul_pow, Real.sq_sqrt hI]
    norm_num
  have hsq : (t * Real.sqrt (xrSig2 a t)) ^ 2 ≤ (2 * Real.sqrt (xrRate a t)) ^ 2 := by
    rw [h2, h3]
    exact h1
  exact (sq_le_sq₀ (mul_nonneg ht0 (Real.sqrt_nonneg _)) (by positivity)).mp hsq

theorem xr_null_chernoff (a : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 2 * t * a i < 1) {η : ℝ}
    (hη : xrCgfD a t ≤ η) : xrP0 a η ≤ Real.exp (-xrRate a t) := by
  have h := xr_chernoff a 0 ht0 ht η
  rw [xrPm_zero] at h
  have hphi : xrPhi a 0 t = 0 := by simp [xrPhi]
  rw [hphi, add_zero] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  unfold xrRate
  have hmul : t * xrCgfD a t ≤ t * η := mul_le_mul_of_nonneg_left hη ht0
  linarith

theorem xr_phi_mask_le (a m : ι → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ i, 4 * t * a i ≤ 1) :
    xrPhi a (xrMask a m) t ≤ 2 * t * xrD a m := by
  unfold xrPhi xrD
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold xrMask
  rcases lt_or_ge 0 (a i) with h | h
  · rw [if_pos h, max_eq_left h.le]
    have hc : (1 / 2 : ℝ) ≤ 1 - 2 * t * a i := by linarith [ht i]
    have hnum : 0 ≤ t * a i * m i ^ 2 := mul_nonneg (mul_nonneg ht0 h.le) (sq_nonneg _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hnum (sub_nonneg.mpr (ht i))]
  · rw [if_neg (not_lt.mpr h), max_eq_right h]
    simp

end GwExponent.Algebra
