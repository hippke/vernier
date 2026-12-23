-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcScale`: the scale parameters `n_T`, `η_T`, `J_T`

Statements (`n_T = ⌈log₂ T⌉₊`, `η_T = 2^{-20 n_T}`, `J_T = ⌈T⌉₊ 2^{20 n_T} + 1`):
* `yc_nT_spec`: `T ≤ 2^{n_T}` for `T > 0`.
* `yc_nT_le`: `n_T ≤ 2 log T + 1` for `T ≥ 1`.
* `yc_nT_pos`: `1 ≤ n_T` for `T ≥ 2`.
* `yc_eta_pos`, `yc_eta_le_one`: `0 < η_T ≤ 1`.
* `yc_eta_mul_pow_le`: `η_T T²⁰ ≤ 1` for `T > 0`.
* `yc_eta_zpow`: `η_T = 2^{-(20 n_T)}` as a `zpow` with exponent in `ℤ` (definitional; for rewriting).
* `yc_floor_bound`: for `0 < T`, `η_T ≤ R`, `|t| ≤ T`: `-J_T ≤ ⌊t/R⌋ ≤ J_T`.

Source: EXTENSION.md B2 ("Discard pieces with diameter below `T^{-20}`").

Proof plan:
* `yc_nT_spec`: `Real.logb 2 T ≤ n_T` (`Nat.le_ceil`); `T = 2 ^ (Real.logb 2 T)` (`Real.rpow_logb` with
  `0 < 2`, `2 ≠ 1`, `0 < T`); `Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)`; `Real.rpow_natCast`.
* `yc_nT_le`: `0 ≤ Real.logb 2 T` (`Real.logb_nonneg` with `1 < 2`, `1 ≤ T`); `n_T < logb 2 T + 1`
  (`Nat.ceil_lt_add_one`); `logb 2 T = log T / log 2` (`Real.logb`), `log 2 > 1/2` (`Real.log_two_gt_d9`), `log T ≥ 0`
  (`Real.log_nonneg`), so `log T / log 2 ≤ 2 log T` (`div_le_iff₀`); `linarith`.
* `yc_nT_pos`: `1 ≤ logb 2 T` since `2 ≤ T` (`Real.le_logb_iff_rpow_le` or `Real.logb_self_eq_one` and
  `Real.logb_le_logb_of_le`), then `Nat.one_le_ceil_iff` / `Nat.le_ceil` + `Nat.lt_ceil`.
* `yc_eta_pos`: `zpow_pos (by norm_num) _`. `yc_eta_le_one`: `zpow_le_one_of_nonpos₀ (by norm_num : 1 ≤ 2)` with
  `-(20 n_T) ≤ 0` (`omega`/`positivity`).
* `yc_eta_mul_pow_le`: `η_T = ((2:ℝ)^{n_T})⁻¹ ^ 20` (`zpow_neg`, `zpow_mul`, `zpow_natCast`, `inv_pow`); with
  `T ≤ 2^{n_T}` (`yc_nT_spec`) `T^20 ≤ (2^{n_T})^20` (`pow_le_pow_left₀`); `inv_mul_le_one` style:
  `(2^{n_T})^{-20} T^{20} ≤ 1` by `div_le_one`.
* `yc_eta_zpow`: `rfl`.
* `yc_floor_bound`: `|t / R| ≤ T / η_T` (`abs_div`, `div_le_div` with `η_T ≤ R`, `0 < η_T`); `T / η_T = T 2^{20 n_T}`
  (`ycEta`, `zpow_neg`, `div_inv_eq_mul`, `zpow_natCast`) `≤ ⌈T⌉₊ 2^{20 n_T}` (`Nat.le_ceil`); then
  `Int.floor_le`, `Int.sub_one_lt_floor` and `push_cast`; `linarith` on the casts (`J_T = ⌈T⌉₊ 2^{20 n_T} + 1`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_nT_spec {T : ℝ} (hT : 0 < T) : T ≤ (2 : ℝ) ^ (ycNT T) := by
  have h1 : Real.logb 2 T ≤ (ycNT T : ℝ) := by
    unfold ycNT
    exact Nat.le_ceil _
  have h2 : (2 : ℝ) ^ (Real.logb 2 T) = T := Real.rpow_logb (by norm_num) (by norm_num) hT
  have h3 : (2 : ℝ) ^ (Real.logb 2 T) ≤ (2 : ℝ) ^ ((ycNT T : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast, h2] at h3
  exact h3

theorem yc_nT_le {T : ℝ} (hT : 1 ≤ T) : (ycNT T : ℝ) ≤ 2 * Real.log T + 1 := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hb : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT
  have hceil : (ycNT T : ℝ) < Real.logb 2 T + 1 := by
    unfold ycNT
    exact Nat.ceil_lt_add_one hb
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hdiv : Real.logb 2 T ≤ 2 * Real.log T := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hlogT (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)]
  linarith

theorem yc_nT_pos {T : ℝ} (hT : 2 ≤ T) : 1 ≤ ycNT T := by
  have hpos : 0 < Real.logb 2 T := Real.logb_pos (by norm_num) (by linarith)
  unfold ycNT
  exact Nat.ceil_pos.mpr hpos

theorem yc_eta_pos (T : ℝ) : 0 < ycEta T := by
  unfold ycEta
  positivity

theorem yc_eta_le_one (T : ℝ) : ycEta T ≤ 1 := by
  unfold ycEta
  apply zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2)
  omega

theorem yc_eta_mul_pow_le {T : ℝ} (hT : 0 < T) : ycEta T * T ^ 20 ≤ 1 := by
  have hspec := yc_nT_spec hT
  have hE : ycEta T = (((2 : ℝ) ^ ycNT T) ^ 20)⁻¹ := by
    unfold ycEta
    have e : -(20 * (ycNT T : ℤ)) = -((ycNT T * 20 : ℕ) : ℤ) := by push_cast; ring
    rw [e, zpow_neg, zpow_natCast, ← pow_mul]
  have hT20 : T ^ 20 ≤ ((2 : ℝ) ^ ycNT T) ^ 20 := pow_le_pow_left₀ hT.le hspec 20
  rw [hE, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hT20

theorem yc_eta_zpow (T : ℝ) : ycEta T = (2 : ℝ) ^ (-(20 * (ycNT T : ℤ))) := by
  rfl

theorem yc_floor_bound {T R t : ℝ} (hT : 0 < T) (hR : ycEta T ≤ R) (ht : |t| ≤ T) :
    -(ycJ T : ℤ) ≤ ⌊t / R⌋ ∧ ⌊t / R⌋ ≤ (ycJ T : ℤ) := by
  have hE : 0 < ycEta T := yc_eta_pos T
  have hR0 : 0 < R := lt_of_lt_of_le hE hR
  have hPpos : (0 : ℝ) < (2 : ℝ) ^ (20 * ycNT T) := by positivity
  have hEP : ycEta T * (2 : ℝ) ^ (20 * ycNT T) = 1 := by
    have h1 : ycEta T = ((2 : ℝ) ^ (20 * ycNT T))⁻¹ := by
      unfold ycEta
      have e : -(20 * (ycNT T : ℤ)) = -((20 * ycNT T : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_neg, zpow_natCast]
    rw [h1, inv_mul_cancel₀ hPpos.ne']
  have hT1 : T * (ycEta T * (2 : ℝ) ^ (20 * ycNT T)) = T := by rw [hEP, mul_one]
  have hbound : |t / R| ≤ T * (2 : ℝ) ^ (20 * ycNT T) := by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    have hTP : 0 ≤ T * (2 : ℝ) ^ (20 * ycNT T) := by positivity
    nlinarith [mul_nonneg hTP (sub_nonneg.2 hR), hT1]
  have hM : |t / R| ≤ (⌈T⌉₊ : ℝ) * (2 : ℝ) ^ (20 * ycNT T) :=
    hbound.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil T) (by positivity))
  have hJ : ((ycJ T : ℕ) : ℝ) = (⌈T⌉₊ : ℝ) * (2 : ℝ) ^ (20 * ycNT T) + 1 := by
    unfold ycJ
    push_cast
    ring
  have hx := abs_le.mp hM
  have hfl1 : (⌊t / R⌋ : ℝ) ≤ t / R := Int.floor_le _
  have hfl2 : t / R < (⌊t / R⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have h : ((-(ycJ T : ℤ) : ℤ) : ℝ) ≤ ((⌊t / R⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [hx.1, hJ]
    exact_mod_cast h
  · have h : ((⌊t / R⌋ : ℤ) : ℝ) ≤ ((ycJ T : ℤ) : ℝ) := by
      push_cast
      linarith [hx.2, hJ]
    exact_mod_cast h

end GwExponent.Algebra
