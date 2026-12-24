-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the critical family `m = ⌈τ₀ D² log D⌉₊`, `n = m³ = D^{6+o(1)}` (package)

For `τ₀, κ > 0` and every `ε > 0`, for all large `D`: `m ≥ 1`, `D⁶ ≤ n ≤ D^{6+ε}` and
`κ τ₀ log D ≤ hG² ≤ κ (τ₀ log D + 1)` with `hG = gwAmp m D κ = √κ √m/D` (polylogarithmic amplitude).

Proof plan. `τ₀ D² log D ≤ m < τ₀ D² log D + 1` (`Nat.le_ceil`, `Nat.ceil_lt_add_one`, nonnegativity for
`D ≥ 1`). Lower: `τ₀ log D ≥ 1` for `D ≥ exp(1/τ₀)`, so `m ≥ D²`, `m³ ≥ D⁶`. Upper: `m ≤ 2 τ₀ D² log D` for large
`D`, and `(2 τ₀ log D)³ ≤ D^ε` for large `D` (`Real.isLittleO_log_rpow_atTop` /
`tendsto_pow_log_div_mul_add_atTop`), so `m³ ≤ D^{6+ε}` (`Real.rpow_add`, `Real.rpow_natCast`).
`hG² = κ m/D²` (`Real.sq_sqrt`, `div_pow`), bounds from those on `m` and `1/D² ≤ 1`. Combine the `eventually`
statements with `Filter.eventually_atTop`, `Filter.Eventually.and`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_crit_asymp {τ₀ κ : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      1 ≤ critM τ₀ D ∧ D ^ 6 ≤ ((critM τ₀ D : ℝ) ^ 3) ∧ ((critM τ₀ D : ℝ) ^ 3) ≤ D ^ (6 + ε) ∧
        κ * τ₀ * Real.log D ≤ gwAmp (critM τ₀ D) D κ ^ 2 ∧
        gwAmp (critM τ₀ D) D κ ^ 2 ≤ κ * (τ₀ * Real.log D + 1) := by
  have hlit := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hε).def
    (show (0:ℝ) < 1 / (8 * τ₀ ^ 3) by positivity)
  have hev : ∀ᶠ D : ℝ in atTop, ‖Real.log D ^ (3:ℝ)‖ ≤ 1 / (8 * τ₀ ^ 3) * ‖D ^ ε‖ := hlit
  have hev2 := hev.and (eventually_ge_atTop (max 1 (Real.exp (1 / τ₀))))
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hev2
  refine ⟨max D₀ (max 1 (Real.exp (1 / τ₀))), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro D hD
  obtain ⟨hl, hD1⟩ := hD₀ D (le_trans (le_max_left _ _) hD)
  have hDm : max 1 (Real.exp (1 / τ₀)) ≤ D := le_trans (le_max_right _ _) hD
  have hD1' : 1 ≤ D := le_trans (le_max_left _ _) hDm
  have hDe : Real.exp (1 / τ₀) ≤ D := le_trans (le_max_right _ _) hDm
  have hDpos : 0 < D := by linarith
  have hlogge : 1 / τ₀ ≤ Real.log D := by
    rw [← Real.exp_le_exp, Real.exp_log hDpos]; exact hDe
  have hτlog : 1 ≤ τ₀ * Real.log D := by
    have := mul_le_mul_of_nonneg_left hlogge hτ.le
    rwa [mul_one_div_cancel hτ.ne'] at this
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD1'
  set x : ℝ := τ₀ * D ^ 2 * Real.log D with hx
  have hxD : D ^ 2 ≤ x := by
    have : D ^ 2 * 1 ≤ D ^ 2 * (τ₀ * Real.log D) :=
      mul_le_mul_of_nonneg_left hτlog (by positivity)
    rw [hx]; nlinarith
  have hD21 : 1 ≤ D ^ 2 := one_le_pow₀ hD1'
  have hx1 : 1 ≤ x := le_trans hD21 hxD
  have hm1 : x ≤ (critM τ₀ D : ℝ) := Nat.le_ceil x
  have hm2 : (critM τ₀ D : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmD : D ^ 2 ≤ (critM τ₀ D : ℝ) := le_trans hxD hm1
  have hmpos : 0 < (critM τ₀ D : ℝ) := by linarith
  have hmle : (critM τ₀ D : ℝ) ≤ 2 * x := by linarith
  have hA : 1 ≤ critM τ₀ D := by exact_mod_cast (by linarith : (1:ℝ) ≤ (critM τ₀ D : ℝ))
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · calc D ^ 6 = (D ^ 2) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hmD 3
  · have h3 : (critM τ₀ D : ℝ) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hmpos.le hmle 3
    have hl' : Real.log D ^ 3 ≤ 1 / (8 * τ₀ ^ 3) * D ^ ε := by
      have h1 : Real.log D ^ (3:ℝ) = Real.log D ^ 3 := by norm_cast
      rw [h1, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hDpos.le _)] at hl
      exact hl
    have hrp : D ^ (6 + ε) = D ^ 6 * D ^ ε := by
      rw [Real.rpow_add hDpos]; norm_cast
    rw [hrp]
    have : (2 * x) ^ 3 = 8 * τ₀ ^ 3 * Real.log D ^ 3 * D ^ 6 := by rw [hx]; ring
    have h4 : 8 * τ₀ ^ 3 * Real.log D ^ 3 ≤ D ^ ε := by
      have hp : 0 < 8 * τ₀ ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hl' hp.le
      calc 8 * τ₀ ^ 3 * Real.log D ^ 3 ≤ 8 * τ₀ ^ 3 * (1 / (8 * τ₀ ^ 3) * D ^ ε) := this
        _ = D ^ ε := by field_simp
    calc (critM τ₀ D : ℝ) ^ 3 ≤ (2 * x) ^ 3 := h3
      _ = (8 * τ₀ ^ 3 * Real.log D ^ 3) * D ^ 6 := by rw [this]
      _ ≤ D ^ ε * D ^ 6 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = D ^ 6 * D ^ ε := by ring
  · have hamp : gwAmp (critM τ₀ D) D κ ^ 2 = κ * (critM τ₀ D : ℝ) / D ^ 2 := by
      unfold gwAmp
      rw [div_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hmpos.le]
    rw [hamp, le_div_iff₀ (by positivity)]
    have : κ * τ₀ * Real.log D * D ^ 2 = κ * x := by rw [hx]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hm1 hκ.le
  · have hamp : gwAmp (critM τ₀ D) D κ ^ 2 = κ * (critM τ₀ D : ℝ) / D ^ 2 := by
      unfold gwAmp
      rw [div_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hmpos.le]
    rw [hamp, div_le_iff₀ (by positivity)]
    have hx2 : x + 1 ≤ (τ₀ * Real.log D + 1) * D ^ 2 := by rw [hx]; nlinarith
    calc κ * (critM τ₀ D : ℝ) ≤ κ * (x + 1) := mul_le_mul_of_nonneg_left hm2.le hκ.le
      _ ≤ κ * ((τ₀ * Real.log D + 1) * D ^ 2) := mul_le_mul_of_nonneg_left hx2 hκ.le
      _ = _ := by ring

end GwPaper.Yw
