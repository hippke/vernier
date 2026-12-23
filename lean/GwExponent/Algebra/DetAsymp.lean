-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs

/-!
# The amplitude window of the scan statistic at `h = (log n)^a`, `a > 1/2` (package `DetAsymp`)

For `a > 1/2` there is `N0` with, for all `m ≥ N0`: `1 ≤ m`, `0 ≤ h`, `8 log(4 m⁶) ≤ h² ≤ m³`, `h = hPow a m = L^a`,
`L = log(m³)`.
Numerically (`det_numerics/out_test_det.txt`): the lower condition `L^{2a} ≥ 16 L + 8 log 4` starts at `L ≈ 16.7`
for `a = 1`, `L ≈ 258` for `a = 3/4`, `L ≈ 1.1·10¹²` for `a = 0.55` (finite for every `a > 1/2`, astronomically large
near `1/2`); the upper condition `L^{2a} ≤ e^L` is eventually true.

Proof plan. Put `L = log((m:ℝ)³)`, `s = 2a > 1`.
* `L → ∞` as `m → ∞`: `Real.tendsto_log_atTop.comp ((tendsto_pow_atTop (3 ≠ 0)).comp tendsto_natCast_atTop_atTop)`
  (as in `TreeParams`, line ~124), so it suffices to find `L₀` with the claims for `L ≥ L₀` (`Filter.eventually_atTop`,
  `Filter.Tendsto.eventually_ge_atTop`), and `m ≥ 1`.
* `0 ≤ h`: `Real.rpow_nonneg` (`L ≥ 0` once `L ≥ 1`).
* `h² = L^s`: `← Real.rpow_natCast`, `← Real.rpow_mul` (`L ≥ 0`), `a * 2 = s`.
* `8 log(4m⁶) = 8 log 4 + 16 L`: `4 m⁶ = 4 · (m³)²`, `Real.log_mul`, `Real.log_pow`.
  For `L ≥ L₁ = max 1 ((16 + 8 log 4)^(1/(s-1)))`: `L^(s-1) ≥ 16 + 8 log 4` (`Real.rpow_le_rpow`,
  `Real.rpow_inv_rpow`-type identity `((C)^(1/(s-1)))^(s-1) = C`), so `L^s = L · L^(s-1) ≥ (16 + 8 log 4) L ≥ 16 L + 8 log 4`
  (`Real.rpow_add`, `Real.rpow_one`, `L ≥ 1`).
* `L^s ≤ m³ = exp L` (`Real.exp_log`, `m³ > 0`): `(isLittleO_rpow_exp_pos_mul_atTop s one_pos).bound one_pos`
  gives eventually `‖L^s‖ ≤ 1 · ‖exp(1 · L)‖`; drop norms (`Real.norm_eq_abs`, `abs_of_nonneg`).
-/

namespace GwExponent.Algebra

/-- Real-variable window: for `s > 1`, eventually in `L` we have `1 ≤ L`, the lower bound
`16 L + 8 log 4 ≤ L^s`, and the upper bound `L^s ≤ exp L`. -/
private lemma detAsymp_window_L {s : ℝ} (hs : 1 < s) :
    ∀ᶠ L in Filter.atTop,
      1 ≤ L ∧ 16 * L + 8 * Real.log 4 ≤ L ^ s ∧ L ^ s ≤ Real.exp L := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC0 : 0 < 16 + 8 * Real.log 4 := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hupper := (isLittleO_rpow_exp_pos_mul_atTop s one_pos).bound one_pos
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((16 + 8 * Real.log 4) ^ (1 / (s - 1)))),
    hupper] with L hL hU
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hCL : (16 + 8 * Real.log 4) ^ (1 / (s - 1)) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hpow : 16 + 8 * Real.log 4 ≤ L ^ (s - 1) := by
    have h1 : ((16 + 8 * Real.log 4) ^ (1 / (s - 1))) ^ (s - 1) ≤ L ^ (s - 1) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC0.le _) hCL hs1.le
    rwa [← Real.rpow_mul hC0.le, one_div_mul_cancel hs1.ne', Real.rpow_one] at h1
  have hsplit : L ^ s = L * L ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring]
    rw [Real.rpow_add hL0, Real.rpow_one]
  refine ⟨hL1, ?_, ?_⟩
  · have hmul : L * (16 + 8 * Real.log 4) ≤ L * L ^ (s - 1) :=
      mul_le_mul_of_nonneg_left hpow hL0.le
    have hk : 0 ≤ Real.log 4 * (L - 1) := mul_nonneg hlog4 (by linarith)
    rw [hsplit]
    nlinarith
  · have hLs : 0 ≤ L ^ s := Real.rpow_nonneg hL0.le s
    have hexp : 0 ≤ Real.exp L := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hLs] at hU
    simp only [one_mul] at hU
    rw [Real.norm_of_nonneg hexp] at hU
    exact hU

/-- Amplitude window of the scan statistic: for `a > 1/2`, eventually in `m` the bounds
`1 ≤ m`, `0 ≤ h`, `8 log(4 m⁶) ≤ h²` and `h² ≤ m³` hold, where `h = hPow a m = L^a`, `L = log(m³)`. -/
theorem hPow_window {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      1 ≤ m ∧ 0 ≤ hPow a m ∧ 8 * Real.log (4 * (m : ℝ) ^ 6) ≤ hPow a m ^ 2 ∧
        hPow a m ^ 2 ≤ (m : ℝ) ^ 3 := by
  have hs : 1 < 2 * a := by linarith
  have hLt : Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hLt.eventually (detAsymp_window_L hs))
  refine ⟨max N1 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨hL1, hlow, hup⟩ := hN1 m hmN1
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hhPow : hPow a m = Real.log ((m : ℝ) ^ 3) ^ a := rfl
  have hsq : hPow a m ^ 2 = Real.log ((m : ℝ) ^ 3) ^ (2 * a) := by
    rw [hhPow, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  have hlog6 : 8 * Real.log (4 * (m : ℝ) ^ 6) = 8 * Real.log 4 + 16 * Real.log ((m : ℝ) ^ 3) := by
    have h6 : (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ 2 := by ring
    rw [h6, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hexp : Real.exp (Real.log ((m : ℝ) ^ 3)) = (m : ℝ) ^ 3 := Real.exp_log hm3
  refine ⟨hm1, ?_, ?_, ?_⟩
  · rw [hhPow]
    exact Real.rpow_nonneg hL0 a
  · rw [hsq, hlog6]
    linarith
  · rw [hsq]
    calc Real.log ((m : ℝ) ^ 3) ^ (2 * a) ≤ Real.exp (Real.log ((m : ℝ) ^ 3)) := hup
      _ = (m : ℝ) ^ 3 := hexp

end GwExponent.Algebra
