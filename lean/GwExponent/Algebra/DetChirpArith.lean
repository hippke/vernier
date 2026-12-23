-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs

/-!
# Arithmetic of the chirp threshold `t = √(2 log(4 m⁶))` (package `DetChirpArith`)

* `tScan_nonneg`, `tScan_sq`: `t ≥ 0`, `t² = 2 log(4 m⁶)` for `m ≥ 1`.
* `tScan_null`: `m⁶ e^{-t²/2} = 1/4`.
* `tScan_planted`: if `0 ≤ h` and `8 log(4 m⁶) ≤ h²` then `t ≤ h` and `e^{-(h - t)²/2} ≤ 1/4`.
Checked numerically: `det_numerics/out_test_det.txt` ("tScan" lines; `(√(2A) + √(2 log 4))² ≤ 8A`, equality at `m = 1`).

Proof plan. Put `A = log(4 m⁶)`; `4 m⁶ ≥ 4` so `A ≥ log 4 > 0` (`Real.log_le_log`, `Real.log_pos`).
* `tScan_sq`: `Real.sq_sqrt` (`2A ≥ 0`).
* `tScan_null`: `exp(-t²/2) = exp(-A) = (4 m⁶)⁻¹` (`Real.exp_neg`, `Real.exp_log`, positivity); `m⁶ · (4 m⁶)⁻¹ = 1/4`
  (`field_simp`).
* `tScan_planted`: `h = √(h²) ≥ √(8A) = 2 √(2A) = 2t` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`,
  `Real.sqrt_mul_self`-style: `√(8A) = √4 · √(2A)`, `Real.sqrt_mul`). So `h - t ≥ t ≥ 0` and `(h - t)² ≥ t² = 2A ≥ 2 log 4`
  (`pow_le_pow_left₀`). Then `exp(-(h-t)²/2) ≤ exp(-log 4) = 1/4` (`Real.exp_le_exp`, `Real.exp_neg`, `Real.exp_log`).
-/

namespace GwExponent.Algebra

theorem tScan_nonneg (m : ℕ) : 0 ≤ tScan m := by
  unfold tScan
  exact Real.sqrt_nonneg _

theorem tScan_sq (m : ℕ) (hm : 1 ≤ m) : tScan m ^ 2 = 2 * Real.log (4 * (m : ℝ) ^ 6) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
  have hA : 0 ≤ Real.log (4 * (m : ℝ) ^ 6) := Real.log_nonneg (by linarith)
  unfold tScan
  exact Real.sq_sqrt (by linarith)

theorem tScan_null (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ 6 * Real.exp (-tScan m ^ 2 / 2) = 1 / 4 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpos : (0 : ℝ) < 4 * (m : ℝ) ^ 6 := mul_pos (by norm_num) (pow_pos hm0 6)
  rw [tScan_sq m hm]
  have hexp : -(2 * Real.log (4 * (m : ℝ) ^ 6)) / 2 = -Real.log (4 * (m : ℝ) ^ 6) := by ring
  rw [hexp, Real.exp_neg, Real.exp_log hpos]
  field_simp

theorem tScan_planted (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh0 : 0 ≤ h)
    (hlow : 8 * Real.log (4 * (m : ℝ) ^ 6) ≤ h ^ 2) :
    tScan m ≤ h ∧ Real.exp (-(h - tScan m) ^ 2 / 2) ≤ 1 / 4 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
  have hlog4 : Real.log 4 ≤ Real.log (4 * (m : ℝ) ^ 6) :=
    Real.log_le_log (by norm_num) (by linarith)
  have ht0 : 0 ≤ tScan m := tScan_nonneg m
  have ht2 : tScan m ^ 2 = 2 * Real.log (4 * (m : ℝ) ^ 6) := tScan_sq m hm
  -- `2t ≤ h` from `(2t)² = 8 log(4 m⁶) ≤ h²` and `h ≥ 0`
  have h2t : 2 * tScan m ≤ h := by nlinarith
  refine ⟨by linarith, ?_⟩
  -- `h - t ≥ t ≥ 0`, so `(h - t)² ≥ t² = 2 log(4 m⁶) ≥ 2 log 4`
  have hsq : tScan m ^ 2 ≤ (h - tScan m) ^ 2 := by
    apply pow_le_pow_left₀ ht0
    linarith
  have hkey : Real.log 4 ≤ (h - tScan m) ^ 2 / 2 := by
    linarith
  have hfin : Real.exp (-(h - tScan m) ^ 2 / 2) ≤ Real.exp (-Real.log 4) :=
    Real.exp_le_exp.mpr (by linarith)
  have h14 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h14] at hfin
  exact hfin

end GwExponent.Algebra
