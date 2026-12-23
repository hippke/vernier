-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# The amplitude of the diagonal term (package `CCSAmp`)

For `a > 1/2`, `m ≥ 2`, `L = log(m³)`, `H = hPow a m ^ 2 = L^(2a)` and `1 ≤ D ≤ L` with `4L ≤ (2a-1) log L · D`:

  `(m³)^4 ≤ (H / D)^D`.

Source: CCSPREAD Cor 4, "Amplitude" (`ln A = D ln(H/D) ≥ D (2a-1) ln L ≥ 4L = 4 ln n`).

Proof plan.
* `L > 0` (`Real.log_pos`, `m³ ≥ 8 > 1`). `hPow a m ^ 2 = L^(2a)` (`hPow`, `← Real.rpow_natCast`,
  `← Real.rpow_mul` with `L ≥ 0`).
* `H / D ≥ L^(2a) / L = L^(2a-1) > 0` (`div_le_div_of_nonneg_left`, `Real.rpow_sub_one`, `Real.rpow_pos_of_pos`).
* `log((H/D)^D) = D log(H/D) ≥ D log(L^(2a-1)) = D (2a-1) log L ≥ 4L = log((m³)^4)` (`Real.log_pow`,
  `Real.log_le_log`, `Real.log_rpow`). Conclude by `Real.log_le_log_iff` (both sides positive) or
  `Real.exp_log` + `Real.exp_le_exp`.
-/

open Finset

namespace GwExponent.Algebra

theorem amp_bound {a : ℝ} (ha : 1 / 2 < a) {m D : ℕ} (hm : 2 ≤ m) (hD : 1 ≤ D)
    (hDL : (D : ℝ) ≤ Real.log ((m : ℝ) ^ 3))
    (hDa : 4 * Real.log ((m : ℝ) ^ 3) ≤ (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) * D) :
    ((m : ℝ) ^ 3) ^ 4 ≤ (hPow a m ^ 2 / D) ^ D := by
  -- `L = log(m³)` and the positivity facts.
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h8 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by gcongr
  have hm3 : (1 : ℝ) < (m : ℝ) ^ 3 := by norm_num at h8; linarith
  have hm3pos : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hL : 0 < Real.log ((m : ℝ) ^ 3) := Real.log_pos hm3
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  -- `hPow a m ^ 2 = L ^ (2a)`.
  have hH : hPow a m ^ 2 = Real.log ((m : ℝ) ^ 3) ^ (2 * a) := by
    have h1 : hPow a m = Real.log ((m : ℝ) ^ 3) ^ a := rfl
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  -- `H / D ≥ H / L = L^(2a-1) > 0`.
  have hLa : Real.log ((m : ℝ) ^ 3) ^ (2 * a - 1) = Real.log ((m : ℝ) ^ 3) ^ (2 * a) / Real.log ((m : ℝ) ^ 3) :=
    Real.rpow_sub_one hL.ne' (2 * a)
  have hpos : 0 < Real.log ((m : ℝ) ^ 3) ^ (2 * a - 1) := Real.rpow_pos_of_pos hL _
  have hratio : Real.log ((m : ℝ) ^ 3) ^ (2 * a - 1) ≤ hPow a m ^ 2 / D := by
    rw [hH, hLa]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le _) hDpos hDL
  have hXpos : 0 < hPow a m ^ 2 / D := lt_of_lt_of_le hpos hratio
  -- Compare logarithms: `log((m³)⁴) = 4L` and `log((H/D)^D) = D log(H/D) ≥ D (2a-1) log L ≥ 4L`.
  rw [← Real.log_le_log_iff (pow_pos hm3pos 4) (pow_pos hXpos D)]
  have hlog : (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) ≤ Real.log (hPow a m ^ 2 / D) := by
    rw [← Real.log_rpow hL]
    exact Real.log_le_log hpos hratio
  rw [Real.log_pow ((m : ℝ) ^ 3) 4, Real.log_pow (hPow a m ^ 2 / D) D]
  calc ((4 : ℕ) : ℝ) * Real.log ((m : ℝ) ^ 3)
      = 4 * Real.log ((m : ℝ) ^ 3) := by norm_num
    _ ≤ (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) * D := hDa
    _ = (D : ℝ) * ((2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3))) := by ring
    _ ≤ (D : ℝ) * Real.log (hPow a m ^ 2 / D) := mul_le_mul_of_nonneg_left hlog hDpos.le

end GwExponent.Algebra
