-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuUniform`: uniform sampling satisfies the sampling hypotheses of the upper bound

The upper bound needs only `|tⱼ| ≤ T/2` and `B T ≤ 2n`. For the centred uniform grid
`tⱼ = (j + 1/2)/B - T/2`, `j < n = ⌊B T⌋₊`, both hold as soon as `B T ≥ 2` (in particular for the sampling rates
`B ≳ T²` of the lower bound, part Yt).

Statement.
* `yu_uniform_times`.

Proof plan.
* `n = ⌊BT⌋₊ ≤ BT` (`Nat.floor_le`, `BT ≥ 0`) and `BT < n + 1` (`Nat.lt_floor_add_one`), so `n ≥ BT - 1 ≥ BT/2`.
* For `j < n`: `0 < (j + 1/2)/B` and `(j + 1/2) ≤ n - 1/2 ≤ BT - 1/2 < BT`, so `(j+1/2)/B < T`
  (`div_lt_iff₀`, `Nat.cast_lt`, `Nat.lt_iff_add_one_le`); `abs_le`, `linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yu_uniform_times {B T : ℝ} (hB : 0 < B) (hBT : 2 ≤ B * T) :
    (∀ j : Fin ⌊B * T⌋₊, |(((j : ℕ) : ℝ) + 1 / 2) / B - T / 2| ≤ T / 2) ∧
      B * T ≤ 2 * (⌊B * T⌋₊ : ℝ) := by
  have hBT0 : 0 ≤ B * T := by linarith
  have hfl : ((⌊B * T⌋₊ : ℕ) : ℝ) ≤ B * T := Nat.floor_le hBT0
  have hlt : B * T < ((⌊B * T⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨fun j => ?_, by linarith⟩
  have hj : (j : ℕ) + 1 ≤ ⌊B * T⌋₊ := j.isLt
  have hj' : ((j : ℕ) : ℝ) + 1 ≤ ((⌊B * T⌋₊ : ℕ) : ℝ) := by exact_mod_cast hj
  have hx0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 / 2 := by positivity
  have hxBT : ((j : ℕ) : ℝ) + 1 / 2 < B * T := by linarith
  have hxTB : ((j : ℕ) : ℝ) + 1 / 2 < T * B := by rw [mul_comm T B]; linarith
  have hq : (((j : ℕ) : ℝ) + 1 / 2) / B < T := (div_lt_iff₀ hB).mpr hxTB
  have hq0 : 0 ≤ (((j : ℕ) : ℝ) + 1 / 2) / B := div_nonneg hx0 hB.le
  rw [abs_le]
  constructor <;> linarith

end GwExponent.Algebra
