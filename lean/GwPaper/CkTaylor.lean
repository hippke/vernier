-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CkTaylor: scalar Taylor inequalities (port of GwU6 `ReachGain.lean`: `cos_ge`, `mul_sin_ge`)

Source: `GwU6.ReachGain` (an earlier formalisation, not in this repository; proved there; port line by line).

## Plan
* `ck_cos_ge`: `Real.one_sub_sq_div_two_le_cos` (Mathlib name `Real.one_sub_sq_div_two_le_cos` / `Real.cos_bound`).
* `ck_sin_ge`: for `x ≥ 0`, `x - x³/6 ≤ sin x` (`Real.sin_ge_sub_cube_div_six`-type lemma or from `Real.sin_bound`), and
  for `x ≤ 0` by oddness; then `y sin(τy) ≥ y(τy - (τy)³/6)` when `y ≥ 0`, and the same for `y ≤ 0` (`y sin(τy)` is even in `y`).
* `ck_sin_sq_le`: `Real.abs_sin_le_abs` (`|sin x| ≤ |x|`), `sq_le_sq'`.
Expected 40-90 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- `x - x³/6 ≤ sin x` for `x ≥ 0` (port of GwU6 `sin_ge_sub_cube`). -/
private theorem ck_sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun y => Real.sin y - y + y ^ 3 / 6
  have hd : ∀ y, HasDerivAt f (Real.cos y - 1 + y ^ 2 / 2) y := by
    intro y
    have h : HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6)
        (Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6) y :=
      ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
    have e : Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6 = Real.cos y - 1 + y ^ 2 / 2 := by
      norm_num; ring
    rw [e] at h
    exact h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f, Real.sin_zero] at h
  linarith

/-- `x² - x⁴/6 ≤ x sin x` for all real `x` (port of GwU6 `sq_sub_le_mul_sin`). -/
private theorem ck_sq_sub_le_mul_sin (x : ℝ) : x ^ 2 - x ^ 4 / 6 ≤ x * Real.sin x := by
  rcases le_total 0 x with hx | hx
  · have h := ck_sin_ge_sub_cube hx
    nlinarith [mul_le_mul_of_nonneg_left h hx]
  · have hy : 0 ≤ -x := by linarith
    have h := ck_sin_ge_sub_cube hy
    rw [Real.sin_neg] at h
    nlinarith [mul_le_mul_of_nonneg_left h hy]

theorem ck_cos_ge (y : ℝ) : 1 - y ^ 2 / 2 ≤ Real.cos y := by
  exact Real.one_sub_sq_div_two_le_cos

theorem ck_mul_sin_ge {τ : ℝ} (hτ : 0 ≤ τ) (y : ℝ) : τ * y ^ 2 - τ ^ 3 * y ^ 4 / 6 ≤ y * Real.sin (τ * y) := by
  rcases hτ.lt_or_eq with hpos | hzero
  · have h := ck_sq_sub_le_mul_sin (τ * y)
    have h' : τ * (τ * y ^ 2 - τ ^ 3 * y ^ 4 / 6) ≤ τ * (y * Real.sin (τ * y)) := by
      have e1 : τ * (τ * y ^ 2 - τ ^ 3 * y ^ 4 / 6) = (τ * y) ^ 2 - (τ * y) ^ 4 / 6 := by ring
      have e2 : τ * (y * Real.sin (τ * y)) = τ * y * Real.sin (τ * y) := by ring
      rw [e1, e2]; exact h
    exact le_of_mul_le_mul_left h' hpos
  · subst hzero; simp

theorem ck_sin_sq_le (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  exact Real.sin_sq_le_sq

end GwPaper.Cr
