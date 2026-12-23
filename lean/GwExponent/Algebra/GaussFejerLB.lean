-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Lower bound of the Fejér density on its central interval (package `GaussFejerLB`, GE L3)

Source: GE.md Thm 2.1 Step 2 and sect. 7 L3: for `|y| ≤ l/2`, `ψ_l(y) ≥ 4/(π² l)`.

Proof plan.
* `sinc_ge`: `Real.sinc` is even (`Real.sinc_neg`), `sinc 0 = 1 ≥ 2/π` (`Real.pi_gt_three`); for `0 < u ≤ π/2`,
  `Real.sinc_of_ne_zero`, `Real.mul_le_sin` gives `(2/π) u ≤ sin u`, divide by `u` (`le_div_iff₀`).
* `fejer_lb`: `u = π y / l`, `|u| ≤ π/2`; `sinc u ≥ 2/π ≥ 0` so `sinc u ² ≥ 4/π²` (`pow_le_pow_left₀`); multiply by `1/l`.
* `fejerDens_nonneg`: product of `1/l ≥ 0` and a square.
-/

namespace GwExponent.Algebra

/-- For `0 < x ≤ π/2`, `sinc x = sin x / x ≥ 2/π` (Jordan-type bound `(2/π) x ≤ sin x`). -/
private theorem sinc_ge_of_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc x := by
  rw [Real.sinc_of_ne_zero hx0.ne', le_div_iff₀ hx0]
  exact Real.mul_le_sin hx0.le hx1

theorem sinc_ge {u : ℝ} (hu : |u| ≤ Real.pi / 2) : 2 / Real.pi ≤ Real.sinc u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [Real.sinc_zero]
    have h2 : 2 / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    linarith
  · rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have h := sinc_ge_of_pos (x := -u) (by linarith) ((neg_le_abs u).trans hu)
      rwa [Real.sinc_neg] at h
    · exact sinc_ge_of_pos hpos ((le_abs_self u).trans hu)

/-- GE sect. 7, L3. -/
theorem fejer_lb {l y : ℝ} (hl : 0 < l) (hy : |y| ≤ l / 2) :
    4 / (Real.pi ^ 2 * l) ≤ fejerDens l y := by
  have hu : |Real.pi * y / l| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hl, div_le_iff₀ hl]
    have := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
    linarith
  have hs : 2 / Real.pi ≤ Real.sinc (Real.pi * y / l) := sinc_ge hu
  have hsq : (2 / Real.pi) ^ 2 ≤ Real.sinc (Real.pi * y / l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs 2
  have heq : 4 / (Real.pi ^ 2 * l) = (1 / l) * (2 / Real.pi) ^ 2 := by
    field_simp
    norm_num
  unfold fejerDens
  rw [heq]
  exact mul_le_mul_of_nonneg_left hsq (one_div_nonneg.mpr hl.le)

theorem fejerDens_nonneg {l : ℝ} (hl : 0 < l) (y : ℝ) : 0 ≤ fejerDens l y := by
  unfold fejerDens
  exact mul_nonneg (one_div_nonneg.mpr hl.le) (sq_nonneg _)

end GwExponent.Algebra
