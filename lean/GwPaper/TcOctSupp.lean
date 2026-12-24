-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcOctAbs

/-!
# TcOctSupp: `toSupp` is the support function bound of `truncOct` (package of sub-part Tc, group Ct)

Statements:
* `tc_toSupp_nonneg`: `0 ≤ toSupp g`;
* `tc_sorted_bound`: for `a₀ ≥ a₁ ≥ a₂ ≥ 0`, `y ∈ [0,1]³` with `y₀ + y₁ + y₂ ≤ 3/2`:
  `a₀ y₀ + a₁ y₁ + a₂ y₂ ≤ a₀ + a₁/2`;
* `tc_truncOct_support_aux` (restated as `tc_truncOct_support` in `TcMain`): `|Σ g_i x_i| ≤ toSupp g` on `truncOct`
  (the maximum of a linear function over `truncOct` is attained at the vertices, the permutations of `(0, ±1/2, ±1)`:
  `max_{i ≠ j} (|g_i| + |g_j|/2)`, `planner_shapes._stage_box_count`'s `h(g) = |g|_(1) + 0.5 |g|_(2)`).

Proof plans.
* `tc_toSupp_nonneg` (2-4 lines): `unfold toSupp`; `le_max_of_le_left`/`le_max_of_le_left`… down to
  `|g 0| + |g 1| / 2 ≥ 0` (`positivity`).
* `tc_sorted_bound` (3-6 lines): the identity
  `a₀ + a₁/2 - Σ a_i y_i = (a₀ - a₁)(1 - y₀) + a₁ (3/2 - y₀ - y₁ - y₂) + (a₁ - a₂) y₂`; so
  `nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 hy0), mul_nonneg ha1 (sub_nonneg.2 hsum),
  mul_nonneg (sub_nonneg.2 h12) hy2']`.
* `tc_truncOct_support_aux` (40-90 lines):
  1. `|Σ g_i x_i| ≤ Σ |g_i| |x_i|` (`Finset.abs_sum_le_sum_abs`, `abs_mul`; `Fin.sum_univ_three`).
  2. With `y_i = |x_i| ∈ [0, 1]` (`hx.1 i`, `abs_nonneg`) and `y₀ + y₁ + y₂ ≤ 3/2` (`tc_truncOct_l1`), put
     `a_i = |g_i|`. Case split on the order of `a₀, a₁, a₂` (`le_total` three times: six orders; in each apply
     `tc_sorted_bound` to the sorted triple (permute `y` the same way) and bound `a_(1) + a_(2)/2 ≤ toSupp g`
     by the matching `le_max_*` chain after `unfold toSupp`).
-/

namespace GwPaper.Ct

theorem tc_toSupp_nonneg (g : Fin 3 → ℝ) : 0 ≤ toSupp g := by
  unfold toSupp
  apply le_max_of_le_left
  apply le_max_of_le_left
  apply le_max_of_le_left
  positivity

theorem tc_sorted_bound (a0 a1 a2 y0 y1 y2 : ℝ) (h01 : a1 ≤ a0) (h12 : a2 ≤ a1) (ha2 : 0 ≤ a2)
    (hy0 : y0 ≤ 1) (hy0' : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hsum : y0 + y1 + y2 ≤ 3 / 2) :
    a0 * y0 + a1 * y1 + a2 * y2 ≤ a0 + a1 / 2 := by
  have ha1 : 0 ≤ a1 := le_trans ha2 h12
  have hs : 0 ≤ 3 / 2 - (y0 + y1 + y2) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 hy0), mul_nonneg ha1 hs,
    mul_nonneg (sub_nonneg.2 h12) hy2]

/-- Six-order case split: the weighted sum is bounded by the largest `a_i + a_j / 2` (`i ≠ j`). -/
theorem tc_octsupp_key (a0 a1 a2 y0 y1 y2 : ℝ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy0' : y0 ≤ 1) (hy1' : y1 ≤ 1) (hy2' : y2 ≤ 1)
    (hsum : y0 + y1 + y2 ≤ 3 / 2) :
    a0 * y0 + a1 * y1 + a2 * y2 ≤
      max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
        (max (a2 + a0 / 2) (a2 + a1 / 2)) := by
  have hA : a0 + a1 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  have hB : a0 + a2 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  have hC : a1 + a0 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  have hD : a1 + a2 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  have hE : a2 + a0 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  have hF : a2 + a1 / 2 ≤ max (max (max (a0 + a1 / 2) (a0 + a2 / 2)) (max (a1 + a0 / 2) (a1 + a2 / 2)))
      (max (a2 + a0 / 2) (a2 + a1 / 2)) := by simp [le_max_iff]
  rcases le_total a0 a1 with h01 | h01 <;> rcases le_total a1 a2 with h12 | h12 <;>
    rcases le_total a0 a2 with h02 | h02 <;>
    first
    | linarith [tc_sorted_bound a0 a1 a2 y0 y1 y2 (by linarith) (by linarith) (by linarith) hy0' hy0 hy1 hy2
        (by linarith)]
    | linarith [tc_sorted_bound a0 a2 a1 y0 y2 y1 (by linarith) (by linarith) (by linarith) hy0' hy0 hy2 hy1
        (by linarith)]
    | linarith [tc_sorted_bound a1 a0 a2 y1 y0 y2 (by linarith) (by linarith) (by linarith) hy1' hy1 hy0 hy2
        (by linarith)]
    | linarith [tc_sorted_bound a1 a2 a0 y1 y2 y0 (by linarith) (by linarith) (by linarith) hy1' hy1 hy2 hy0
        (by linarith)]
    | linarith [tc_sorted_bound a2 a0 a1 y2 y0 y1 (by linarith) (by linarith) (by linarith) hy2' hy2 hy0 hy1
        (by linarith)]
    | linarith [tc_sorted_bound a2 a1 a0 y2 y1 y0 (by linarith) (by linarith) (by linarith) hy2' hy2 hy1 hy0
        (by linarith)]

theorem tc_truncOct_support_aux (g x : Fin 3 → ℝ) (hx : x ∈ truncOct) : |∑ i, g i * x i| ≤ toSupp g := by
  have hl1 := tc_truncOct_l1 x hx
  have hb : ∀ i, |x i| ≤ 1 := by
    obtain ⟨h, -⟩ := hx
    exact h
  have hk := tc_octsupp_key (|g 0|) (|g 1|) (|g 2|) (|x 0|) (|x 1|) (|x 2|) (abs_nonneg _)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb 0) (hb 1) (hb 2) hl1
  have hS : |∑ i, g i * x i| ≤ |g 0| * |x 0| + |g 1| * |x 1| + |g 2| * |x 2| := by
    rw [Fin.sum_univ_three]
    calc |g 0 * x 0 + g 1 * x 1 + g 2 * x 2| ≤ |g 0 * x 0| + |g 1 * x 1| + |g 2 * x 2| :=
          abs_add_three _ _ _
      _ = |g 0| * |x 0| + |g 1| * |x 1| + |g 2| * |x 2| := by simp only [abs_mul]
  unfold toSupp
  exact le_trans hS hk

end GwPaper.Ct
