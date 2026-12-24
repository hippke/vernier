-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: elementary properties of the Euclidean distance `dist3` on `ℝ³`

Statements: `dist3` is non-negative and symmetric, satisfies the triangle inequality, dominates every coordinate
difference, is at most `√3 r` when every coordinate difference is at most `r`, and distinct lattice points scaled by
`a > 0` are at distance at least `a`.

Source: model of `PhDefs` (the physical-limits notes sect. 2.2: storage at bounded density in 3-D).

Proof plan (~120 lines):
* `dist3_nonneg`: `Real.sqrt_nonneg`. `dist3_self`: `simp [dist3]` (`sub_self`, `Real.sqrt_zero`).
* `dist3_comm`: unfold, `congr 1`, `ring` (each square `(x-y)^2 = (y-x)^2`).
* `dist3_triangle`: transfer to `EuclideanSpace ℝ (Fin 3)`: let `e p := !₂[p.1, p.2.1, p.2.2]`
  (`WithLp.equiv`/`EuclideanSpace` notation `!₂[...]`); show `dist3 p q = ‖e p - e q‖` with `EuclideanSpace.norm_eq`,
  `Fin.sum_univ_three`, `Real.norm_eq_abs`, `sq_abs`; then `norm_sub_le` after writing `e p - e r = (e p - e q) + (e q - e r)`
  (`norm_add_le`). Alternative without `EuclideanSpace`: Minkowski by squaring both sides
  (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`, Cauchy-Schwarz `inner_mul_le_norm_mul_norm` in 3 coordinates by `nlinarith`).
* `abs_sub_le_dist3`: `Real.le_sqrt` / `Real.abs_le_sqrt` with `sq_abs` and the other squares non-negative.
* `dist3_le_of_abs_le`: `Real.sqrt_le_sqrt` of `≤ 3 r²` (`sq_le_sq'` from `abs_le`), then
  `Real.sqrt_mul_self`/`Real.sqrt_mul` to get `√3 * r` (note `0 ≤ r` follows from `|·| ≤ r`).
* `dist3_embedZ_ge`: `u ≠ v` gives a coordinate with integer difference `≠ 0`, hence `|·| ≥ 1` (`Int.one_le_abs`), cast to
  `ℝ` (`Int.cast_abs`, `Int.cast_sub`), multiply by `a`, and use `abs_sub_le_dist3` (`embedZ` coordinates differ by
  `a * (u_i - v_i)`, `abs_mul`).
-/

noncomputable section

namespace GwPaper.Ph

/-- Minkowski inequality in three coordinates, written with square roots (the form of `dist3`). -/
private lemma ph3_minkowski (a1 a2 a3 b1 b2 b3 : ℝ) :
    Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2)
      ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have hA0 : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
  have hB0 : 0 ≤ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by positivity
  have hS : Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ^ 2 = a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := Real.sq_sqrt hA0
  have hT : Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := Real.sq_sqrt hB0
  have hS0 : 0 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := Real.sqrt_nonneg _
  have hT0 : 0 ≤ Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := Real.sqrt_nonneg _
  set S := Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) with hSdef
  set T := Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) with hTdef
  have hCS : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]
  have h1 : (S * T) ^ 2 = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [mul_pow, hS, hT]
  have h2 : 0 ≤ S * T := mul_nonneg hS0 hT0
  have hST : a1 * b1 + a2 * b2 + a3 * b3 ≤ S * T := by
    by_contra hneg
    push_neg at hneg
    nlinarith [hneg, h2, hCS, h1]
  calc Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2)
      ≤ Real.sqrt ((S + T) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hS, hT, hST])
    _ = S + T := Real.sqrt_sq (add_nonneg hS0 hT0)

theorem dist3_nonneg (p q : P3) : 0 ≤ dist3 p q := by
  unfold dist3
  exact Real.sqrt_nonneg _

theorem dist3_self (p : P3) : dist3 p p = 0 := by
  simp [dist3]

theorem dist3_comm (p q : P3) : dist3 p q = dist3 q p := by
  unfold dist3
  congr 1
  ring

theorem dist3_triangle (p q r : P3) : dist3 p r ≤ dist3 p q + dist3 q r := by
  have e : (p.1 - r.1) ^ 2 + (p.2.1 - r.2.1) ^ 2 + (p.2.2 - r.2.2) ^ 2
      = ((p.1 - q.1) + (q.1 - r.1)) ^ 2 + ((p.2.1 - q.2.1) + (q.2.1 - r.2.1)) ^ 2
        + ((p.2.2 - q.2.2) + (q.2.2 - r.2.2)) ^ 2 := by
    ring
  unfold dist3
  rw [e]
  exact ph3_minkowski _ _ _ _ _ _

theorem abs_sub_le_dist3 (p q : P3) :
    |p.1 - q.1| ≤ dist3 p q ∧ |p.2.1 - q.2.1| ≤ dist3 p q ∧ |p.2.2 - q.2.2| ≤ dist3 p q := by
  unfold dist3
  refine ⟨?_, ?_, ?_⟩
  · apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (p.2.1 - q.2.1), sq_nonneg (p.2.2 - q.2.2)]
  · apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.2 - q.2.2)]
  · apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1)]

theorem dist3_le_of_abs_le (p q : P3) (r : ℝ) (h1 : |p.1 - q.1| ≤ r) (h2 : |p.2.1 - q.2.1| ≤ r)
    (h3 : |p.2.2 - q.2.2| ≤ r) : dist3 p q ≤ Real.sqrt 3 * r := by
  have hr : 0 ≤ r := le_trans (abs_nonneg _) h1
  have hsq : ∀ x : ℝ, |x| ≤ r → x ^ 2 ≤ r ^ 2 := by
    intro x hx
    have := sq_abs x
    nlinarith [abs_nonneg x]
  unfold dist3
  calc Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)
      ≤ Real.sqrt (3 * r ^ 2) := Real.sqrt_le_sqrt (by linarith [hsq _ h1, hsq _ h2, hsq _ h3])
    _ = Real.sqrt 3 * r := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (r ^ 2), Real.sqrt_sq hr]

/-- One coordinate of two distinct scaled integer points differs by at least `a`. -/
private lemma ph_abs_scaled_ge (a : ℝ) (ha : 0 < a) (x y : ℤ) (h : x ≠ y) :
    a ≤ |a * (x : ℝ) - a * (y : ℝ)| := by
  have hi : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := Int.cast_le.mpr hi
  push_cast at hcast
  have hr : (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := hcast
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  nlinarith

theorem dist3_embedZ_ge (a : ℝ) (ha : 0 < a) (u v : Z3) (huv : u ≠ v) :
    a ≤ dist3 (embedZ a u) (embedZ a v) := by
  have hcoord : u.1 ≠ v.1 ∨ u.2.1 ≠ v.2.1 ∨ u.2.2 ≠ v.2.2 := by
    by_contra hc
    push_neg at hc
    exact huv (Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2))
  rcases hcoord with h | h | h
  · exact le_trans (ph_abs_scaled_ge a ha _ _ h) (abs_sub_le_dist3 (embedZ a u) (embedZ a v)).1
  · exact le_trans (ph_abs_scaled_ge a ha _ _ h) (abs_sub_le_dist3 (embedZ a u) (embedZ a v)).2.1
  · exact le_trans (ph_abs_scaled_ge a ha _ _ h) (abs_sub_le_dist3 (embedZ a u) (embedZ a v)).2.2

end GwPaper.Ph
