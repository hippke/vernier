-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhCube
import GwPaper.PhDist3

/-!
# Ph: distances in the cube layout

Write `cubePlace a S i := embedZ a (cubePt (cubeSide S) i)` for `i : Fin S` (inline below). Statements:
* `cube_separated`: the `S` placed points are pairwise at distance `≥ a` (bounded density respected);
* `cube_dist_origin`: each is within `√3 a (S^{1/3} + 1)` of the origin;
* `cube_dist`: any two are within `√3 a (S^{1/3} + 1)` of each other.

Source: the physical-limits notes sect. 2.3 (round-trip delay `2√3 L / c` across a cube of side `L`).

Proof plan (~120 lines):
* `cube_separated`: `i ≠ j` (as `Fin S`, so `(i:ℕ) ≠ j`) gives `cubePt s i ≠ cubePt s j` (`cubePt_injective`), then
  `dist3_embedZ_ge`.
* `cube_dist_origin`: by `cubePt_bound` (with `i < S ≤ s^3`, `cubeSide_spec`) every coordinate of the placed point is in
  `[0, a (s-1)] ⊆ [0, a s]`, so each `|coord - 0| ≤ a s` (`abs_of_nonneg`, `mul_le_mul_of_nonneg_left`, cast
  `Int.cast_lt` -> `≤ s`); `dist3_le_of_abs_le` gives `≤ √3 (a s)`; then `cubeSide_le` and `mul_le_mul_of_nonneg_left`.
* `cube_dist`: same with `|x_i - y_i| ≤ a s` for `x_i, y_i ∈ [0, a s]` (`abs_sub_le_iff`, `linarith`).
-/

noncomputable section

namespace GwPaper.Ph

/-- One placed cube coordinate `a x` lies within `a s` of `0` when `0 ≤ x < s`. -/
private lemma ph_cube_coord_abs (a : ℝ) (ha : 0 ≤ a) (x : ℤ) (s : ℕ) (h0 : 0 ≤ x) (h1 : x < (s : ℤ)) :
    |a * (x : ℝ)| ≤ a * (s : ℝ) := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h0
  have hx1 : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1.le
  rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left hx1 ha

/-- Two placed cube coordinates `a x`, `a y` with `0 ≤ x, y < s` differ by at most `a s`. -/
private lemma ph_cube_diff_abs (a : ℝ) (ha : 0 ≤ a) (x y : ℤ) (s : ℕ)
    (hx0 : 0 ≤ x) (hx1 : x < (s : ℤ)) (hy0 : 0 ≤ y) (hy1 : y < (s : ℤ)) :
    |a * (x : ℝ) - a * (y : ℝ)| ≤ a * (s : ℝ) := by
  have hx0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hx1' : (x : ℝ) ≤ (s : ℝ) := by exact_mod_cast hx1.le
  have hy0' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy1' : (y : ℝ) ≤ (s : ℝ) := by exact_mod_cast hy1.le
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [abs_le]
  constructor <;> linarith

theorem cube_separated (P : Phys) (S : ℕ) :
    Separated P.a (fun i : Fin S => embedZ P.a (cubePt (cubeSide S) i)) := by
  intro i j hij
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hpt : cubePt (cubeSide S) (i : ℕ) ≠ cubePt (cubeSide S) (j : ℕ) :=
    fun h => hne (cubePt_injective _ h)
  exact dist3_embedZ_ge P.a P.ha _ _ hpt

theorem cube_dist_origin (P : Phys) (S : ℕ) (i : Fin S) :
    dist3 (embedZ P.a (cubePt (cubeSide S) i)) origin3 ≤
      Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
  have hi : (i : ℕ) < cubeSide S ^ 3 := lt_of_lt_of_le i.isLt (cubeSide_spec S)
  obtain ⟨hx, hy, hz⟩ := cubePt_bound (cubeSide S) (i : ℕ) hi
  have h1 : |(embedZ P.a (cubePt (cubeSide S) i)).1 - origin3.1| ≤ P.a * (cubeSide S : ℝ) := by
    show |P.a * (((cubePt (cubeSide S) i).1 : ℤ) : ℝ) - 0| ≤ _
    rw [sub_zero]
    exact ph_cube_coord_abs P.a P.ha.le _ _ hx.1 hx.2
  have h2 : |(embedZ P.a (cubePt (cubeSide S) i)).2.1 - origin3.2.1| ≤ P.a * (cubeSide S : ℝ) := by
    show |P.a * (((cubePt (cubeSide S) i).2.1 : ℤ) : ℝ) - 0| ≤ _
    rw [sub_zero]
    exact ph_cube_coord_abs P.a P.ha.le _ _ hy.1 hy.2
  have h3 : |(embedZ P.a (cubePt (cubeSide S) i)).2.2 - origin3.2.2| ≤ P.a * (cubeSide S : ℝ) := by
    show |P.a * (((cubePt (cubeSide S) i).2.2 : ℤ) : ℝ) - 0| ≤ _
    rw [sub_zero]
    exact ph_cube_coord_abs P.a P.ha.le _ _ hz.1 hz.2
  have key := dist3_le_of_abs_le (embedZ P.a (cubePt (cubeSide S) i)) origin3
    (P.a * (cubeSide S : ℝ)) h1 h2 h3
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cubeSide_le S) P.ha.le) (Real.sqrt_nonneg 3)
  exact key.trans (hm.trans_eq (by ring))

theorem cube_dist (P : Phys) (S : ℕ) (i j : Fin S) :
    dist3 (embedZ P.a (cubePt (cubeSide S) i)) (embedZ P.a (cubePt (cubeSide S) j)) ≤
      Real.sqrt 3 * P.a * ((S : ℝ) ^ ((1 : ℝ) / 3) + 1) := by
  have hi : (i : ℕ) < cubeSide S ^ 3 := lt_of_lt_of_le i.isLt (cubeSide_spec S)
  have hj : (j : ℕ) < cubeSide S ^ 3 := lt_of_lt_of_le j.isLt (cubeSide_spec S)
  obtain ⟨hx1, hx2, hx3⟩ := cubePt_bound (cubeSide S) (i : ℕ) hi
  obtain ⟨hy1, hy2, hy3⟩ := cubePt_bound (cubeSide S) (j : ℕ) hj
  have h1 : |(embedZ P.a (cubePt (cubeSide S) i)).1 - (embedZ P.a (cubePt (cubeSide S) j)).1|
      ≤ P.a * (cubeSide S : ℝ) :=
    ph_cube_diff_abs P.a P.ha.le (cubePt (cubeSide S) i).1 (cubePt (cubeSide S) j).1 (cubeSide S)
      hx1.1 hx1.2 hy1.1 hy1.2
  have h2 : |(embedZ P.a (cubePt (cubeSide S) i)).2.1 - (embedZ P.a (cubePt (cubeSide S) j)).2.1|
      ≤ P.a * (cubeSide S : ℝ) :=
    ph_cube_diff_abs P.a P.ha.le (cubePt (cubeSide S) i).2.1 (cubePt (cubeSide S) j).2.1 (cubeSide S)
      hx2.1 hx2.2 hy2.1 hy2.2
  have h3 : |(embedZ P.a (cubePt (cubeSide S) i)).2.2 - (embedZ P.a (cubePt (cubeSide S) j)).2.2|
      ≤ P.a * (cubeSide S : ℝ) :=
    ph_cube_diff_abs P.a P.ha.le (cubePt (cubeSide S) i).2.2 (cubePt (cubeSide S) j).2.2 (cubeSide S)
      hx3.1 hx3.2 hy3.1 hy3.2
  have key := dist3_le_of_abs_le (embedZ P.a (cubePt (cubeSide S) i))
    (embedZ P.a (cubePt (cubeSide S) j)) (P.a * (cubeSide S : ℝ)) h1 h2 h3
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cubeSide_le S) P.ha.le) (Real.sqrt_nonneg 3)
  exact key.trans (hm.trans_eq (by ring))

end GwPaper.Ph
