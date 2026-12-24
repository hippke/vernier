-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDist3

/-!
# Ph: from separated points in `ℝ³` to distinct lattice cells

Statements, with cells of side `a/2` (`cell (a/2)`):
* `cell_injective_of_separated`: points pairwise at distance `≥ a` lie in distinct cells (a cell of side `a/2` has
  diameter `(√3/2) a < a`);
* `dist3_ge_cell`: `a/2 · (supDistZ (cell p) (cell q) - 1) ≤ dist3 p q`.

Source: reduction of "bounded storage density" to lattice counting (model of `PhDefs`).

Proof plan (~150 lines):
* Floors: if `⌊x/b⌋ = ⌊y/b⌋` with `b > 0` then `|x - y| < b` (`Int.floor_le`, `Int.lt_floor_add_one`, multiply by `b`;
  `div_le_iff₀`, `lt_div_iff₀`). Same cell in all three coordinates gives `dist3 p q ≤ √3 · ?` -- use the strict form:
  `dist3 p q ^ 2 < 3 b^2` (`Real.sq_sqrt`, sum of three squares each `< b^2` by `sq_lt_sq'`), and `3 (a/2)^2 < a^2`,
  so `dist3 p q < a` (`Real.sqrt_lt'`), contradicting separation for `i ≠ j`.
* General: `|⌊x/b⌋ - ⌊y/b⌋| ≤ |x - y|/b + 1` (same floor bounds), so `b (|Δ_j| - 1) ≤ |x_j - y_j| ≤ dist3 p q` for each
  coordinate (`abs_sub_le_dist3`). `supDistZ` is the max of the three `natAbs` (`Int.cast_natAbs`, `Nat.cast_max`,
  `max_le`), giving the claim with `b = a/2`.
-/

noncomputable section

namespace GwPaper.Ph

private lemma phc_floor_abs_lt (b : ℝ) (hb : 0 < b) (x y : ℝ) (h : ⌊x / b⌋ = ⌊y / b⌋) :
    |x - y| < b := by
  have h1 := Int.floor_le (x / b)
  have h2 := Int.lt_floor_add_one (x / b)
  have h3 := Int.floor_le (y / b)
  have h4 := Int.lt_floor_add_one (y / b)
  rw [h] at h1 h2
  have e : x - y = b * (x / b - y / b) := by field_simp
  rw [e, abs_mul, abs_of_pos hb]
  have : |x / b - y / b| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  nlinarith

private lemma phc_floor_diff (b : ℝ) (hb : 0 < b) (x y : ℝ) :
    b * (((⌊x / b⌋ - ⌊y / b⌋).natAbs : ℝ) - 1) ≤ |x - y| := by
  have h1 := Int.floor_le (x / b)
  have h2 := Int.lt_floor_add_one (x / b)
  have h3 := Int.floor_le (y / b)
  have h4 := Int.lt_floor_add_one (y / b)
  have e : x - y = b * (x / b - y / b) := by field_simp
  have hn : (((⌊x / b⌋ - ⌊y / b⌋).natAbs : ℕ) : ℝ) = |((⌊x / b⌋ : ℝ) - (⌊y / b⌋ : ℝ))| := by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hle : |((⌊x / b⌋ : ℝ) - (⌊y / b⌋ : ℝ))| ≤ |x / b - y / b| + 1 := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (x / b - y / b); linarith
    · have := le_abs_self (x / b - y / b); linarith
  rw [e, abs_mul, abs_of_pos hb, hn]
  nlinarith

theorem cell_injective_of_separated (P : Phys) {ι : Type*} {y : ι → P3} (h : Separated P.a y) :
    Function.Injective (fun i => cell (P.a / 2) (y i)) := by
  intro i j hij
  by_contra hne
  have hs := h i j hne
  have ha := P.ha
  have hb : 0 < P.a / 2 := by linarith
  simp only [cell, Prod.mk.injEq] at hij
  obtain ⟨e1, e2, e3⟩ := hij
  have l1 := phc_floor_abs_lt _ hb _ _ e1
  have l2 := phc_floor_abs_lt _ hb _ _ e2
  have l3 := phc_floor_abs_lt _ hb _ _ e3
  set r := max (max |(y i).1 - (y j).1| |(y i).2.1 - (y j).2.1|) |(y i).2.2 - (y j).2.2| with hr
  have hrlt : r < P.a / 2 := max_lt (max_lt l1 l2) l3
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) ((le_max_left _ _).trans (le_max_left _ _))
  have hd := dist3_le_of_abs_le (y i) (y j) r
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)
  have s3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

theorem dist3_ge_cell (a : ℝ) (ha : 0 < a) (p q : P3) :
    a / 2 * ((supDistZ (cell (a / 2) p) (cell (a / 2) q) : ℝ) - 1) ≤ dist3 p q := by
  have hb : 0 < a / 2 := by linarith
  obtain ⟨d1, d2, d3⟩ := abs_sub_le_dist3 p q
  have c1 := phc_floor_diff _ hb p.1 q.1
  have c2 := phc_floor_diff _ hb p.2.1 q.2.1
  have c3 := phc_floor_diff _ hb p.2.2 q.2.2
  unfold supDistZ cell
  simp only [Nat.cast_max]
  generalize (((⌊p.1 / (a / 2)⌋ - ⌊q.1 / (a / 2)⌋).natAbs : ℕ) : ℝ) = A at c1 ⊢
  generalize (((⌊p.2.1 / (a / 2)⌋ - ⌊q.2.1 / (a / 2)⌋).natAbs : ℕ) : ℝ) = B at c2 ⊢
  generalize (((⌊p.2.2 / (a / 2)⌋ - ⌊q.2.2 / (a / 2)⌋).natAbs : ℕ) : ℝ) = C at c3 ⊢
  rcases max_choice (max A B) C with h | h <;> rw [h]
  · rcases max_choice A B with h' | h' <;> rw [h'] <;> linarith
  · linarith
end GwPaper.Ph
