-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: slices of pieces and elementary piece facts (`YbSlice`)

Mathematics.
* Pieces are measurable (finitely many inequalities between continuous functions).
* Every coordinate of a piece configuration lies in `[c, c + 3R)` (`c ≤ x a ≤ x i ≤ x b ≤ x a + 2R < c + 3R`).
* Every coordinate lies within `2δR` of one of the endpoints (`yeNearDist x a b i ≤ yeNearDist x a b m ≤ 2δR`).
* `yeF ε (snoc t u) = ε_last p(u) + yeF (ε ∘ castSucc) t`.
* Dropping the last coordinate (not one of `0, 1, 2`) of a piece configuration gives a piece configuration of one
  dimension less, and the dropped coordinate lies in `[t 0, t 1]` within `2δR` of an endpoint.

Proof plan (about 120 lines).
`yb_measurableSet_yePiece`: unfold `yePiece`; `Set.setOf_and` into intersections (`MeasurableSet.inter`); `∀ i` sets by
`Set.setOf_forall` and `MeasurableSet.iInter`; each atom is `measurableSet_le`/`measurableSet_lt` with
`measurable_pi_apply`, `Measurable.sub`, `Measurable.min`, `measurable_const`, `Measurable.const_mul`.
`yb_piece_range`: `obtain` the conjuncts, `(hx.1 i)`, `linarith`.
`yb_piece_near`: `hx.2...` gives `yeNearDist x a b i ≤ yeNearDist x a b m ≤ 2 * δ * R`; `min_le_iff` gives the two
cases; combine with `x a ≤ x i ≤ x b` by `linarith`.
`yb_yeF_snoc`: `simp only [yeF]`, `Fin.sum_univ_castSucc`, `Fin.snoc_castSucc`, `Fin.snoc_last`, `add_comm`.
`yb_piece_snoc`: the literals: `(0 : Fin (n+4)) = Fin.castSucc 0` etc. (`Fin.ext rfl`/`rfl`), so
`Fin.snoc t u 0 = t 0` (`Fin.snoc_castSucc`), and `yeNearDist (Fin.snoc t u) 0 1 (Fin.castSucc i) = yeNearDist t 0 1 i`.
The `∀ i : Fin (n+3)` conditions of `t` are the `castSucc i` instances; the facts on `u = snoc t u (Fin.last _)` are the
`Fin.last` instance (`Fin.snoc_last`) of the order condition and of `yb_piece_near`-style reasoning
(`yeNearDist ... (last) ≤ yeNearDist ... 2 ≤ 2δR`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- Pieces are measurable. -/
theorem yb_measurableSet_yePiece {k : ℕ} (a b m : Fin k) (R c δ : ℝ) :
    MeasurableSet (yePiece a b m R c δ) := by
  unfold yePiece yeNearDist
  simp only [Set.setOf_and, Set.setOf_forall]
  repeat' (first | apply MeasurableSet.inter | apply MeasurableSet.iInter | intro i)
  all_goals first
    | exact measurableSet_le (by fun_prop) (by fun_prop)
    | exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- Every coordinate of a piece configuration lies in `[c, c + 3R)`. -/
theorem yb_piece_range {k : ℕ} {a b m : Fin k} {R c δ : ℝ} {x : Fin k → ℝ}
    (hx : x ∈ yePiece a b m R c δ) (i : Fin k) : c ≤ x i ∧ x i < c + 3 * R := by
  simp only [yePiece, Set.mem_setOf_eq] at hx
  obtain ⟨h1, -, h3, h4, h5, -, -, -⟩ := hx
  exact ⟨by linarith [(h1 i).1], by linarith [(h1 i).2]⟩

/-- Every coordinate of a piece configuration lies within `2δR` of an endpoint. -/
theorem yb_piece_near {k : ℕ} {a b m : Fin k} {R c δ : ℝ} {x : Fin k → ℝ}
    (hx : x ∈ yePiece a b m R c δ) (i : Fin k) :
    (x a ≤ x i ∧ x i ≤ x a + 2 * δ * R) ∨ (x b - 2 * δ * R ≤ x i ∧ x i ≤ x b) := by
  simp only [yePiece, Set.mem_setOf_eq] at hx
  obtain ⟨h1, -, -, -, -, h6, -, h8⟩ := hx
  have hi : min (x i - x a) (x b - x i) ≤ 2 * δ * R := le_trans (h6 i) h8
  rcases min_le_iff.1 hi with h | h
  · exact Or.inl ⟨(h1 i).1, by linarith⟩
  · exact Or.inr ⟨by linarith, (h1 i).2⟩

/-- Splitting off the last time: `yeF ε (snoc t u) = ε_last p(u) + yeF (ε ∘ castSucc) t`. -/
theorem yb_yeF_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) (t : Fin n → ℝ) (u : ℝ) :
    yeF ε (Fin.snoc t u : Fin (n + 1) → ℝ) =
      yeSgn (ε (Fin.last n)) • cubicp u + yeF (fun i => ε (Fin.castSucc i)) t := by
  simp only [yeF, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  exact add_comm _ _

/-- Dropping the last coordinate of a piece configuration (indices `0, 1, 2` kept). -/
theorem yb_piece_snoc {n : ℕ} {R c δ : ℝ} {t : Fin (n + 3) → ℝ} {u : ℝ}
    (h : (Fin.snoc t u : Fin (n + 4) → ℝ) ∈ yePiece 0 1 2 R c δ) :
    t ∈ yePiece 0 1 2 R c δ ∧ t 0 ≤ u ∧ u ≤ t 1 ∧ min (u - t 0) (t 1 - u) ≤ 2 * δ * R := by
  have e0 : (0 : Fin (n + 4)) = Fin.castSucc (0 : Fin (n + 3)) := Fin.ext (by simp)
  have e1 : (1 : Fin (n + 4)) = Fin.castSucc (1 : Fin (n + 3)) := Fin.ext (by simp)
  have e2 : (2 : Fin (n + 4)) = Fin.castSucc (2 : Fin (n + 3)) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega), Nat.mod_eq_of_lt (show 2 < n + 4 by omega)])
  have l0 : (Fin.snoc t u : Fin (n + 4) → ℝ) 0 = t 0 := by
    rw [e0, Fin.snoc_castSucc]
  have l1 : (Fin.snoc t u : Fin (n + 4) → ℝ) 1 = t 1 := by
    rw [e1, Fin.snoc_castSucc]
  have l2 : (Fin.snoc t u : Fin (n + 4) → ℝ) 2 = t 2 := by
    rw [e2, Fin.snoc_castSucc]
  simp only [yePiece, Set.mem_setOf_eq, yeNearDist, l0, l1, l2] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [yePiece, Set.mem_setOf_eq, yeNearDist]
    refine ⟨fun i => ?_, h2, h3, h4, h5, fun i => ?_, h7, h8⟩
    · have := h1 (Fin.castSucc i)
      simpa only [Fin.snoc_castSucc] using this
    · have := h6 (Fin.castSucc i)
      simpa only [Fin.snoc_castSucc, e2, l0, l1, l2] using this
  · have := h1 (Fin.last (n + 3))
    simpa only [Fin.snoc_last, l0, l1] using this.1
  · have := h1 (Fin.last (n + 3))
    simpa only [Fin.snoc_last, l0, l1] using this.2
  · have := h6 (Fin.last (n + 3))
    simp only [Fin.snoc_last] at this
    exact le_trans this h8

end GwExponent.Algebra
