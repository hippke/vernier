-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# rank-one updates change the determinant affinely (no invertibility needed)

Statement: `det (B + t • u vᵀ) = det B + t · ∑_i u_i det (B with row i replaced by v)`, for every real square `B`
(singular allowed). Source: SHARED.md Lemma R1 proof ("matrix determinant lemma, valid for singular B by continuity");
the version here needs no continuity argument.

Proof plan (about 120 lines).
* Rows: `(B + t • vecMulVec u v) i = B i + (t * u i) • v` (`ext`, `vecMulVec_apply`, `smul_eq_mul`, `ring`).
* `Matrix.det` is `Matrix.detRowAlternating` applied to the row function; `AlternatingMap.map_add_univ`
  (`Mathlib/LinearAlgebra/Alternating/Basic.lean`) with `m i = (t * u i) • v`, `m' = B`:
  `det (B + …) = ∑_{S : Finset n} det (S.piecewise m B)`.
* `S = ∅`: `Finset.piecewise_empty`, gives `det B`.
* `S = {i}`: the matrix is `B.updateRow i ((t * u i) • v)` (`Finset.piecewise_singleton`, `Function.update`);
  `Matrix.det_updateRow_smul` gives `t * u i * det (B.updateRow i v)`.
* `2 ≤ S.card`: pick `i ≠ j` in `S` (`Finset.one_lt_card`). Rows `i, j` are `(t u_i) • v`, `(t u_j) • v`. Pull out both
  scalars (`det_updateRow_smul` twice, after writing the matrix as a double `updateRow`), leaving two equal rows `v`:
  `Matrix.det_zero_of_row_eq`. So the term is `0`.
* Split `∑_S` into `S = ∅`, `S.card = 1` (`Finset.card_eq_one`, reindex by `i` via `Finset.sum_map`/`powersetCard 1`) and
  the rest (`Finset.sum_eq_zero`); `Finset.mul_sum`, `ring`.
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- A matrix with two rows `i ≠ j` both proportional to the same vector `v` has determinant zero. -/
private lemma det_eq_zero_of_rows_smul {n : Type*} [Fintype n] [DecidableEq n] {w : Matrix n n ℝ}
    {v : n → ℝ} {i j : n} (hij : i ≠ j) {a b : ℝ} (hi : w i = a • v) (hj : w j = b • v) :
    w.det = 0 := by
  -- pull the scalar out of row `i`
  have e1 : updateRow w i (a • v) = w := by rw [← hi, updateRow_eq_self]
  have h1 : w.det = a * (updateRow w i v).det := by
    calc w.det = (updateRow w i (a • v)).det := by rw [e1]
      _ = a * (updateRow w i v).det := det_updateRow_smul _ _ _ _
  -- pull the scalar out of row `j` (row `j` of `updateRow w i v` is still `w j`)
  have hj' : updateRow w i v j = b • v := by rw [updateRow_ne hij.symm, hj]
  have e2 : updateRow (updateRow w i v) j (b • v) = updateRow w i v := by
    rw [← hj', updateRow_eq_self]
  have h2 : (updateRow w i v).det = b * (updateRow (updateRow w i v) j v).det := by
    calc (updateRow w i v).det = (updateRow (updateRow w i v) j (b • v)).det := by rw [e2]
      _ = b * (updateRow (updateRow w i v) j v).det := det_updateRow_smul _ _ _ _
  -- now rows `i` and `j` are both `v`
  have h3 : (updateRow (updateRow w i v) j v).det = 0 := by
    apply det_zero_of_row_eq hij
    rw [updateRow_self, updateRow_ne hij, updateRow_self]
  rw [h1, h2, h3, mul_zero, mul_zero]

theorem det_add_rankOne {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) (u v : n → ℝ) (t : ℝ) :
    (B + t • vecMulVec u v).det = B.det + t * ∑ i, u i * (B.updateRow i v).det := by
  -- the rows `r i = (t * u i) • v` of the rank-one matrix (as an opaque family, so that `piecewise` is used
  -- with plain function types)
  obtain ⟨r, hr⟩ : ∃ r : n → (n → ℝ), ∀ i, r i = (t * u i) • v :=
    ⟨fun i => (t * u i) • v, fun i => rfl⟩
  -- rows of `B + t • u vᵀ` are `B i + r i`
  have hrow : (fun i => r i + B i) = B + t • vecMulVec u v := by
    funext i j
    simp only [hr, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  -- multilinearity in the rows: det(B + r) = ∑_S det (S.piecewise r B)
  have hsum : Matrix.det (fun i => r i + B i) =
      ∑ S : Finset n, Matrix.det (S.piecewise r (fun i => B i) : Matrix n n ℝ) :=
    AlternatingMap.map_add_univ detRowAlternating r (fun i => B i)
  rw [← hrow, hsum]
  -- only `S = ∅` and `S = {i}` contribute
  have hzero : ∀ S : Finset n, S ∉ insert (∅ : Finset n) (univ.image fun i => ({i} : Finset n)) →
      Matrix.det (S.piecewise r (fun i => B i) : Matrix n n ℝ) = 0 := by
    intro S hS
    have h2 : 2 ≤ S.card := by
      by_contra h
      rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
      · exact hS (by simp [Finset.card_eq_zero.mp h0])
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact hS (by simp)
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    apply det_eq_zero_of_rows_smul hij (a := t * u i) (b := t * u j)
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hr]
    · rw [Finset.piecewise_eq_of_mem _ _ _ hj, hr]
  rw [← Finset.sum_subset (subset_univ _) (fun S _ hS => hzero S hS)]
  rw [Finset.sum_insert, Finset.sum_image]
  · simp only [Finset.piecewise_empty, Finset.piecewise_singleton, hr]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (updateRow B i ((t * u i) • v)).det = _
    rw [det_updateRow_smul]
    ring
  · intro x _ y _ hxy
    exact Finset.singleton_injective hxy
  · simp

end GwExponent.Algebra
