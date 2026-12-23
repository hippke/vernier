-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# row-subset expansion of `det(M0 + E)` (exact response formula, grouped by row sets)

Statements.
* `det_add_rows`: `det (M0 + E) = ∑_{S : Finset n} det (rowPiece M0 E S)`.
* `det_sub_rows`: `det (M0 + E) - det M0 = ∑_{S ≠ ∅} det (rowPiece M0 E S)`.

Source: SHARED.md Thm D, `u_det = ∑_{j ≥ 1} <Λ^j E, C_j>` with `(C_j)_{IJ} = ε_{IJ} det M0[I^c, J^c]`. Laplace expansion of
`det(rowPiece M0 E S)` along the rows `S` gives `∑_{|J| = |S|} ε det E[S,J] det M0[S^c,J^c]`, i.e. the `I = S` part of
`<Λ^{|S|} E, C_{|S|}>`. The generalised Laplace expansion itself is not formalised (not in Mathlib); the bounds below use
the row form directly (Hadamard), see `ShdProfile`.

Proof plan (about 50 lines).
* `det_add_rows`: `Matrix.det` equals `Matrix.detRowAlternating` on the row function (`Matrix.det_apply`/defeq);
  `(M0 + E) = E + M0` as row functions; `AlternatingMap.map_add_univ` (`m = E`, `m' = M0`) gives
  `∑_S detRowAlternating (S.piecewise E M0)`; `S.piecewise E M0 = rowPiece M0 E S` (`funext`, `Finset.piecewise_apply`,
  `rowPiece`).
* `det_sub_rows`: split off `S = ∅` (`Finset.sum_eq_add_sum_diff_singleton`, `rowPiece M0 E ∅ = M0`), then
  `univ \ {∅} = univ.filter Finset.Nonempty` (`Finset.nonempty_iff_ne_empty`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant as the alternating map in the rows; `M0 + E` has rows `E i + M0 i`. -/
theorem det_add_rows (M0 E : Matrix n n ℝ) : (M0 + E).det = ∑ S : Finset n, (rowPiece M0 E S).det := by
  have h := (Matrix.detRowAlternating : (n → ℝ) [⋀^n]→ₗ[ℝ] ℝ).map_add_univ E M0
  rw [add_comm]
  exact h

theorem det_sub_rows (M0 E : Matrix n n ℝ) :
    (M0 + E).det - M0.det = ∑ S ∈ (univ : Finset (Finset n)).filter (fun S => S.Nonempty), (rowPiece M0 E S).det := by
  have hfilt : (univ : Finset (Finset n)).filter (fun S => S.Nonempty) = univ.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.ne_empty_iff_nonempty, and_true]
  have hempty : rowPiece M0 E ∅ = M0 := by
    funext i j; simp [rowPiece]
  have key : ∑ S : Finset n, (rowPiece M0 E S).det
      = (rowPiece M0 E ∅).det + ∑ S ∈ univ.erase ∅, (rowPiece M0 E S).det :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [hfilt, det_add_rows, key, hempty]
  ring

end GwExponent.Algebra
