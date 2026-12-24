-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Tb: shared definitions of sub-part Tb (group Ct): BCC cells, face normals, balls and half-spaces

Sub-part Tb proves the cell-averaged offset law of the A3* (BCC) lattice (`TbMain.lean`); see the design notes of part Tb and
the design notes of part Tb. All definitions here are plain (no `sorry`); the small `rfl`/`simp` lemmas below are proved.

* `tbKey`, `tbCell`: the nearest-point cell of the BCC lattice with a lexicographic tie-break (compare `sqn`, then
  the coordinates `y 0`, `y 1`, `y 2`). Every coset `g + bccHom ℤ³` has exactly one point in `tbCell` (its
  key-minimal point), so `tbCell` is a fundamental cell with `truncOctOpen ⊆ tbCell ⊆ truncOct`.
* `tbBox`: the parallelepiped fundamental cell `[0,2) × [0,2) × [0,1)` (volume 4); `tbBoxUp` its translate by `e₂`.
* `tbCube`: the executor's shift cube `[0,2)³` (`bank.c` `vn_bank_realise`: "random shift: uniform on the cube
  `[0, period)^ndim`", period 2 for the parity lattice A3*), a union of two BCC fundamental cells.
* `tbSqN`, `tbHexN`: the outer unit normals of the 6 square faces (`±e_i`, at distance 1) and of the 8 hexagonal
  faces (`(±1,±1,±1)/√3`, at distance `√3/2`) of `truncOct`.
* `tbBall r = {x | sqn x ≤ r²}`, `tbHalf a d = {x | d ≤ ⟨a, x⟩}`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

noncomputable section

namespace GwPaper.Ct

/-- Tie-break key: `sqn y`, then the coordinates, compared lexicographically (a strict total order, injective). -/
def tbKey (y : Fin 3 → ℝ) : Lex (ℝ × Lex (ℝ × Lex (ℝ × ℝ))) :=
  toLex (sqn y, toLex (y 0, toLex (y 1, y 2)))

/-- Nearest-point cell of the BCC lattice with lexicographic tie-break: `y` beats every other point of its coset. -/
def tbCell : Set (Fin 3 → ℝ) :=
  {y | ∀ k : Fin 3 → ℤ, k ≠ 0 → tbKey y < tbKey (y - bccHom k)}

/-- Upper corners of the parallelepiped cell. -/
def tbBoxHi : Fin 3 → ℝ := ![2, 2, 1]

/-- The parallelepiped fundamental cell `[0,2) × [0,2) × [0,1)` of `bccHom`. -/
def tbBox : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i => Set.Ico (0 : ℝ) (tbBoxHi i))

/-- The upper half `[0,2) × [0,2) × [1,2)` of the shift cube: the translate `tbBox + e₂`, again a fundamental cell. -/
def tbBoxUp : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i => Set.Ico (![0, 0, 1] i : ℝ) (![2, 2, 2] i))

/-- The executor's shift cube `[0,2)³` (two BCC cells: `tbBox ∪ tbBoxUp`). -/
def tbCube : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 2)

/-- Outer unit normal of a square face: `+e_i` (`p.2 = true`) or `-e_i`. -/
def tbSqN (p : Fin 3 × Bool) : Fin 3 → ℝ := fun i => if i = p.1 then (if p.2 then 1 else -1) else 0

/-- Outer unit normal of a hexagonal face: `(σ₀, σ₁, σ₂)/√3` with signs `σ_i = ±1` (`true ↦ 1`). -/
def tbHexN (σ : Fin 3 → Bool) : Fin 3 → ℝ := fun i => (if σ i then 1 else -1) / Real.sqrt 3

/-- Closed Euclidean ball of radius `r` about `0` (for `r ≥ 0`). -/
def tbBall (r : ℝ) : Set (Fin 3 → ℝ) := {x | sqn x ≤ r ^ 2}

/-- Closed half-space `d ≤ ⟨a, x⟩`. -/
def tbHalf (a : Fin 3 → ℝ) (d : ℝ) : Set (Fin 3 → ℝ) := {x | d ≤ ∑ i, a i * x i}

/-! ## Evaluation lemmas (proved) -/

@[simp] lemma tb_bccHom_apply0 (k : Fin 3 → ℤ) : bccHom k 0 = 2 * (k 0 : ℝ) + k 2 := rfl
@[simp] lemma tb_bccHom_apply1 (k : Fin 3 → ℤ) : bccHom k 1 = 2 * (k 1 : ℝ) + k 2 := rfl
@[simp] lemma tb_bccHom_apply2 (k : Fin 3 → ℤ) : bccHom k 2 = (k 2 : ℝ) := rfl

lemma tb_sqn_eq (x : Fin 3 → ℝ) : sqn x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [sqn, Fin.sum_univ_three]

lemma tb_ball_inter_half (r d : ℝ) (a : Fin 3 → ℝ) :
    tbBall r ∩ tbHalf a d = {x | sqn x ≤ r ^ 2 ∧ d ≤ ∑ i, a i * x i} := rfl

end GwPaper.Ct
