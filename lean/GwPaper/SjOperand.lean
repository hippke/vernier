-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjSplit
import GwPaper.SjCatFin

/-!
# SjOperand: one translated operation computes the same value and uses the same samples

(case analysis on operands; routine but with `Fin (2 * n)` bookkeeping).

Throughout, the real read registers are `R = rds.flatMap cSplit` (complex register `r` = real
registers `2r`, `2r + 1`), the operation results `env` are shared.

Statements:
* `targs_even`, `targs_odd`: real operand `2i` is `reOpd (args i)`, operand `2i + 1` is
  `imOpd (args i)`.
* `opdVal_reim`: `decOpd o (value of reOpd o) (value of imOpd o) = value of o` on the complex data
  `cData x` (the `rd` case with an empty register uses `cEnc_zero`).
* `opdPos_reim`: the real positions of `reOpd o`, `imOpd o` are the split complex position of `o`.
* `opv_toReal`: the translated operation computes the complex operation's result.
* `opRefs_toReal`: its real operand positions are the complex operand positions, split.

## Proof plan
* `targs_even`: `unfold targs`; `rw [if_pos (by simp only; omega)]` (`(2 * i) % 2 = 0`: `Nat.mul_mod_right`);
  `congr 2`; `Fin.ext (by simp)` (`2 * i / 2 = i`: `Nat.mul_div_cancel_left _ two_pos` or `omega`).
  `targs_odd`: `if_neg` (`(2i+1) % 2 = 1`, `omega`), `(2i+1)/2 = i` (`omega`).
* `opdVal_reim`: `cases o with | rd r | res r | cst c`.
  - `rd r`: `simp only [reOpd, imOpd, decOpd, opdVal]`; rewrite with `getElem?_flatMap_cSplit_even`
    and `getElem?_flatMap_cSplit_odd`; `cases h : rds[r]?`:
    `none`: both real values are `0`; `(⟨0, 0⟩ : ℂ) = 0` is `rfl`; `cEnc_zero`.
    `some q`: `simp [Option.elim, cData, cSample]` (`cEnc ⟨x (cRe q), x (cIm q)⟩ = cData x q` by `rfl`).
  - `res r`: `simp [reOpd, imOpd, decOpd, opdVal]` (both sides `env.getD r 0`).
  - `cst c`: `simp [reOpd, imOpd, decOpd, opdVal]`.
  Check (compiled): `cases o with | rd r => simp only [reOpd, imOpd, decOpd, opdVal];
  rw [getElem?_flatMap_cSplit_even, getElem?_flatMap_cSplit_odd]; cases h : rds[r]? with
  | none => simp only [Option.map_none, Option.elim]; exact cEnc_zero | some q => rfl`,
  `| res r => rfl`, `| cst c => rfl`.
* `opdPos_reim`: `cases o`; `rd r`: `simp only [reOpd, imOpd, opdPos]`, the two `getElem?` lemmas,
  `cases rds[r]?` and `simp [cSplit]`; `res`, `cst`: `simp [opdPos]`.
* `opv_toReal`: `unfold opv tfun`; `congr 1`; `funext i`; `rw [targs_even, targs_odd]`; `exact opdVal_reim …`.
* `opRefs_toReal`: `unfold opRefs`; `rw [catFin_two_mul, catFin_flatMap]`; `congr 1`; `funext i`;
  `rw [targs_even, targs_odd]`; `exact opdPos_reim rds (args i)`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem targs_even {n : ℕ} (args : Fin n → Operand) (i : Fin n) :
    targs args ⟨2 * i.val, by have := i.isLt; omega⟩ = reOpd (args i) := by
  unfold targs
  rw [if_pos (by simp only; omega)]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem targs_odd {n : ℕ} (args : Fin n → Operand) (i : Fin n) :
    targs args ⟨2 * i.val + 1, by have := i.isLt; omega⟩ = imOpd (args i) := by
  unfold targs
  rw [if_neg (by simp only; omega)]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem opdVal_reim (x : Coord → ℝ) (rds : List CPos) (env : List ℝ) (o : Operand) :
    decOpd o (opdVal x (rds.flatMap cSplit) env (reOpd o))
      (opdVal x (rds.flatMap cSplit) env (imOpd o)) = opdVal (cData x) rds env o := by
  cases o with
  | rd r =>
    simp only [reOpd, imOpd, decOpd, opdVal]
    rw [getElem?_flatMap_cSplit_even, getElem?_flatMap_cSplit_odd]
    cases h : rds[r]? with
    | none => simp only [Option.map_none, Option.elim]; exact cEnc_zero
    | some q => rfl
  | res r => rfl
  | cst c => rfl

theorem opdPos_reim (rds : List CPos) (o : Operand) :
    opdPos (rds.flatMap cSplit) (reOpd o) ++ opdPos (rds.flatMap cSplit) (imOpd o) =
      (opdPos rds o).flatMap cSplit := by
  cases o with
  | rd r =>
    simp only [reOpd, imOpd, opdPos]
    rw [getElem?_flatMap_cSplit_even, getElem?_flatMap_cSplit_odd]
    cases rds[r]? <;> simp [cSplit]
  | res r => simp [reOpd, imOpd, opdPos]
  | cst c => simp [reOpd, imOpd, opdPos]

theorem opv_toReal (x : Coord → ℝ) (rds : List CPos) (env : List ℝ) {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (args : Fin n → Operand) :
    opv x (rds.flatMap cSplit) env (tfun f args) (targs args) = opv (cData x) rds env f args := by
  unfold opv tfun
  congr 1
  funext i
  beta_reduce
  rw [targs_even, targs_odd]
  exact opdVal_reim x rds env (args i)

theorem opRefs_toReal (rds : List CPos) {n : ℕ} (args : Fin n → Operand) :
    opRefs (rds.flatMap cSplit) (2 * n) (targs args) = (opRefs rds n args).flatMap cSplit := by
  unfold opRefs
  rw [catFin_two_mul, catFin_flatMap]
  congr 1
  funext i
  rw [targs_even, targs_odd]
  exact opdPos_reim rds (args i)

end GwPaper.Sg
