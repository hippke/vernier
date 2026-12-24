-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgSlpDefs

/-!
# Registers, input words and program evaluation: basic lemmas (package `QgRegister`)

Statements.
* bits of `readReg` and `inWord`; `readReg` depends only on the register's wires; an all-zero register reads `0`;
* `evalProg` has one value per instruction, and evaluating `P ++ [ins]` appends `step`;
* evaluation of a prefix is unchanged by appending (`evalProg_append_getD`).

Source: definitions in `QgSlpDefs`.

Proof plan.
1. `BitVec.getLsbD_ofFnLE` (or unfold `BitVec.ofFnLE` and use `BitVec.getLsbD_ofBoolListLE`/`List.getD_ofFn`); case
   `j < p`.
2. `readReg_congr`: `BitVec.eq_of_getLsbD_eq` + 1.  `readReg_zero`: same with `BitVec.getLsbD_zero`.
3. `evalProg_length`: `evalProg` is a `List.foldl`; generalise the accumulator (`List.foldl` with
   `vs.length + P.length`), `List.length_append`.
4. `evalProg_snoc`: `List.foldl_append`.  `evalProg_append_getD`: induction on `Q` with 4; `List.getD_append`
   (`k < (evalProg I P).length` by 3).
-/

namespace GwPaper.Qg

variable {K V : Type*}

theorem getLsbD_readReg (p : ℕ) (x : ℕ → Bool) (r j : ℕ) :
    (readReg p x r).getLsbD j = (decide (j < p) && x (r + j)) := by
  unfold readReg
  rw [BitVec.getLsbD_ofFnLE]
  by_cases h : j < p
  · simp [h]
  · simp [h]

theorem getLsbD_inWord (p : ℕ) (x : ℕ → Bool) (s w j : ℕ) :
    (inWord p x s w).getLsbD j = (decide (j < p) && decide (j < w) && x (s + j)) := by
  unfold inWord
  rw [BitVec.getLsbD_ofFnLE]
  by_cases h : j < p
  · simp [h]
  · simp [h]

theorem readReg_congr (p : ℕ) (x y : ℕ → Bool) (r : ℕ) (h : ∀ j < p, x (r + j) = y (r + j)) :
    readReg p x r = readReg p y r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readReg, getLsbD_readReg]
  by_cases hp : i < p
  · simp [hp, h i hp]
  · simp [hp]

theorem readReg_zero (p : ℕ) (x : ℕ → Bool) (r : ℕ) (h : ∀ j < p, x (r + j) = false) :
    readReg p x r = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_readReg]
  by_cases hp : i < p
  · simp [hp, h i hp]
  · simp [hp]

theorem evalProg_length (I : Interp K V) (P : List (Instr K)) : (evalProg I P).length = P.length := by
  have key : ∀ (vs : List V) (Q : List (Instr K)),
      (Q.foldl (fun vs ins => vs ++ [I.step vs ins]) vs).length = vs.length + Q.length := by
    intro vs Q
    induction Q generalizing vs with
    | nil => simp
    | cons ins Q ih =>
      rw [List.foldl_cons, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  unfold evalProg
  rw [key]
  simp

theorem evalProg_snoc (I : Interp K V) (P : List (Instr K)) (ins : Instr K) :
    evalProg I (P ++ [ins]) = evalProg I P ++ [I.step (evalProg I P) ins] := by
  unfold evalProg
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem evalProg_append_getD (I : Interp K V) (P Q : List (Instr K)) (k : ℕ) (hk : k < P.length) (d : V) :
    (evalProg I (P ++ Q)).getD k d = (evalProg I P).getD k d := by
  induction Q using List.reverseRecOn with
  | nil => simp
  | append_singleton Q ins ih =>
    rw [← List.append_assoc, evalProg_snoc, List.getD_append]
    · exact ih
    · rw [evalProg_length, List.length_append]
      omega

end GwPaper.Qg
