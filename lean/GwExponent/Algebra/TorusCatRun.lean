-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs
import GwExponent.Algebra.CircBAppend
import GwExponent.Algebra.SpineDefs

/-!
# Prepending gates does not change what a circuit computes (package `TorusCatRun`)

Source: DEBORDER.md sect. 1, first fact ("disjoint union `C ⊔ C''`"), used for the repaired circuit
`catCirc (grGates C1 ω Q) C` (graded gates next to the original circuit; DEBORDER's E1/E2 "repaired" circuits).

Statements.
* `torus_pre_cat`: `I.pre (gs ++ hs.map (shG |gs|)) (|gs| + t) = I.pre gs |gs| ++ I.pre hs t` (every interpretation).
* `torus_run_cat`: `I.run (catCirc gs C) = I.run C`; consequences `torus_toPoly_cat`, `torus_cubeFn_cat`,
  `torus_polTensor_cat`.
* `torus_size_cat`: `size (catCirc gs C) = |gs| + size C`.

Proof plan. As `CircBAppend` (`pre_polar`, `opd_shiftO`, `run_polar`), with inputs left in place:
1. `opd_shO` (local helper): `I.opd (I.pre gs |gs| ++ ws) (shO |gs| o) = I.opd ws o`; `cases o`; `var`, `const`: `rfl`;
   `gate k`: `List.getD_append_right` (`Interp.pre_length`), `Nat.add_sub_cancel_left`.
2. `pre_cat`: induction on `t`; base `pre_append_left` with `t = |gs|`, `Interp.pre`, `List.append_nil`;
   step: `Interp.pre`, `List.getElem?_append_right`, `List.getElem?_map`, `cases hs[t]?`, `cases g`, `Interp.step`, `shG`,
   helper 1, `List.append_assoc`.
3. `run_cat`: `Interp.run`, `catCirc`, `List.length_append`, `List.length_map`, `pre_cat`, helper 1.
4. `toPoly`, `cubeFn` (`evalR`), `polTensor`: unfold and `torus_run_cat`. `size`: `List.length_append`, `List.length_map`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operand of the shifted prepended circuit, read after the prefix `gs`, is the operand read in `ws` (inputs are
left in place, gate references are shifted by `|gs|`). -/
private theorem torusCat_opd {V : Type*} (I : Interp ι V) (gs : List (Gate ι)) (ws : List V) (o : Opd ι) :
    I.opd (I.pre gs gs.length ++ ws) (shO gs.length o) = I.opd ws o := by
  cases o with
  | var l => rfl
  | const c => rfl
  | gate k =>
    show (I.pre gs gs.length ++ ws).getD (gs.length + k) I.zero = ws.getD k I.zero
    rw [List.getD_append_right _ _ _ _ (by rw [Interp.pre_length]; omega), Interp.pre_length,
      Nat.add_sub_cancel_left]

/-- Values of the prepended circuit: the prefix values are those of `gs`, then the values of `hs` follow. -/
theorem torus_pre_cat {V : Type*} (I : Interp ι V) (gs hs : List (Gate ι)) (t : ℕ) :
    I.pre (gs ++ hs.map (shG gs.length)) (gs.length + t) = I.pre gs gs.length ++ I.pre hs t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, pre_append_left I _ _ le_rfl]
    simp [Interp.pre]
  | succ t ih =>
    rw [← Nat.add_assoc, Interp.pre, Interp.pre, ih, List.append_assoc]
    congr 1
    have hget : (gs ++ hs.map (shG gs.length))[gs.length + t]? = (hs[t]?).map (shG gs.length) := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map]
    rw [hget]
    cases hh : hs[t]? with
    | none => rfl
    | some g =>
      cases g with
      | add a b =>
        simp only [Option.map_some, Interp.step, shG]
        rw [torusCat_opd, torusCat_opd]
      | mul a b =>
        simp only [Option.map_some, Interp.step, shG]
        rw [torusCat_opd, torusCat_opd]

/-- Prepending gates does not change the value of the output. -/
theorem torus_run_cat {V : Type*} (I : Interp ι V) (gs : List (Gate ι)) (C : Circuit ι) :
    I.run (catCirc gs C) = I.run C := by
  unfold Interp.run
  rw [show (catCirc gs C).gates.length = gs.length + C.gates.length by simp [catCirc]]
  show I.opd (I.pre (gs ++ C.gates.map (shG gs.length)) (gs.length + C.gates.length))
      (shO gs.length C.out) = I.opd (I.pre C.gates C.gates.length) C.out
  rw [torus_pre_cat, torusCat_opd]

theorem torus_toPoly_cat (gs : List (Gate ι)) (C : Circuit ι) : toPoly (catCirc gs C) = toPoly C := by
  unfold toPoly
  exact torus_run_cat polyI gs C

theorem torus_cubeFn_cat (gs : List (Gate ι)) (C : Circuit ι) : cubeFn (catCirc gs C) = cubeFn C := by
  funext x
  unfold cubeFn evalR
  exact torus_run_cat _ gs C

theorem torus_polTensor_cat (gs : List (Gate ι)) (C : Circuit ι) (j : ℕ) :
    polTensor (catCirc gs C) j = polTensor C j := by
  unfold polTensor
  rw [torus_run_cat]

theorem torus_size_cat (gs : List (Gate ι)) (C : Circuit ι) :
    (catCirc gs C).size = gs.length + C.size := by
  simp [Circuit.size, catCirc]

end GwExponent.Algebra
