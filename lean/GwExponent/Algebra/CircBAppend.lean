-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBSize

/-!
# Substitution lemma for the polarised circuit (package `CircBAppend`)

For every interpretation `I` of the copy circuit and `D ≥ 1`:
`I.run (polar D C) = (subI D I).run C`, i.e. the copy circuit computes `C` with every input `l` replaced by the
value of the prefix gate holding `∑_c X_(l,c)` (in whatever semantics `I` is). Generic in `I`: used for the
component semantics `compI` (CircBPolarId).
Source: CANCEL.md sect. 3, Thm B, first bullet; construction in `CircBDefs`.

Proof plan.
1. `pre_append_left`: induction on `t`; `Interp.pre`; `(gs ++ hs)[t]? = gs[t]?` for `t < gs.length`
   (`List.getElem?_append_left`); the step only reads the earlier values (rewrite with the induction hypothesis).
2. `opd_shiftO`: `cases o`. `var l`: `List.getD_append` (index `sumIdx D l < |ι| D = length`, `sumIdx_lt`,
   `Interp.pre_length`, `prefixG_length`), then `Interp.pre_getD_of_lt` gives `I.val (prefixG ι D) (sumIdx D l)`,
   which is `(subI D I).var l` by `rfl`. `const c`: `rfl`. `gate k`: `List.getD_append_right` with index
   `|ι| D + k`, `Interp.pre_length`, `Nat.add_sub_cancel_left`.
3. `pre_polar`: induction on `t`. Base: `pre_append_left` with `t = |ι| D` (`prefixG_length`), `List.append_nil`.
   Step: `Interp.pre` at `|ι| D + t + 1`; `(prefixG ++ gs.map shiftG)[|ι| D + t]? = (gs[t]?).map (shiftG D)`
   (`List.getElem?_append_right`, `List.getElem?_map`); `cases gs[t]?`; for `some g`: `cases g` and
   `opd_shiftO` for both operands (`Interp.step`, `shiftG`); `List.append_assoc`.
4. `run_polar`: `Interp.run`, `polar`, length `= |ι| D + C.gates.length` (`List.length_append`, `List.length_map`,
   `prefixG_length`), `pre_polar` with `t = C.gates.length`, `opd_shiftO` for the output.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Values of a prefix of a list do not change when the list is extended on the right. -/
theorem pre_append_left {ι' V : Type*} (I : Interp ι' V) (gs hs : List (Gate ι')) {t : ℕ}
    (ht : t ≤ gs.length) : I.pre (gs ++ hs) t = I.pre gs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < gs.length := ht
    rw [Interp.pre, Interp.pre, ih (by omega), List.getElem?_append_left ht']

/-- An operand of the shifted circuit, read in the copy interpretation after the prefix, is the operand read in
`subI` (inputs are read from the prefix sums, gate references are shifted by `|ι| · D`). -/
theorem opd_shiftO {V : Type*} {D : ℕ} (hD : 1 ≤ D) (I : Interp (ι × Fin D) V) (ws : List V)
    (o : Opd ι) :
    I.opd (I.pre (prefixG ι D) (Fintype.card ι * D) ++ ws) (shiftO D o) = (subI D I).opd ws o := by
  cases o with
  | var l =>
    have hlt : sumIdx D l < (I.pre (prefixG ι D) (Fintype.card ι * D)).length := by
      rw [Interp.pre_length]
      exact sumIdx_lt hD l
    show (I.pre (prefixG ι D) (Fintype.card ι * D) ++ ws).getD (sumIdx D l) I.zero =
      I.val (prefixG ι D) (sumIdx D l)
    rw [List.getD_append _ _ _ _ hlt]
    exact Interp.pre_getD_of_lt I (prefixG ι D) (sumIdx_lt hD l)
  | const c => rfl
  | gate k =>
    show (I.pre (prefixG ι D) (Fintype.card ι * D) ++ ws).getD (Fintype.card ι * D + k) I.zero = ws.getD k I.zero
    rw [List.getD_append_right _ _ _ _ (by rw [Interp.pre_length]; omega), Interp.pre_length,
      Nat.add_sub_cancel_left]

/-- The shifted gates, read after the prefix, follow the prefix values: induction on the gate count. -/
theorem pre_polar {V : Type*} {D : ℕ} (hD : 1 ≤ D) (I : Interp (ι × Fin D) V) (gs : List (Gate ι))
    (t : ℕ) :
    I.pre (prefixG ι D ++ gs.map (shiftG D)) (Fintype.card ι * D + t) =
      I.pre (prefixG ι D) (Fintype.card ι * D) ++ (subI D I).pre gs t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, pre_append_left I _ _ (by rw [prefixG_length]), Interp.pre]
    simp
  | succ t ih =>
    rw [← Nat.add_assoc, Interp.pre, Interp.pre, ih, List.append_assoc]
    congr 1
    have hget : (prefixG ι D ++ gs.map (shiftG D))[Fintype.card ι * D + t]? = (gs.map (shiftG D))[t]? := by
      rw [List.getElem?_append_right (by rw [prefixG_length]; omega), prefixG_length,
        Nat.add_sub_cancel_left]
    rw [hget, List.getElem?_map]
    cases hg : gs[t]? with
    | none => rfl
    | some g =>
      cases g with
      | add a b =>
        simp only [Option.map_some, Interp.step, shiftG]
        rw [opd_shiftO hD I _ a, opd_shiftO hD I _ b]
        rfl
      | mul a b =>
        simp only [Option.map_some, Interp.step, shiftG]
        rw [opd_shiftO hD I _ a, opd_shiftO hD I _ b]
        rfl

/-- The substitution lemma: the polarised circuit under `I` computes `C` under `subI D I`. -/
theorem run_polar {V : Type*} {D : ℕ} (hD : 1 ≤ D) (I : Interp (ι × Fin D) V) (C : Circuit ι) :
    I.run (polar D C) = (subI D I).run C := by
  have hlen : (polar D C).gates.length = Fintype.card ι * D + C.gates.length := by
    simp [polar, prefixG_length]
  unfold Interp.run
  rw [hlen]
  show I.opd (I.pre (prefixG ι D ++ C.gates.map (shiftG D)) (Fintype.card ι * D + C.gates.length))
      (shiftO D C.out) = _
  rw [pre_polar hD I C.gates C.gates.length]
  exact opd_shiftO hD I _ C.out

end GwExponent.Algebra
