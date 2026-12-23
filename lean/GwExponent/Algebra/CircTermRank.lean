-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircTermOpd
import GwExponent.Algebra.CircTermMul

/-!
# Rank of the canonical terms (package `CircTermRank`)

hamilton Lemma 3.3, rank bound: the term of gate `k` at stopping set `A` is `∑_{h < k} (component of gate h
at A) ⊗ Q_h` with `Q_h` on the rows outside `A`. Hence every canonical term of a circuit with `s` gates has
flattening rank `≤ s` across its cut. (The notes have `2^{O(j)} (s + 1)`; grouping by the original gate `h`
instead of by a gate of the component circuit gives `s`, see the report.)

Proof plan.
1. `term_inSpan_val`: strong induction on `k` (`Nat.strong_induction_on`), statement
   `∀ I A, InSpan U k A ((val gs k).2 I A)` with `U h B = (compI χ).val gs h B`.
   If `gs.length ≤ k`: `Interp.val_of_le`, the value is `zero`, its terms are `0` (`inSpan_zero`, `inSpan_congr`).
   Else `Interp.val_eq_step`; `cases gs[k]` (`add a b` / `mul a b`), unfold `Interp.step`, `termI`.
   Add: `inSpan_add` with `opd_snd` (CircTermOpd) for `a` and `b` (IH supplies its hypothesis).
   Mul: `inSpan_tmul` (CircTermMul) with `opd_fst`, `opd_rows`, `opd_supp`, `opd_snd` for `a`, `b`.
2. `term_inSpan_run`: `Interp.run_eq_opd`; `cases C.out`: leaves have zero terms; `gate k`:
   `Interp.opd_pre_gate`; if `k < size` use step 1 and `inSpan_mono` (`k ≤ size`), else zero.
3. `canonTerm_inSpan`: step 2 at `I = univ` (unfold `canonTerm`, `cval`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Strong induction on the gate index: the terms of gate `k` lie in the span of the gates `< k`
(the add step uses `inSpan_add`, the mul step `inSpan_tmul`, both with the operand facts of `CircTermOpd`). -/
theorem term_inSpan_val (χ : ι → Fin j) (hj : 3 ≤ j) (gs : List (Gate ι)) (k : ℕ) (I A : Finset (Fin j)) :
    InSpan (fun h B => (compI χ).val gs h B) k A (((termI χ).val gs k).2 I A) := by
  induction k using Nat.strong_induction_on generalizing I A with
  | _ k ih =>
    by_cases hk : gs.length ≤ k
    · rw [Interp.val_of_le (termI χ) gs hk]
      exact inSpan_zero _ k A
    · rw [Interp.val_eq_step (termI χ) gs (Nat.lt_of_not_le hk)]
      generalize gs[k]'(Nat.lt_of_not_le hk) = g
      cases g with
      | add a b =>
        exact inSpan_add _ (opd_snd χ gs k ih a I A) (opd_snd χ gs k ih b I A)
      | mul a b =>
        exact inSpan_tmul hj _ k _ _ (opd_fst χ gs k a) (opd_fst χ gs k b) (opd_rows χ gs k a)
          (opd_rows χ gs k b) (opd_supp χ gs k a) (opd_supp χ gs k b)
          (fun I1 A1 => opd_snd χ gs k ih a I1 A1) (fun I1 A1 => opd_snd χ gs k ih b I1 A1) I A

/-- The terms of the output lie in the span of all gates of the circuit. -/
theorem term_inSpan_run (χ : ι → Fin j) (hj : 3 ≤ j) (C : Circuit ι) (I A : Finset (Fin j)) :
    InSpan (fun h B => (compI χ).val C.gates h B) C.size A (((termI χ).run C).2 I A) := by
  rw [Interp.run_eq_opd]
  generalize hO : C.out = o
  cases o with
  | var i => exact inSpan_zero _ _ A
  | const c => exact inSpan_zero _ _ A
  | gate k =>
    rw [Interp.opd_pre_gate]
    split_ifs with hks
    · exact inSpan_mono _ (Nat.le_of_lt hks) (term_inSpan_val χ hj C.gates k I A)
    · exact inSpan_zero _ _ A

/-- The canonical term on the cut `A` lies in the span of the row components of the gates. -/
theorem canonTerm_inSpan (C : Circuit ι) (χ : ι → Fin j) (hj : 3 ≤ j) (A : Finset (Fin j)) :
    InSpan (cval C χ) C.size A (canonTerm C χ A) := by
  exact term_inSpan_run χ hj C Finset.univ A

end GwExponent.Algebra
