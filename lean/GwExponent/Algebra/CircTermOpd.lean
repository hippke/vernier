-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircTermSupp
import GwExponent.Algebra.CircSpan

/-!
# Term semantics: facts about operand values (package `CircTermOpd`)

For the operand `a` of gate `k`, read from the prefix `pre gs k` of the term semantics, with
`U h A = (compI χ).val gs h A` (the row-`A` component of gate `h`):
* its component at a row set with at least 2 rows is `0` (a leaf, or an invalid reference) or the component
  `U k' I₁` of an earlier gate `k' < k`;
* its components depend only on their rows; its terms vanish off (large `I`, `A ⊆ I`, `A` balanced);
* if the terms of all earlier gates lie in the span (`InSpan U k'`), so do the operand's terms (`InSpan U k`).

Proof plan. In every lemma `cases a`.
* `var i` / `const c`: the value is `(compMap χ (sqI.var i), 0)` resp. `(compMap χ (sqI.const c), 0)`
  (unfold `Interp.opd`, `termI`). Components: `compMap_var_eq_zero` / `compMap_const_eq_zero`
  (`2 ≤ card` gives nonempty, `Finset.card_pos`), `rowsDep_compMap` (CircRows). Terms: `0`, `inSpan_zero`.
* `gate k'`: `Interp.opd_pre_gate` (CircInterp): the value is `val gs k'` if `k' < k`, else `zero`
  (`zero = (0, 0)`: components `0`, terms `0`). For `k' < k`: components via `termI_fst_val` (CircTermSupp)
  give `U k' I₁` (right disjunct), rows via `compI_val_rowsDep`, support via `termI_supp_val`,
  span via the hypothesis at `k'` and `inSpan_mono` (CircSpan, `k' ≤ k`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem opd_fst (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) (I1 : Finset (Fin j))
    (hI1 : 2 ≤ I1.card) :
    ((termI χ).opd ((termI χ).pre gs k) a).1 I1 = 0 ∨
      ∃ k' < k, ((termI χ).opd ((termI χ).pre gs k) a).1 I1 = (compI χ).val gs k' I1 := by
  cases a with
  | var i =>
    left
    exact compMap_var_eq_zero χ i hI1
  | const c =>
    left
    exact compMap_const_eq_zero χ c (Finset.card_pos.mp (by omega))
  | gate k' =>
    rw [Interp.opd_pre_gate]
    split_ifs with hk
    · right
      refine ⟨k', hk, ?_⟩
      rw [termI_fst_val]
    · left
      rfl

theorem opd_rows (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) (I : Finset (Fin j)) :
    RowsDep I (((termI χ).opd ((termI χ).pre gs k) a).1 I) := by
  cases a with
  | var i => exact rowsDep_compMap χ (sqI.var i) I
  | const c => exact rowsDep_compMap χ (sqI.const c) I
  | gate k' =>
    rw [Interp.opd_pre_gate]
    split_ifs with hk
    · rw [termI_fst_val]
      exact compI_val_rowsDep χ gs k' I
    · exact fun _ _ _ => rfl

theorem opd_supp (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) (I A : Finset (Fin j))
    (h : ¬ (Large j I ∧ A ⊆ I ∧ Balanced A)) :
    ((termI χ).opd ((termI χ).pre gs k) a).2 I A = 0 := by
  cases a with
  | var i => rfl
  | const c => rfl
  | gate k' =>
    rw [Interp.opd_pre_gate]
    split_ifs with hk
    · exact termI_supp_val χ gs k' I A h
    · rfl

theorem opd_snd (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ)
    (IH : ∀ k' < k, ∀ I A, InSpan (fun h B => (compI χ).val gs h B) k' A (((termI χ).val gs k').2 I A))
    (a : Opd ι) (I A : Finset (Fin j)) :
    InSpan (fun h B => (compI χ).val gs h B) k A (((termI χ).opd ((termI χ).pre gs k) a).2 I A) := by
  cases a with
  | var i => exact inSpan_congr _ (inSpan_zero _ k A) (fun _ => rfl)
  | const c => exact inSpan_congr _ (inSpan_zero _ k A) (fun _ => rfl)
  | gate k' =>
    rw [Interp.opd_pre_gate]
    split_ifs with hk
    · exact inSpan_mono _ hk.le (IH k' hk I A)
    · exact inSpan_congr _ (inSpan_zero _ k A) (fun _ => rfl)

end GwExponent.Algebra
