-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs
import GwExponent.Algebra.SpineChainSupp

/-!
# Weighted chain semantics: components and row support (package `SpXWSupp`)

Source: SPINE2.md Lemma 2.3 ("MLS's proof word for word, with sizes replaced by weights"). Weighted analogue of
`SpineChainSupp`: the first component of `spIW wt` is Spine's `polI`, chain values depend only on their row set,
and vanish unless the chain's first set is inside the row set.

Proof plan. Copy `SpineChainSupp` (proved) with `spI ↦ spIW wt`, `spMul ↦ spMulW wt`, `spStop ↦ spStopW wt`:
`spIW_val_fst` by `Interp.val_map`/`run_map` with `Prod.fst` (the first components of `spMulW` and `spMul` are both
`rconv`); `spvW_val_rowsDep` and `spvW_val_supp` by the same `val_induction` with the combined row/support predicate
(the weights enter only through `if` conditions, which the predicate ignores).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-! Helpers for the weighted chain semantics (copies of the `SpineChainSupp` helpers, with `spStop` replaced by
`spStopW wt`; the weights only enter through `if` conditions on row sets, which the row predicates ignore). -/

/-- A polarised input is row-dependent on every row set: `polVar i I` reads only the row of a singleton `I`. -/
private theorem polVar_rowsDepW (i : ι) (I : Finset (Fin j)) : RowsDep I (polVar i I) := by
  intro w w' hw
  have hiff : (∃ k, I = {k} ∧ w k = i) ↔ (∃ k, I = {k} ∧ w' k = i) := by
    constructor
    · rintro ⟨k, hk, hwk⟩
      exact ⟨k, hk, (hw k (by rw [hk]; exact Finset.mem_singleton_self k)).symm.trans hwk⟩
    · rintro ⟨k, hk, hwk⟩
      exact ⟨k, hk, (hw k (by rw [hk]; exact Finset.mem_singleton_self k)).trans hwk⟩
  unfold polVar
  by_cases h : ∃ k, I = {k} ∧ w k = i
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- A polarised constant is independent of the word. -/
private theorem polConst_rowsDepW (c : ℝ) (I : Finset (Fin j)) : RowsDep I (polConst (ι := ι) c I) :=
  fun _ _ _ => rfl

/-- Invariant of the weighted chain semantics: the component and the chain values are row-dependent, and a chain
value whose first chain set `S` is not inside `I` vanishes. -/
private def SpWGood (v : SpVal ι j) : Prop :=
  (∀ I : Finset (Fin j), RowsDep I (v.1 I)) ∧
  (∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))),
      RowsDep I (v.2 I n0 (S :: rest))) ∧
  (∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))),
      ¬ S ⊆ I → v.2 I n0 (S :: rest) = 0)

/-- Every chain value of a good element is row-dependent. -/
private theorem spvW_good_rowsDep {v : SpVal ι j} (hv : SpWGood v) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) : RowsDep I (spv v I n0 ch) := by
  cases ch with
  | nil => exact hv.1 I
  | cons S rest => exact hv.2.1 I n0 S rest

/-- The heavy-factor contribution `spStopW` is row-dependent on its row set `H`. -/
private theorem spStopW_rowsDep {wt : Fin j → ℕ} {p : SpVal ι j} (hp : SpWGood p) (H : Finset (Fin j)) (n0 : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) : RowsDep H (spStopW wt p H n0 S rest) := by
  intro w w' hw
  unfold spStopW
  split_ifs with h1 h2
  · exact hp.2.1 H n0 S rest w w' hw
  · subst h2
    exact spvW_good_rowsDep hp _ _ rest w w' hw
  · rfl

/-- If `S ⊄ H`, the heavy-factor contribution `spStopW` at `H` vanishes. -/
private theorem spStopW_eq_zero {wt : Fin j → ℕ} {p : SpVal ι j} (hp : SpWGood p) {H : Finset (Fin j)} (n0 : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (hH : ¬ S ⊆ H) (w : Fin j → ι) :
    spStopW wt p H n0 S rest w = 0 := by
  unfold spStopW
  split_ifs with h1 h2
  · exact congrFun (hp.2.2 H n0 S rest hH) w
  · exfalso
    subst h2
    exact hH (Finset.Subset.refl _)
  · rfl

/-- The zero of the weighted chain semantics is good. -/
private theorem spIW_zero_good (wt : Fin j → ℕ) : SpWGood ((spIW (ι := ι) wt).zero) := by
  refine ⟨fun I w w' _ => rfl, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- The inputs of the weighted chain semantics are good. -/
private theorem spIW_var_good (wt : Fin j → ℕ) (i : ι) : SpWGood ((spIW (ι := ι) wt).var i) := by
  refine ⟨fun I => polVar_rowsDepW i I, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- The constants of the weighted chain semantics are good. -/
private theorem spIW_const_good (wt : Fin j → ℕ) (c : ℝ) : SpWGood ((spIW (ι := ι) wt).const c) := by
  refine ⟨fun I => polConst_rowsDepW c I, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- Sums of good elements are good. -/
private theorem spIW_add_good (wt : Fin j → ℕ) (a b : SpVal ι j) (ha : SpWGood a) (hb : SpWGood b) :
    SpWGood ((spIW (ι := ι) wt).add a b) := by
  refine ⟨fun I w w' hw => ?_, fun I n0 S rest w w' hw => ?_, fun I n0 S rest hS => ?_⟩
  · show a.1 I w + b.1 I w = a.1 I w' + b.1 I w'
    rw [ha.1 I w w' hw, hb.1 I w w' hw]
  · show a.2 I n0 (S :: rest) w + b.2 I n0 (S :: rest) w = a.2 I n0 (S :: rest) w' + b.2 I n0 (S :: rest) w'
    rw [ha.2.1 I n0 S rest w w' hw, hb.2.1 I n0 S rest w w' hw]
  · funext w
    show a.2 I n0 (S :: rest) w + b.2 I n0 (S :: rest) w = 0
    rw [ha.2.2 I n0 S rest hS, hb.2.2 I n0 S rest hS]
    simp

/-- Products of good elements are good: each summand of the row convolution splits on `I1 ⊆ I`, and the weight
conditions `wsum wt (I \ I1) ≤ wsum wt I1` are conditions on row sets only, so they do not affect the predicate. -/
private theorem spIW_mul_good (wt : Fin j → ℕ) (a b : SpVal ι j) (ha : SpWGood a) (hb : SpWGood b) :
    SpWGood ((spIW (ι := ι) wt).mul a b) := by
  refine ⟨fun I w w' hw => ?_, fun I n0 S rest w w' hw => ?_, fun I n0 S rest hS => ?_⟩
  · show ∑ I1 ∈ I.powerset, a.1 I1 w * b.1 (I \ I1) w = ∑ I1 ∈ I.powerset, a.1 I1 w' * b.1 (I \ I1) w'
    apply Finset.sum_congr rfl
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    rw [rowsDep_mono hsub (ha.1 I1) w w' hw, rowsDep_mono Finset.sdiff_subset (hb.1 (I \ I1)) w w' hw]
  · show (∑ I1 ∈ I.powerset, (if wsum wt (I \ I1) ≤ wsum wt I1 then spStopW wt a I1 n0 S rest w * b.1 (I \ I1) w
        else a.1 I1 w * spStopW wt b (I \ I1) n0 S rest w)) =
      ∑ I1 ∈ I.powerset, (if wsum wt (I \ I1) ≤ wsum wt I1 then spStopW wt a I1 n0 S rest w' * b.1 (I \ I1) w'
        else a.1 I1 w' * spStopW wt b (I \ I1) n0 S rest w')
    apply Finset.sum_congr rfl
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    split_ifs
    · rw [rowsDep_mono hsub (spStopW_rowsDep (wt := wt) ha I1 n0 S rest) w w' hw,
        rowsDep_mono Finset.sdiff_subset (hb.1 (I \ I1)) w w' hw]
    · rw [rowsDep_mono hsub (ha.1 I1) w w' hw,
        rowsDep_mono Finset.sdiff_subset (spStopW_rowsDep (wt := wt) hb (I \ I1) n0 S rest) w w' hw]
  · funext w
    show (∑ I1 ∈ I.powerset, (if wsum wt (I \ I1) ≤ wsum wt I1 then spStopW wt a I1 n0 S rest w * b.1 (I \ I1) w
        else a.1 I1 w * spStopW wt b (I \ I1) n0 S rest w)) = 0
    apply Finset.sum_eq_zero
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    have h1 : ¬ S ⊆ I1 := fun h => hS (Finset.Subset.trans h hsub)
    have h2 : ¬ S ⊆ I \ I1 := fun h => hS (Finset.Subset.trans h Finset.sdiff_subset)
    split_ifs
    · rw [spStopW_eq_zero (wt := wt) ha n0 S rest h1 w, zero_mul]
    · rw [spStopW_eq_zero (wt := wt) hb n0 S rest h2 w, mul_zero]

/-- Every value of the weighted chain semantics at a `val` is good. -/
private theorem spIW_val_good (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) :
    SpWGood ((spIW (ι := ι) wt).val gs k) :=
  Interp.val_induction (spIW (ι := ι) wt) SpWGood (spIW_zero_good wt) (spIW_var_good wt) (spIW_const_good wt)
    (spIW_add_good wt) (spIW_mul_good wt) gs k

theorem spIW_val_fst (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) :
    ((spIW wt).val gs k).1 = (polI j).val gs k := by
  exact (Interp.val_map (spIW wt) (polI j) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl gs k).symm

theorem spIW_run_fst (wt : Fin j → ℕ) (C : Circuit ι) : ((spIW wt).run C).1 = (polI j).run C := by
  exact (Interp.run_map (spIW wt) (polI j) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl C).symm

theorem spvW_val_rowsDep (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) : RowsDep I (spv ((spIW wt).val gs k) I n0 ch) := by
  exact spvW_good_rowsDep (spIW_val_good wt gs k) I n0 ch

theorem spvW_val_supp (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) {I S : Finset (Fin j)} (hS : ¬ S ⊆ I)
    (n0 : ℕ) (rest : List (Finset (Fin j))) : spv ((spIW wt).val gs k) I n0 (S :: rest) = 0 := by
  exact (spIW_val_good wt gs k).2.2 I n0 S rest hS

end GwExponent.Algebra
