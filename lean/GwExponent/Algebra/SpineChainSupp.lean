-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs
import GwExponent.Algebra.CircInterp
import GwExponent.Algebra.CircRows

/-!
# Chain semantics: components, row dependence, support (package `SpineChainSupp`)

* The first component of the chain semantics is the polarised component semantics (`spI_val_fst`).
* Every chain value at the row set `I` depends only on the rows in `I` (`spv_val_rowsDep`).
* A chain value at `I` whose next chain set `S` is not inside `I` vanishes (`spv_val_supp`).
* Inputs and constants have zero components on row sets with `≥ 2` resp. `≥ 1` rows.

Proof plan. `spI_val_fst`, `spI_run_fst`: `Interp.val_map`/`run_map` with `φ = Prod.fst` (all five obligations `rfl`
after unfolding `spI`, `spMul`, `polI`). Row dependence and support: `Interp.val_induction` with the predicate
`P v := (∀ I, RowsDep I (v.1 I)) ∧ (∀ I n0 ch, RowsDep I (spv v I n0 ch)) ∧ (∀ I n0 S rest, ¬ S ⊆ I → v.2 I n0 (S :: rest) = 0)`.
Product step: every summand of `rconv`/`spMul` is a product of functions depending on rows `I1 ⊆ I` and `I \ I1 ⊆ I`
(`rowsDep_mono`, `rowsDep_mul`, CircRows); `spStop` at `H ⊆ I` depends on rows `H`; support: if `S ⊄ I` then
`S ⊄ I1` and `S ≠ I1` for every `I1 ⊆ I`. Inputs: `polVar` at a singleton depends on that row; `polVar_eq_zero`
by `Finset.card_eq_one`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- A polarised input vanishes on every row set with at least two rows (it is supported on singletons). -/
theorem polVar_eq_zero (i : ι) {I : Finset (Fin j)} (hI : 2 ≤ I.card) (w : Fin j → ι) : polVar i I w = 0 := by
  have h : ¬ ∃ k, I = {k} ∧ w k = i := by
    rintro ⟨k, hk, _⟩
    rw [hk, Finset.card_singleton] at hI
    omega
  unfold polVar
  rw [if_neg h]

/-- A polarised constant vanishes on every nonempty row set. -/
theorem polConst_eq_zero (c : ℝ) {I : Finset (Fin j)} (hI : I.Nonempty) (w : Fin j → ι) :
    polConst c I w = 0 := by
  have h : ¬ I = ∅ := hI.ne_empty
  unfold polConst
  rw [if_neg h]

/-- The first component of the chain semantics is the polarised component semantics. -/
theorem spI_val_fst (gs : List (Gate ι)) (k : ℕ) : ((spI j).val gs k).1 = (polI j).val gs k := by
  exact (Interp.val_map (spI j) (polI j) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl gs k).symm

/-- The first component of the run of the chain semantics is the polarised run. -/
theorem spI_run_fst (C : Circuit ι) : ((spI j).run C).1 = (polI j).run C := by
  exact (Interp.run_map (spI j) (polI j) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl C).symm

/-! Helpers for row dependence and support. -/

/-- A polarised input is row-dependent on every row set: `polVar i I` reads only the row of a singleton `I`. -/
private theorem polVar_rowsDep (i : ι) (I : Finset (Fin j)) : RowsDep I (polVar i I) := by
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
private theorem polConst_rowsDep (c : ℝ) (I : Finset (Fin j)) : RowsDep I (polConst (ι := ι) c I) :=
  fun _ _ _ => rfl

/-- Invariant of the chain semantics: the component and the chain values are row-dependent, and a chain value
whose first chain set `S` is not inside `I` vanishes. -/
private def SpGood (v : SpVal ι j) : Prop :=
  (∀ I : Finset (Fin j), RowsDep I (v.1 I)) ∧
  (∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))),
      RowsDep I (v.2 I n0 (S :: rest))) ∧
  (∀ (I : Finset (Fin j)) (n0 : ℕ) (S : Finset (Fin j)) (rest : List (Finset (Fin j))),
      ¬ S ⊆ I → v.2 I n0 (S :: rest) = 0)

/-- Every chain value of a good element is row-dependent. -/
private theorem spv_good_rowsDep {v : SpVal ι j} (hv : SpGood v) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) : RowsDep I (spv v I n0 ch) := by
  cases ch with
  | nil => exact hv.1 I
  | cons S rest => exact hv.2.1 I n0 S rest

/-- The heavy-factor contribution `spStop` is row-dependent on its row set `H`. -/
private theorem spStop_rowsDep {p : SpVal ι j} (hp : SpGood p) (H : Finset (Fin j)) (n0 : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) : RowsDep H (spStop p H n0 S rest) := by
  intro w w' hw
  unfold spStop
  split_ifs with h1 h2
  · exact hp.2.1 H n0 S rest w w' hw
  · subst h2
    exact spv_good_rowsDep hp _ _ rest w w' hw
  · rfl

/-- If `S ⊄ H`, the heavy-factor contribution `spStop` at `H` vanishes. -/
private theorem spStop_eq_zero {p : SpVal ι j} (hp : SpGood p) {H : Finset (Fin j)} (n0 : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (hH : ¬ S ⊆ H) (w : Fin j → ι) :
    spStop p H n0 S rest w = 0 := by
  unfold spStop
  split_ifs with h1 h2
  · exact congrFun (hp.2.2 H n0 S rest hH) w
  · exfalso
    subst h2
    exact hH (Finset.Subset.refl _)
  · rfl

/-- The zero of the chain semantics is good. -/
private theorem spI_zero_good : SpGood ((spI (ι := ι) j).zero) := by
  refine ⟨fun I w w' _ => rfl, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- The inputs of the chain semantics are good. -/
private theorem spI_var_good (i : ι) : SpGood ((spI (ι := ι) j).var i) := by
  refine ⟨fun I => polVar_rowsDep i I, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- The constants of the chain semantics are good. -/
private theorem spI_const_good (c : ℝ) : SpGood ((spI (ι := ι) j).const c) := by
  refine ⟨fun I => polConst_rowsDep c I, fun I n0 S rest w w' _ => rfl, fun I n0 S rest _ => ?_⟩
  funext w
  rfl

/-- Sums of good elements are good. -/
private theorem spI_add_good (a b : SpVal ι j) (ha : SpGood a) (hb : SpGood b) :
    SpGood ((spI (ι := ι) j).add a b) := by
  refine ⟨fun I w w' hw => ?_, fun I n0 S rest w w' hw => ?_, fun I n0 S rest hS => ?_⟩
  · show a.1 I w + b.1 I w = a.1 I w' + b.1 I w'
    rw [ha.1 I w w' hw, hb.1 I w w' hw]
  · show a.2 I n0 (S :: rest) w + b.2 I n0 (S :: rest) w = a.2 I n0 (S :: rest) w' + b.2 I n0 (S :: rest) w'
    rw [ha.2.1 I n0 S rest w w' hw, hb.2.1 I n0 S rest w w' hw]
  · funext w
    show a.2 I n0 (S :: rest) w + b.2 I n0 (S :: rest) w = 0
    rw [ha.2.2 I n0 S rest hS, hb.2.2 I n0 S rest hS]
    simp

/-- Products of good elements are good: each summand of the row convolution splits on `I1 ⊆ I`. -/
private theorem spI_mul_good (a b : SpVal ι j) (ha : SpGood a) (hb : SpGood b) :
    SpGood ((spI (ι := ι) j).mul a b) := by
  refine ⟨fun I w w' hw => ?_, fun I n0 S rest w w' hw => ?_, fun I n0 S rest hS => ?_⟩
  · show ∑ I1 ∈ I.powerset, a.1 I1 w * b.1 (I \ I1) w = ∑ I1 ∈ I.powerset, a.1 I1 w' * b.1 (I \ I1) w'
    apply Finset.sum_congr rfl
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    rw [rowsDep_mono hsub (ha.1 I1) w w' hw, rowsDep_mono Finset.sdiff_subset (hb.1 (I \ I1)) w w' hw]
  · show (∑ I1 ∈ I.powerset, (if (I \ I1).card ≤ I1.card then spStop a I1 n0 S rest w * b.1 (I \ I1) w
        else a.1 I1 w * spStop b (I \ I1) n0 S rest w)) =
      ∑ I1 ∈ I.powerset, (if (I \ I1).card ≤ I1.card then spStop a I1 n0 S rest w' * b.1 (I \ I1) w'
        else a.1 I1 w' * spStop b (I \ I1) n0 S rest w')
    apply Finset.sum_congr rfl
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    split_ifs
    · rw [rowsDep_mono hsub (spStop_rowsDep ha I1 n0 S rest) w w' hw,
        rowsDep_mono Finset.sdiff_subset (hb.1 (I \ I1)) w w' hw]
    · rw [rowsDep_mono hsub (ha.1 I1) w w' hw,
        rowsDep_mono Finset.sdiff_subset (spStop_rowsDep hb (I \ I1) n0 S rest) w w' hw]
  · funext w
    show (∑ I1 ∈ I.powerset, (if (I \ I1).card ≤ I1.card then spStop a I1 n0 S rest w * b.1 (I \ I1) w
        else a.1 I1 w * spStop b (I \ I1) n0 S rest w)) = 0
    apply Finset.sum_eq_zero
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    have h1 : ¬ S ⊆ I1 := fun h => hS (Finset.Subset.trans h hsub)
    have h2 : ¬ S ⊆ I \ I1 := fun h => hS (Finset.Subset.trans h Finset.sdiff_subset)
    split_ifs
    · rw [spStop_eq_zero ha n0 S rest h1 w, zero_mul]
    · rw [spStop_eq_zero hb n0 S rest h2 w, mul_zero]

/-- Every value of the chain semantics at a `val` is good. -/
private theorem spI_val_good (gs : List (Gate ι)) (k : ℕ) : SpGood ((spI (ι := ι) j).val gs k) :=
  Interp.val_induction (spI (ι := ι) j) SpGood spI_zero_good spI_var_good spI_const_good spI_add_good spI_mul_good gs k

/-- Every value of the chain semantics at a `run` is good. -/
private theorem spI_run_good (C : Circuit ι) : SpGood ((spI (ι := ι) j).run C) :=
  Interp.run_induction (spI (ι := ι) j) SpGood spI_zero_good spI_var_good spI_const_good spI_add_good spI_mul_good C

theorem polI_val_rowsDep (gs : List (Gate ι)) (k : ℕ) (I : Finset (Fin j)) :
    RowsDep I ((polI j).val gs k I) := by
  rw [← spI_val_fst gs k]
  exact (spI_val_good gs k).1 I

theorem spv_val_rowsDep (gs : List (Gate ι)) (k : ℕ) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) : RowsDep I (spv ((spI j).val gs k) I n0 ch) := by
  exact spv_good_rowsDep (spI_val_good gs k) I n0 ch

theorem spv_run_rowsDep (C : Circuit ι) (I : Finset (Fin j)) (n0 : ℕ) (ch : List (Finset (Fin j))) :
    RowsDep I (spv ((spI j).run C) I n0 ch) := by
  exact spv_good_rowsDep (spI_run_good C) I n0 ch

theorem spv_val_supp (gs : List (Gate ι)) (k : ℕ) {I S : Finset (Fin j)} (hS : ¬ S ⊆ I) (n0 : ℕ)
    (rest : List (Finset (Fin j))) : spv ((spI j).val gs k) I n0 (S :: rest) = 0 := by
  exact (spI_val_good gs k).2.2 I n0 S rest hS

end GwExponent.Algebra
