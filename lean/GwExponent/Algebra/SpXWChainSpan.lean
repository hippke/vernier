-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXWSupp
import GwExponent.Algebra.CircSpan

/-!
# Weighted chain terms are trains with bond dimension `≤ s` (SPINE2 Lemma 2.3 (c)) (package `SpXWChainSpan`)

Weighted analogue of `SpineChainSpan`: the chain term and every lower-level bond generator lie in the span of the
`s` generators `bondGenW wt C S rest h` (one per gate), tensored with functions of the rows outside `S`.
This is "the Markov budget per block is still `r_t ≤ s`".

Proof plan. Copy `SpineChainSpan` (proved): strong induction on the gate index, `inSpan_atom` / `mul_right` / `sum`
(CircSpan), with `spStopW`/`spMulW` in place of `spStop`/`spMul`; the weights only decide which factor is heavy.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

omit [Fintype ι] in
/-- The polarised input component depends only on the rows of its set (weighted copy of `polVar_rowsDep_aux`). -/
private theorem polVar_rowsDepW (i : ι) (I : Finset (Fin j)) : RowsDep I (polVar i I) := by
  intro w w' hw
  have e : (∃ k, I = {k} ∧ w k = i) ↔ (∃ k, I = {k} ∧ w' k = i) := by
    have key : ∀ (u u' : Fin j → ι), (∀ c ∈ I, u c = u' c) → (∃ k, I = {k} ∧ u k = i) →
        (∃ k, I = {k} ∧ u' k = i) := by
      rintro u u' huu ⟨k, hk, huk⟩
      have hkI : k ∈ I := by rw [hk]; exact mem_singleton_self k
      exact ⟨k, hk, (huu k hkI).symm.trans huk⟩
    exact ⟨key w w' hw, key w' w (fun c hc => (hw c hc).symm)⟩
  unfold polVar
  by_cases h : ∃ k, I = {k} ∧ w k = i
  · have h' : ∃ k, I = {k} ∧ w' k = i := e.mp h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ∃ k, I = {k} ∧ w' k = i := fun h' => h (e.mpr h')
    simp only [h, h', ↓reduceIte]

omit [Fintype ι] [DecidableEq ι] in
/-- The polarised constant component depends on no row (weighted copy). -/
private theorem polConst_rowsDepW (c : ℝ) (I : Finset (Fin j)) :
    RowsDep (ι := ι) I (polConst (ι := ι) c I) :=
  fun _ _ _ => rfl

/-- Components of an operand value depend only on their rows (weighted copy of `opd_fst_rowsDep`). -/
private theorem opd_fst_rowsDepW (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) (J : Finset (Fin j)) :
    RowsDep J (((spIW wt).opd ((spIW wt).pre gs k) a).1 J) := by
  cases a with
  | var i => exact polVar_rowsDepW i J
  | const c => exact polConst_rowsDepW c J
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · rw [spIW_val_fst]
      exact polI_val_rowsDep gs m J
    · exact fun _ _ _ => rfl

/-- The chain value of an operand vanishes when the next chain set is not inside the row set
(weighted copy of `opd_chain_supp`). -/
private theorem opd_chain_suppW (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) {S I : Finset (Fin j)}
    (hS : ¬ S ⊆ I) (n0 : ℕ) (rest : List (Finset (Fin j))) :
    ((spIW wt).opd ((spIW wt).pre gs k) a).2 I n0 (S :: rest) = 0 := by
  cases a with
  | var i => rfl
  | const c => rfl
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact spvW_val_supp wt gs m hS n0 rest
    · rfl

/-- The chain value of an operand lies in the span of the earlier gates (weighted copy of `opd_chain_span`).
The threshold of the bond values is the weight `w(S)`. -/
private theorem opd_chain_spanW (wt : Fin j → ℕ) (gs : List (Gate ι)) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) (k : ℕ)
    (IH : ∀ m < k, ∀ (I : Finset (Fin j)) (n0 : ℕ),
      InSpan (fun h _ => spv ((spIW wt).val gs h) S (wsum wt S) rest) m S
        (spv ((spIW wt).val gs m) I n0 (S :: rest)))
    (a : Opd ι) (I : Finset (Fin j)) (n0 : ℕ) :
    InSpan (fun h _ => spv ((spIW wt).val gs h) S (wsum wt S) rest) k S
      (((spIW wt).opd ((spIW wt).pre gs k) a).2 I n0 (S :: rest)) := by
  cases a with
  | var i => exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
  | const c => exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact inSpan_mono _ hm.le (IH m hm I n0)
    · exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)

/-- The stopping value `spv · S w(S) rest` of an operand is either zero or one earlier bond value
(weighted copy of `opd_stop`). -/
private theorem opd_stopW (wt : Fin j → ℕ) (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) {S : Finset (Fin j)}
    (hS : 2 ≤ S.card) (rest : List (Finset (Fin j))) :
    (∃ m < k, ∀ w, spv ((spIW wt).opd ((spIW wt).pre gs k) a) S (wsum wt S) rest w =
        spv ((spIW wt).val gs m) S (wsum wt S) rest w) ∨
      ∀ w, spv ((spIW wt).opd ((spIW wt).pre gs k) a) S (wsum wt S) rest w = 0 := by
  cases a with
  | var i =>
    right
    intro w
    cases rest with
    | nil => exact polVar_eq_zero i hS w
    | cons _ _ => rfl
  | const c =>
    right
    intro w
    cases rest with
    | nil => exact polConst_eq_zero c (Finset.card_pos.mp (show 0 < S.card by omega)) w
    | cons _ _ => rfl
  | gate m =>
    by_cases hm : m < k
    · rw [Interp.opd_pre_gate]
      simp only [hm, ↓reduceIte]
      exact Or.inl ⟨m, hm, fun w => rfl⟩
    · rw [Interp.opd_pre_gate]
      simp only [hm, ↓reduceIte]
      right
      intro w
      cases rest with
      | nil => rfl
      | cons _ _ => rfl

/-- One summand of a product at the chain level, left branch (weighted copy of `chain_summand_left`): the
stopping factor comes from `p`; the recursion test is `2 n0 < 3 w(I1)` and the stop test is `I1 = S`. -/
private theorem chain_summand_leftW (wt : Fin j → ℕ) (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (p q : SpVal ι j)
    (hqr : ∀ J, RowsDep J (q.1 J))
    (hps : ∀ (I : Finset (Fin j)) (n0 : ℕ), ¬ S ⊆ I → p.2 I n0 (S :: rest) = 0)
    (hp2 : ∀ (I : Finset (Fin j)) (n0 : ℕ), InSpan U k S (p.2 I n0 (S :: rest)))
    (hpA : (∃ m < k, ∀ w, spv p S (wsum wt S) rest w = U m S w) ∨ ∀ w, spv p S (wsum wt S) rest w = 0)
    (I I1 : Finset (Fin j)) (n0 : ℕ) :
    InSpan U k S (fun w => spStopW wt p I1 n0 S rest w * q.1 (I \ I1) w) := by
  by_cases hrec : 2 * n0 < 3 * wsum wt I1
  · simp only [spStopW, hrec, ↓reduceIte]
    by_cases hSI : S ⊆ I1
    · exact inSpan_mul_right U (hp2 I1 n0) (hqr (I \ I1))
        (Finset.disjoint_of_subset_left hSI Finset.disjoint_sdiff)
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [congrFun (hps I1 n0 hSI) w]
  · simp only [spStopW, hrec, ↓reduceIte]
    by_cases hI1 : I1 = S
    · simp only [hI1, ↓reduceIte]
      have hsub : I \ S ⊆ Sᶜ := fun x hx => Finset.mem_compl.mpr (fun hxS => (Finset.mem_sdiff.mp hx).2 hxS)
      rcases hpA with ⟨m, hm, heq⟩ | hz
      · refine inSpan_congr U (inSpan_atom U hm (rowsDep_mono hsub (hqr (I \ S)))) (fun w => ?_)
        rw [heq w]
      · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
        simp [hz w]
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [hI1]

/-- One summand of a product at the chain level, right branch (weighted copy of `chain_summand_right`): the
stopping factor comes from `q`; the recursion test is `2 n0 < 3 w(I \ I1)`. -/
private theorem chain_summand_rightW (wt : Fin j → ℕ) (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (p q : SpVal ι j)
    (hpr : ∀ J, RowsDep J (p.1 J))
    (hqs : ∀ (I : Finset (Fin j)) (n0 : ℕ), ¬ S ⊆ I → q.2 I n0 (S :: rest) = 0)
    (hq2 : ∀ (I : Finset (Fin j)) (n0 : ℕ), InSpan U k S (q.2 I n0 (S :: rest)))
    (hqA : (∃ m < k, ∀ w, spv q S (wsum wt S) rest w = U m S w) ∨ ∀ w, spv q S (wsum wt S) rest w = 0)
    (I I1 : Finset (Fin j)) (n0 : ℕ) :
    InSpan U k S (fun w => p.1 I1 w * spStopW wt q (I \ I1) n0 S rest w) := by
  by_cases hrec : 2 * n0 < 3 * wsum wt (I \ I1)
  · simp only [spStopW, hrec, ↓reduceIte]
    by_cases hSJ : S ⊆ I \ I1
    · exact inSpan_mul_left U (hq2 (I \ I1) n0) (hpr I1)
        (Finset.disjoint_of_subset_left hSJ Finset.sdiff_disjoint)
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [congrFun (hqs (I \ I1) n0 hSJ) w]
  · simp only [spStopW, hrec, ↓reduceIte]
    by_cases hJS : I \ I1 = S
    · simp only [hJS, ↓reduceIte]
      have hsub : I1 ⊆ Sᶜ := by
        intro x hx
        apply Finset.mem_compl.mpr
        intro hxS
        rw [← hJS] at hxS
        exact (Finset.mem_sdiff.mp hxS).2 hx
      rcases hqA with ⟨m, hm, heq⟩ | hz
      · refine inSpan_congr U (inSpan_atom U hm (rowsDep_mono hsub (hpr I1))) (fun w => ?_)
        rw [heq w, mul_comm]
      · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
        simp [hz w]
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [hJS]

/-- Weighted chain values of gate `k` lie in the span of the weighted bond values of the earlier gates
(weighted copy of `chain_inSpan_gen`). -/
private theorem chain_inSpan_genW (wt : Fin j → ℕ) (gs : List (Gate ι)) (S : Finset (Fin j)) (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) (k : ℕ) :
    ∀ (I : Finset (Fin j)) (n0 : ℕ),
      InSpan (fun h _ => spv ((spIW wt).val gs h) S (wsum wt S) rest) k S
        (spv ((spIW wt).val gs k) I n0 (S :: rest)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I n0
    by_cases hk : gs.length ≤ k
    · rw [Interp.val_of_le (spIW wt) gs hk]
      exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
    · rw [Interp.val_eq_step (spIW wt) gs (Nat.lt_of_not_le hk)]
      generalize gs[k]'(Nat.lt_of_not_le hk) = g
      cases g with
      | add a b =>
        exact inSpan_add _ (opd_chain_spanW wt gs S rest k ih a I n0)
          (opd_chain_spanW wt gs S rest k ih b I n0)
      | mul a b =>
        change InSpan _ k S (spv (spMulW wt ((spIW wt).opd ((spIW wt).pre gs k) a)
          ((spIW wt).opd ((spIW wt).pre gs k) b)) I n0 (S :: rest))
        refine inSpan_sum _ I.powerset (fun I1 w =>
          if wsum wt (I \ I1) ≤ wsum wt I1 then spStopW wt ((spIW wt).opd ((spIW wt).pre gs k) a) I1 n0 S rest w *
              ((spIW wt).opd ((spIW wt).pre gs k) b).1 (I \ I1) w
          else ((spIW wt).opd ((spIW wt).pre gs k) a).1 I1 w *
              spStopW wt ((spIW wt).opd ((spIW wt).pre gs k) b) (I \ I1) n0 S rest w) (fun I1 _ => ?_)
        by_cases hle : wsum wt (I \ I1) ≤ wsum wt I1
        · refine inSpan_congr _ (chain_summand_leftW wt _ k S rest _ _
            (fun J => opd_fst_rowsDepW wt gs k b J)
            (fun I' n0' hSI => opd_chain_suppW wt gs k a hSI n0' rest)
            (fun I' n0' => opd_chain_spanW wt gs S rest k ih a I' n0')
            (opd_stopW wt gs k a hS rest) I I1 n0) (fun w => by simp [hle])
        · refine inSpan_congr _ (chain_summand_rightW wt _ k S rest _ _
            (fun J => opd_fst_rowsDepW wt gs k a J)
            (fun I' n0' hSI => opd_chain_suppW wt gs k b hSI n0' rest)
            (fun I' n0' => opd_chain_spanW wt gs S rest k ih b I' n0')
            (opd_stopW wt gs k b hS rest) I I1 n0) (fun w => by simp [hle])

theorem chain_inSpan_valW (wt : Fin j → ℕ) (C : Circuit ι) (k : ℕ) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) (I : Finset (Fin j)) (n0 : ℕ) :
    InSpan (fun h _ => bondGenW wt C S rest h) k S (spv ((spIW wt).val C.gates k) I n0 (S :: rest)) := by
  exact chain_inSpan_genW wt C.gates S hS rest k I n0

theorem chainTermW_inSpan (wt : Fin j → ℕ) (C : Circuit ι) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) :
    InSpan (fun h _ => bondGenW wt C S rest h) C.size S (chainTermW wt C (S :: rest)) := by
  unfold chainTermW
  rw [Interp.run_eq_opd]
  generalize hO : C.out = o
  cases o with
  | var i => exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)
  | const c => exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact inSpan_mono _ (Nat.le_of_lt hm) (chain_inSpan_valW wt C m hS rest univ (wsum wt univ))
    · exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)

theorem bondGenW_inSpan (wt : Fin j → ℕ) (C : Circuit ι) (S' : Finset (Fin j)) {S : Finset (Fin j)}
    (hS : 2 ≤ S.card) (rest : List (Finset (Fin j))) (g : ℕ) :
    InSpan (fun h _ => bondGenW wt C S rest h) C.size S (bondGenW wt C S' (S :: rest) g) := by
  by_cases hg : g ≤ C.size
  · exact inSpan_mono _ hg (chain_inSpan_valW wt C g hS rest S' (wsum wt S'))
  · unfold bondGenW
    rw [Interp.val_of_le (spIW wt) C.gates (Nat.lt_of_not_le hg).le]
    exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)

theorem bondGenW_rowsDep (wt : Fin j → ℕ) (C : Circuit ι) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
    (g : ℕ) : RowsDep S (bondGenW wt C S rest g) := by
  unfold bondGenW
  exact spvW_val_rowsDep wt C.gates g S (wsum wt S) rest

end GwExponent.Algebra
