-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineChainSupp
import GwExponent.Algebra.CircSpan

/-!
# Nested bond spaces of the spine chains (package `SpineChainSpan`, MLS Lemma 3.1 (c))

For a chain level with row set `S` (`|S| ≥ 2`) and lower chain `rest`, every chain value with next set `S` lies in
`span{A_h : h < k} ⊗ (rows outside S)`, where `A_h = bondGen C S rest h` (Circ's `InSpan`). Consequences:
`T_{S :: rest} ∈ span{A_h : h < s} ⊗ …` and `A^{c,t}_g ∈ span{A^{c,t+1}_h} ⊗ …` with `s` = number of gates. Hence
`dim W_{c,t} ≤ s` and the nesting `W_{c,t} ⊆ W_{c,t+1} ⊗ (R^{2n})^{⊗(S_t \ S_{t+1})}`.

Proof plan. As `CircTermRank.term_inSpan_val`: strong induction on the gate index `k`
(`Interp.val_eq_step`, `Interp.val_of_le`). Add gate: `inSpan_add`, `inSpan_mono`. Mul gate: unfold `spMul` on
`S :: rest`, `inSpan_sum` over `I1`; each summand is `spStop p H n0 S rest · q.1 (I \ H)` (or mirrored):
* recursion branch (`3|H| > 2 n0`): if `S ⊆ H`, the IH for the operand (a gate `k' < k`, or an input/constant whose
  chain values are `0`: `inSpan_zero`) times `q.1 (I \ H)`, which depends on rows `I \ H`, disjoint from `S`
  (`inSpan_mul_right`, `polI_val_rowsDep`/`spI_val_fst`); if `S ⊄ H` the value is `0` (`spv_val_supp`);
* stop branch: `H = S`; the factor `spv p S |S| rest` is `A_{k'}` for an operand `gate k'` with `k' < k`
  (`Interp.opd_pre_gate`; `inSpan_atom`), and `0` for inputs/constants (`polVar_eq_zero` with `|S| ≥ 2`,
  `polConst_eq_zero`) or invalid references.
`chainTerm_inSpan`, `bondGen_inSpan`: the `run`/`val` instances with `inSpan_mono` (`k ≤ C.size`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

omit [Fintype ι] in
/-- The polarised input component depends only on the rows of its set: it is nonzero only on a singleton
`I = {k}`, and then only through `w k`. -/
private theorem polVar_rowsDep_aux (i : ι) (I : Finset (Fin j)) : RowsDep I (polVar i I) := by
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
/-- The polarised constant component depends on no row. -/
private theorem polConst_rowsDep_aux (c : ℝ) (I : Finset (Fin j)) :
    RowsDep (ι := ι) I (polConst (ι := ι) c I) :=
  fun _ _ _ => rfl

/-- Components of an operand value depend only on their rows. -/
private theorem opd_fst_rowsDep (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) (J : Finset (Fin j)) :
    RowsDep J (((spI j).opd ((spI j).pre gs k) a).1 J) := by
  cases a with
  | var i => exact polVar_rowsDep_aux i J
  | const c => exact polConst_rowsDep_aux c J
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · rw [spI_val_fst]
      exact polI_val_rowsDep gs m J
    · exact fun _ _ _ => rfl

/-- The chain value of an operand vanishes when the next chain set is not inside the row set. -/
private theorem opd_chain_supp (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) {S I : Finset (Fin j)}
    (hS : ¬ S ⊆ I) (n0 : ℕ) (rest : List (Finset (Fin j))) :
    ((spI j).opd ((spI j).pre gs k) a).2 I n0 (S :: rest) = 0 := by
  cases a with
  | var i => rfl
  | const c => rfl
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact spv_val_supp gs m hS n0 rest
    · rfl

/-- The chain value of an operand lies in the span of the earlier gates (induction hypothesis). -/
private theorem opd_chain_span (gs : List (Gate ι)) (S : Finset (Fin j)) (rest : List (Finset (Fin j)))
    (k : ℕ)
    (IH : ∀ m < k, ∀ (I : Finset (Fin j)) (n0 : ℕ),
      InSpan (fun h _ => spv ((spI j).val gs h) S S.card rest) m S (spv ((spI j).val gs m) I n0 (S :: rest)))
    (a : Opd ι) (I : Finset (Fin j)) (n0 : ℕ) :
    InSpan (fun h _ => spv ((spI j).val gs h) S S.card rest) k S
      (((spI j).opd ((spI j).pre gs k) a).2 I n0 (S :: rest)) := by
  cases a with
  | var i => exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
  | const c => exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact inSpan_mono _ hm.le (IH m hm I n0)
    · exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)

/-- The stopping value `spv · S |S| rest` of an operand is either zero or one earlier bond value. -/
private theorem opd_stop (gs : List (Gate ι)) (k : ℕ) (a : Opd ι) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) :
    (∃ m < k, ∀ w, spv ((spI j).opd ((spI j).pre gs k) a) S S.card rest w =
        spv ((spI j).val gs m) S S.card rest w) ∨
      ∀ w, spv ((spI j).opd ((spI j).pre gs k) a) S S.card rest w = 0 := by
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

/-- One summand of a product at the chain level, left branch: the stopping factor comes from `p`. -/
private theorem chain_summand_left (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (p q : SpVal ι j)
    (hqr : ∀ J, RowsDep J (q.1 J))
    (hps : ∀ (I : Finset (Fin j)) (n0 : ℕ), ¬ S ⊆ I → p.2 I n0 (S :: rest) = 0)
    (hp2 : ∀ (I : Finset (Fin j)) (n0 : ℕ), InSpan U k S (p.2 I n0 (S :: rest)))
    (hpA : (∃ m < k, ∀ w, spv p S S.card rest w = U m S w) ∨ ∀ w, spv p S S.card rest w = 0)
    (I I1 : Finset (Fin j)) (n0 : ℕ) :
    InSpan U k S (fun w => spStop p I1 n0 S rest w * q.1 (I \ I1) w) := by
  by_cases hrec : 2 * n0 < 3 * I1.card
  · simp only [spStop, hrec, ↓reduceIte]
    by_cases hSI : S ⊆ I1
    · exact inSpan_mul_right U (hp2 I1 n0) (hqr (I \ I1))
        (Finset.disjoint_of_subset_left hSI Finset.disjoint_sdiff)
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [congrFun (hps I1 n0 hSI) w]
  · simp only [spStop, hrec, ↓reduceIte]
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

/-- One summand of a product at the chain level, right branch: the stopping factor comes from `q`. -/
private theorem chain_summand_right (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (k : ℕ)
    (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (p q : SpVal ι j)
    (hpr : ∀ J, RowsDep J (p.1 J))
    (hqs : ∀ (I : Finset (Fin j)) (n0 : ℕ), ¬ S ⊆ I → q.2 I n0 (S :: rest) = 0)
    (hq2 : ∀ (I : Finset (Fin j)) (n0 : ℕ), InSpan U k S (q.2 I n0 (S :: rest)))
    (hqA : (∃ m < k, ∀ w, spv q S S.card rest w = U m S w) ∨ ∀ w, spv q S S.card rest w = 0)
    (I I1 : Finset (Fin j)) (n0 : ℕ) :
    InSpan U k S (fun w => p.1 I1 w * spStop q (I \ I1) n0 S rest w) := by
  by_cases hrec : 2 * n0 < 3 * (I \ I1).card
  · simp only [spStop, hrec, ↓reduceIte]
    by_cases hSJ : S ⊆ I \ I1
    · exact inSpan_mul_left U (hq2 (I \ I1) n0) (hpr I1)
        (Finset.disjoint_of_subset_left hSJ Finset.sdiff_disjoint)
    · refine inSpan_congr U (inSpan_zero U k S) (fun w => ?_)
      simp [congrFun (hqs (I \ I1) n0 hSJ) w]
  · simp only [spStop, hrec, ↓reduceIte]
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

/-- Chain values of gate `k` lie in the span of the bond values of the earlier gates. -/
private theorem chain_inSpan_gen (gs : List (Gate ι)) (S : Finset (Fin j)) (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) (k : ℕ) :
    ∀ (I : Finset (Fin j)) (n0 : ℕ),
      InSpan (fun h _ => spv ((spI j).val gs h) S S.card rest) k S (spv ((spI j).val gs k) I n0 (S :: rest)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro I n0
    by_cases hk : gs.length ≤ k
    · rw [Interp.val_of_le (spI j) gs hk]
      exact inSpan_congr _ (inSpan_zero _ k S) (fun _ => rfl)
    · rw [Interp.val_eq_step (spI j) gs (Nat.lt_of_not_le hk)]
      generalize gs[k]'(Nat.lt_of_not_le hk) = g
      cases g with
      | add a b =>
        exact inSpan_add _ (opd_chain_span gs S rest k ih a I n0) (opd_chain_span gs S rest k ih b I n0)
      | mul a b =>
        change InSpan _ k S (spv (spMul ((spI j).opd ((spI j).pre gs k) a) ((spI j).opd ((spI j).pre gs k) b))
          I n0 (S :: rest))
        refine inSpan_sum _ I.powerset (fun I1 w =>
          if (I \ I1).card ≤ I1.card then spStop ((spI j).opd ((spI j).pre gs k) a) I1 n0 S rest w *
              ((spI j).opd ((spI j).pre gs k) b).1 (I \ I1) w
          else ((spI j).opd ((spI j).pre gs k) a).1 I1 w *
              spStop ((spI j).opd ((spI j).pre gs k) b) (I \ I1) n0 S rest w) (fun I1 _ => ?_)
        by_cases hle : (I \ I1).card ≤ I1.card
        · refine inSpan_congr _ (chain_summand_left _ k S rest _ _
            (fun J => opd_fst_rowsDep gs k b J)
            (fun I' n0' hSI => opd_chain_supp gs k a hSI n0' rest)
            (fun I' n0' => opd_chain_span gs S rest k ih a I' n0')
            (opd_stop gs k a hS rest) I I1 n0) (fun w => by simp [hle])
        · refine inSpan_congr _ (chain_summand_right _ k S rest _ _
            (fun J => opd_fst_rowsDep gs k a J)
            (fun I' n0' hSI => opd_chain_supp gs k b hSI n0' rest)
            (fun I' n0' => opd_chain_span gs S rest k ih b I' n0')
            (opd_stop gs k b hS rest) I I1 n0) (fun w => by simp [hle])

theorem chain_inSpan_val (C : Circuit ι) (k : ℕ) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) (I : Finset (Fin j)) (n0 : ℕ) :
    InSpan (fun h _ => bondGen C S rest h) k S (spv ((spI j).val C.gates k) I n0 (S :: rest)) := by
  exact chain_inSpan_gen C.gates S hS rest k I n0

theorem chainTerm_inSpan (C : Circuit ι) {S : Finset (Fin j)} (hS : 2 ≤ S.card) (rest : List (Finset (Fin j))) :
    InSpan (fun h _ => bondGen C S rest h) C.size S (chainTerm C (S :: rest)) := by
  unfold chainTerm
  rw [Interp.run_eq_opd]
  generalize hO : C.out = o
  cases o with
  | var i => exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)
  | const c => exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)
  | gate m =>
    rw [Interp.opd_pre_gate]
    split_ifs with hm
    · exact inSpan_mono _ (Nat.le_of_lt hm) (chain_inSpan_val C m hS rest univ j)
    · exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)

theorem bondGen_inSpan (C : Circuit ι) (S' : Finset (Fin j)) {S : Finset (Fin j)} (hS : 2 ≤ S.card)
    (rest : List (Finset (Fin j))) (g : ℕ) :
    InSpan (fun h _ => bondGen C S rest h) C.size S (bondGen C S' (S :: rest) g) := by
  by_cases hg : g ≤ C.size
  · exact inSpan_mono _ hg (chain_inSpan_val C g hS rest S' S'.card)
  · unfold bondGen
    rw [Interp.val_of_le (spI j) C.gates (Nat.lt_of_not_le hg).le]
    exact inSpan_congr _ (inSpan_zero _ _ S) (fun _ => rfl)

theorem bondGen_rowsDep (C : Circuit ι) (S : Finset (Fin j)) (rest : List (Finset (Fin j))) (g : ℕ) :
    RowsDep S (bondGen C S rest g) := by
  exact spv_val_rowsDep C.gates g S S.card rest

end GwExponent.Algebra
