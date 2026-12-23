-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrOpd

/-!
# The syntactic condition implies the semantic one (package `StrSyn`)

A nonzero squarefree coefficient `[x^T] p_g ≠ 0` needs `T ⊆ supp g` (syntactic support). Hence `StructuredSyn → Structured`.

Proof plan. `sqVal_supp`: `Interp.val_induction` on the product interpretation (values `(Finset ι → ℝ) × Finset ι`,
componentwise `sqI` and `suppI`; relate components to `sqI.val`, `suppI.val` by `Interp.val_map` with `Prod.fst`,
`Prod.snd`), predicate `P (F, S) := ∀ T, F T ≠ 0 → T ⊆ S`. Cases: var (`T = {i}`), const (`T = ∅`), add (one summand
nonzero), mul (`sconv`: some term `F T' · G (T \ T') ≠ 0`, so `T' ⊆ S_a`, `T \ T' ⊆ S_b`, `T ⊆ S_a ∪ S_b`). The operand
version `sqOpd_supp` likewise with `Interp.pre` (or via `opd` cases and `sqOpd_gate`/`opd_pre_gate`).
`structured_of_syn`: `T1 ⊆ suppOpd a`, `T2 ⊆ suppOpd b` by `sqOpd_supp`; disjointness from `Disjoint.mono`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product interpretation: squarefree coefficients paired with syntactic supports. Its first component is `sqI`
and its second is `suppI` (`strSynPair_fst`, `strSynPair_snd`). -/
private def strSynPair : Interp ι ((Finset ι → ℝ) × Finset ι) where
  add := fun a b => (sqI.add a.1 b.1, suppI.add a.2 b.2)
  mul := fun a b => (sqI.mul a.1 b.1, suppI.mul a.2 b.2)
  var := fun i => (sqI.var i, suppI.var i)
  const := fun c => (sqI.const c, suppI.const c)
  zero := (sqI.zero, suppI.zero)

/-- A pair `(F, S)` is good when every nonzero coefficient of `F` has its letter set inside `S`. -/
private def StrSynGood (p : (Finset ι → ℝ) × Finset ι) : Prop :=
  ∀ T : Finset ι, p.1 T ≠ 0 → T ⊆ p.2

omit [Fintype ι] in
/-- The first component of the product interpretation is the squarefree semantics. -/
private theorem strSynPair_fst (gs : List (Gate ι)) (k : ℕ) :
    (strSynPair.val gs k).1 = sqI.val gs k :=
  (Interp.val_map strSynPair sqI Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl gs k).symm

omit [Fintype ι] in
/-- The second component of the product interpretation is the syntactic support semantics. -/
private theorem strSynPair_snd (gs : List (Gate ι)) (k : ℕ) :
    (strSynPair.val gs k).2 = suppI.val gs k :=
  (Interp.val_map strSynPair suppI Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl gs k).symm

omit [Fintype ι] in
/-- Sums: a nonzero coefficient of `F + G` lies in `S ∪ S'`. -/
private theorem strSyn_add_good (F G : Finset ι → ℝ) (S S' : Finset ι) (hF : ∀ T, F T ≠ 0 → T ⊆ S)
    (hG : ∀ T, G T ≠ 0 → T ⊆ S') : ∀ T, F T + G T ≠ 0 → T ⊆ S ∪ S' := by
  intro T h
  by_cases hF0 : F T = 0
  · have hG0 : G T ≠ 0 := by
      intro hG0
      exact h (by rw [hF0, hG0, zero_add])
    exact (hG T hG0).trans Finset.subset_union_right
  · exact (hF T hF0).trans Finset.subset_union_left

omit [Fintype ι] in
/-- Products: a nonzero subset-convolution coefficient lies in `S ∪ S'`. -/
private theorem strSyn_mul_good (F G : Finset ι → ℝ) (S S' : Finset ι) (hF : ∀ T, F T ≠ 0 → T ⊆ S)
    (hG : ∀ T, G T ≠ 0 → T ⊆ S') : ∀ T, sconv F G T ≠ 0 → T ⊆ S ∪ S' := by
  intro T h
  obtain ⟨T1, hT1, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_powerset] at hT1
  have hF1 : F T1 ≠ 0 := left_ne_zero_of_mul hne
  have hG1 : G (T \ T1) ≠ 0 := right_ne_zero_of_mul hne
  have hA := hF T1 hF1
  have hB := hG (T \ T1) hG1
  intro x hx
  by_cases hx1 : x ∈ T1
  · exact Finset.mem_union_left _ (hA hx1)
  · exact Finset.mem_union_right _ (hB (Finset.mem_sdiff.mpr ⟨hx, hx1⟩))

omit [Fintype ι] in
/-- Every nonzero squarefree coefficient of the gate `k` has its letter set inside the syntactic support of `k`. -/
private theorem sqVal_supp_aux (C : Circuit ι) (k : ℕ) : ∀ T : Finset ι, sqVal C k T ≠ 0 → T ⊆ suppI.val C.gates k := by
  have h := Interp.val_induction strSynPair StrSynGood ?_ ?_ ?_ ?_ ?_ C.gates k
  · intro T hT
    have h' := h T
    rw [strSynPair_fst] at h'
    rw [strSynPair_snd] at h'
    exact h' hT
  · intro T hT
    exact (hT rfl).elim
  · intro i T hT
    have hT' : T = {i} := by
      by_contra hne
      exact hT (if_neg hne)
    rw [hT']
    exact Finset.Subset.refl _
  · intro c T hT
    have hT' : T = ∅ := by
      by_contra hne
      exact hT (if_neg hne)
    rw [hT']
    exact Finset.Subset.refl _
  · intro a b ha hb
    exact strSyn_add_good a.1 b.1 a.2 b.2 ha hb
  · intro a b ha hb
    exact strSyn_mul_good a.1 b.1 a.2 b.2 ha hb

theorem sqOpd_supp (C : Circuit ι) (t : ℕ) (o : Opd ι) {T : Finset ι} (h : sqOpd C t o T ≠ 0) :
    T ⊆ suppOpd C t o := by
  cases o with
  | var i =>
    have hT : T = {i} := by
      by_contra hne
      exact h (if_neg hne)
    rw [hT]
    exact Finset.Subset.refl _
  | const c =>
    have hT : T = ∅ := by
      by_contra hne
      exact h (if_neg hne)
    rw [hT]
    exact Finset.Subset.refl _
  | gate k =>
    unfold sqOpd at h
    unfold suppOpd
    rw [Interp.opd_pre_gate] at h
    rw [Interp.opd_pre_gate]
    by_cases hk : k < t
    · rw [if_pos hk] at h ⊢
      exact sqVal_supp_aux C k T h
    · rw [if_neg hk] at h
      exact (h rfl).elim

theorem structured_of_syn {C : Circuit ι} {sp : Finset ι → Finset ι} (h : StructuredSyn C sp) :
    Structured C sp := by
  obtain ⟨hsp, hdisj⟩ := h
  refine ⟨hsp, fun t a b hg T1 T2 hT1 hT2 h1 h2 => ?_⟩
  obtain ⟨hD, hsplit⟩ := hdisj t a b hg
  have hs1 := sqOpd_supp C t a h1
  have hs2 := sqOpd_supp C t b h2
  exact ⟨Disjoint.mono hs1 hs2 hD, hsplit T1 hs1 T2 hs2 hT1 hT2⟩

end GwExponent.Algebra
