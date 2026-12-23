-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDefs
import GwExponent.Algebra.StrCore

/-!
# The datum map of a structured circuit is an admissible split rule (package `FrStrRule`)

Source: BLOCKSYS.md sect. 3, Prop 3 (a) ("Take delta := the datum map of SPLIT Lemma 2.1"); SPLIT.md sect. 2,
Lemma 2.1 (the datum is a function of the letter set); TREE Def 4.1 (admissible classes).

Statement. `IsSplitRule sp`, `b ≥ 8` ⇒ `IsSrRule b jhi (strRule sp b)` for every `jhi`: for every letter set `M`
with `kLeaf b = 2b + 16 ≤ |M|`, `strRule sp b M` is an admissible datum (`SrAdm b M`).

Proof plan. Fix `M`, `k = |M| ≥ 2b + 16`, `θ = k - b` (so `1 ≤ θ`, `θ < k`), `K = coreSet sp θ M`.
Facts (StrCore): `K ⊆ M` (`coreSet_subset sp hsp θ M`), `θ < |K|` (`coreSet_card hsp`), `Stops sp θ K`
(`coreSet_stops hsp (by omega) …`), hence `|sp K| ≤ θ` and `|K \ sp K| ≤ θ`. `2 ≤ |K|` (`θ ≥ b + 16`), so
`hsp K` gives `sp K ⊆ K`, and `|sp K| + |K \ sp K| = |K|` (`Finset.card_sdiff_add_card_eq_card`).
`unfold strRule; split_ifs with h2`.
* Case 2 branch (`h2 : IsD2 …`): datum `(M \ K, sp K, K \ sp K)`. `SrPart`: `disjoint_sdiff_self_left` and
  `Finset.disjoint_of_subset_right` (`sp K ⊆ K`, `K \ sp K ⊆ K`), `Finset.disjoint_sdiff`; union
  `(M \ K) ∪ sp K ∪ (K \ sp K) = M` by `Finset.ext` + `simp` + `tauto` using `K ⊆ M`, `sp K ⊆ K`. Sizes (right
  disjunct): `|M \ K| = |M| - |K| < b` (`Finset.card_sdiff`, `θ < |K|`, `omega`); `8 ≤ |sp K|`, `8 ≤ |K \ sp K|` are
  `h2.2.2.1`, `h2.2.2.2`.
* Case 1 branch (`¬ IsD2`): datum `(M \ sel1, sel1, ∅)`. Unfold `sel1`, `split_ifs with hs`.
  - `|K \ sp K| < 8`: `sel1 = sp K`, other part small.
  - else `8 ≤ |K \ sp K|`; then `¬ IsD2` forces `|sp K| < 8` (`IsD2` is `rfl ∧ rfl ∧ _ ∧ _`); `sel1 = K \ sp K`.
  In both: `sel1 ⊆ K ⊆ M`, `|sel1| ≤ θ` (Stops) and `|sel1| = |K| - other ≥ θ + 1 - 7`. `SrPart`: disjointness with
  `∅` is `Finset.disjoint_empty_right`, union `(M \ sel1) ∪ sel1 ∪ ∅ = M` (`Finset.sdiff_union_of_subset`). Sizes (left
  disjunct): `B = ∅` (`rfl`), `|M \ sel1| = k - |sel1| ∈ [b, b + 6]` by `omega` from the two bounds.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Case-1 partition: free letters `M \ A`, the only child `A ⊆ M`, the second child empty. -/
private theorem srPart_case1 {M A : Finset ι} (hA : A ⊆ M) : SrPart M ⟨M \ A, A, ∅⟩ := by
  refine ⟨disjoint_sdiff_self_left, disjoint_empty_right _, disjoint_empty_right _, ?_⟩
  show M \ A ∪ A ∪ ∅ = M
  rw [union_empty]
  exact sdiff_union_of_subset hA

/-- Case-2 partition: free letters `M \ K`, children `S` and `K \ S` with `S ⊆ K ⊆ M`. -/
private theorem srPart_case2 {M K S : Finset ι} (hKM : K ⊆ M) (hSK : S ⊆ K) :
    SrPart M ⟨M \ K, S, K \ S⟩ := by
  refine ⟨?_, ?_, disjoint_sdiff, ?_⟩
  · exact Finset.disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (hSK hx')
  · exact Finset.disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1
  · show M \ K ∪ S ∪ (K \ S) = M
    ext x
    have hK := @hKM x
    have hS := @hSK x
    by_cases hxM : x ∈ M <;> by_cases hxK : x ∈ K <;> by_cases hxS : x ∈ S <;> simp_all

omit [Fintype ι] in
/-- Admissibility of a case-1 datum `(M \ A, A, ∅)` from the size bounds on the free letters. -/
private theorem srAdm_case1 {M A : Finset ι} {b : ℕ} (hA : A ⊆ M)
    (h1 : b ≤ (M \ A).card) (h2 : (M \ A).card ≤ b + 6) : SrAdm b M ⟨M \ A, A, ∅⟩ :=
  ⟨srPart_case1 hA, Or.inl ⟨rfl, h1, h2⟩⟩

/-- Admissibility of a case-2 datum `(M \ K, S, K \ S)` from the size bounds. -/
private theorem srAdm_case2 {M K S : Finset ι} {b : ℕ} (hKM : K ⊆ M) (hSK : S ⊆ K)
    (h1 : (M \ K).card < b) (h2 : 8 ≤ S.card) (h3 : 8 ≤ (K \ S).card) :
    SrAdm b M ⟨M \ K, S, K \ S⟩ :=
  ⟨srPart_case2 hKM hSK, Or.inr ⟨h1, h2, h3⟩⟩

/-- Statement of the split datum: `strRule sp b M` is admissible when `|M| ≥ 2b + 16` (proof plan in the header). -/
theorem strRule_adm {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {b : ℕ} (hb : 8 ≤ b) (jhi : ℕ) :
    IsSrRule b jhi (strRule sp b) := by
  intro M hM1 _hM2
  unfold kLeaf at hM1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = M.card - b := ⟨_, rfl⟩
  have hMc : M.card = θ + b := by omega
  have hθ1 : 1 ≤ θ := by omega
  have hθk : θ < M.card := by omega
  have hKM : coreSet sp θ M ⊆ M := coreSet_subset sp hsp θ M
  have hKc : θ < (coreSet sp θ M).card := coreSet_card hsp hθk
  have hst : Stops sp θ (coreSet sp θ M) := coreSet_stops hsp hθ1 hθk
  obtain ⟨K, hK⟩ : ∃ K, coreSet sp θ M = K := ⟨_, rfl⟩
  rw [hK] at hKM hKc hst
  have hK2 : 2 ≤ K.card := by omega
  have hSK : sp K ⊆ K := (hsp K hK2).1
  have hcard : (K \ sp K).card + (sp K).card = K.card := card_sdiff_add_card_eq_card hSK
  unfold Stops at hst
  obtain ⟨hs1, hs2⟩ := hst
  unfold strRule sel1
  rw [← hθ, hK]
  split_ifs with h2 h3
  · -- case 2: both children have at least 8 letters
    obtain ⟨-, -, h8a, h8b⟩ := h2
    refine srAdm_case2 hKM hSK ?_ h8a h8b
    have e := card_sdiff_of_subset hKM
    omega
  · -- case 1, the small part is `K \ sp K`, the big child is `sp K`
    have e := card_sdiff_of_subset (Finset.Subset.trans hSK hKM)
    exact srAdm_case1 (Finset.Subset.trans hSK hKM) (by omega) (by omega)
  · -- case 1, the small part is `sp K`, the big child is `K \ sp K`
    have hsp8 : (sp K).card < 8 := by
      by_contra hc
      exact h2 (by unfold IsD2; rw [hK]; exact ⟨rfl, rfl, by omega, by omega⟩)
    have hA : K \ sp K ⊆ M := fun x hx => hKM (mem_sdiff.1 hx).1
    have e := card_sdiff_of_subset hA
    exact srAdm_case1 hA (by omega) (by omega)

end GwExponent.Algebra
