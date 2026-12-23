-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrSlice
import GwExponent.Algebra.StrDatum

/-!
# Case-1 final slice (package `StrFinal1`)

For a fixed free letter set `F` (`|F| = f`) there are coefficients `q_{g'}` such that for every child set `A` with
`|A| = k - f`:  `[F ∩ A = ∅ ∧ IsD1 (F ∪ A) A] · [x^{F ∪ A}] p_g = ∑_{g'} q_{g'} [x^A] p_{g'}`.
This is SPLIT Thm 1's range condition `P_{Ω_π} comp[g] ∈ H_{F'} ⊗ V(K)` in coefficient form, case 1.

Proof plan. Write `K = coreSet (F ∪ A)`; for disjoint `F, A`, `IsD1 (F ∪ A) A` holds iff for the (unique) `B := K \ A ⊆ F`:
`coreSet ((F \ B) ∪ (A ∪ B)) = A ∪ B`, `A ∩ B = ∅`, `|B| < 8 ≤ |A|`, and (`sp (A ∪ B) = A` or `sp (A ∪ B) = B`)
(`sel1`'s two branches). So the left side is `∑_{B ∈ F.powerset, 1 ≤ |B| < 8}` of
`[Disjoint (F \ B) (A ∪ B) ∧ coreSet … = A ∪ B] [x^{(F\B) ∪ (A ∪ B)}] p_g · ([sp (A∪B) = A] + [sp (A∪B) = B]) [8 ≤ |A|]`
(`Finset.sum_eq_single`; the term `B = ∅` vanishes because `sp A` is a proper nonempty part of `A`).
For each `B` with `θ := k - b < |A| + |B|` apply `slice hS (kc := k - f + |B|) g (F \ B)` (with `1 ≤ θ` from `kLeaf b ≤ k`);
for `|A| + |B| ≤ θ` the term is `0` (`coreSet_card`). Multiply by the orientation indicator: with `K' = A ∪ B` disjoint,
`[Stops K'] [sp K' = A] [x^{K'}] p_{g''} = [|A| ≤ θ ∧ |B| ≤ θ] ∑_t κ^{g''}_t mulPair C t A B` (`level_pair` of `g''`,
second part) `= [..] ∑_t κ_t ∑_{g'} lamL C t g' B [x^A] p_{g'}` (`mulPair_left_big`, `|A| ≥ 8`); orientation
`sp K' = B`: `mulPair C t B A`, `mulPair_right_big`. Collect
`q_{g'} := ∑_B [1 ≤ |B| < 8] [θ < k - f + |B|] [8 ≤ k - f] [k - f ≤ θ] [|B| ≤ θ] ∑_{g''} q^B_{g''} ∑_t κ^{g''}_t (lamL C t g' B + lamR C t g' B)`.
When `A` meets `F`: the left side is `0`; on the right, for each `B` either `A ∩ B ≠ ∅` (then `mulPair C t A B = 0` by
`mulPair_absorb`) or `A` meets `F \ B` and the `slice` identity gives `0` for `K' = A ∪ B` (it meets `F \ B`); use the
same identities read backwards. `κ^{g''}` from `level_pair` by `choose`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Converse of the case-1 datum: a core `A ∪ B` whose split has the small part `B` gives `IsD1`. -/
theorem isD1_of_core {sp : Finset ι → Finset ι} {θ : ℕ} {F A B : Finset ι} (hAB : Disjoint A B)
    (hB8 : B.card < 8) (hA8 : 8 ≤ A.card) (hK : coreSet sp θ (F ∪ A) = A ∪ B)
    (hor : sp (A ∪ B) = A ∨ sp (A ∪ B) = B) : IsD1 sp θ (F ∪ A) A := by
  have hBA : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hAB
  have hAB' : (A ∪ B) \ B = A := by
    rw [Finset.union_comm]; exact Finset.union_sdiff_cancel_left hAB.symm
  unfold IsD1 sel1
  rw [hK]
  refine ⟨?_, hA8, ?_⟩
  · rcases hor with h | h
    · simp [h, hBA, hB8]
    · simp [h, hAB', not_lt.2 hA8]
  · rcases hor with h | h
    · simp [h, hBA, hB8]
    · simp [h, hAB', hB8]

/-- Forward direction: `IsD1` gives a small part `B` of the core, with the core equal to `A ∪ B`. -/
theorem isD1_core {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ : 1 ≤ θ) {M A : Finset ι}
    (hM : θ < M.card) (hD : IsD1 sp θ M A) :
    ∃ B : Finset ι, B ⊆ M \ A ∧ 1 ≤ B.card ∧ B.card < 8 ∧ 8 ≤ A.card ∧
      coreSet sp θ M = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) := by
  unfold IsD1 at hD
  obtain ⟨hA, h8, hor⟩ := hD
  have hKc : θ < (coreSet sp θ M).card := coreSet_card hsp hM
  have hKM : coreSet sp θ M ⊆ M := coreSet_subset sp hsp θ M
  have hK2 : 2 ≤ (coreSet sp θ M).card := by omega
  have hPsub : sp (coreSet sp θ M) ⊆ coreSet sp θ M := (hsp _ hK2).1
  have hPne : (sp (coreSet sp θ M)).Nonempty := (hsp _ hK2).2.1
  have hQne : (coreSet sp θ M \ sp (coreSet sp θ M)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    exact (hsp _ hK2).2.2 (Finset.Subset.antisymm hPsub h)
  have hUnion1 : sp (coreSet sp θ M) ∪ (coreSet sp θ M \ sp (coreSet sp θ M)) = coreSet sp θ M :=
    Finset.union_sdiff_of_subset hPsub
  have hUnion2 : (coreSet sp θ M \ sp (coreSet sp θ M)) ∪ sp (coreSet sp θ M) = coreSet sp θ M :=
    Finset.sdiff_union_of_subset hPsub
  unfold sel1 at hA
  by_cases hq : (coreSet sp θ M \ sp (coreSet sp θ M)).card < 8
  · rw [if_pos hq] at hA
    refine ⟨coreSet sp θ M \ sp (coreSet sp θ M), ?_, Finset.card_pos.2 hQne, hq, h8, ?_, Or.inl ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hKM hx.1, fun hxA => hx.2 (by rw [← hA]; exact hxA)⟩
    · rw [hA, hUnion1]
    · rw [hA, hUnion1]
  · rw [if_neg hq] at hA
    have hP8 : (sp (coreSet sp θ M)).card < 8 := by
      rcases hor with h | h
      · exact absurd h hq
      · exact h
    refine ⟨sp (coreSet sp θ M), ?_, Finset.card_pos.2 hPne, hP8, h8, ?_, Or.inr ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨hKM (hPsub hx), fun hxA => ?_⟩
      rw [hA, Finset.mem_sdiff] at hxA
      exact hxA.2 hx
    · rw [hA, hUnion2]
    · rw [hA, hUnion2]

/-- Stopping condition of a core `A ∪ B` with a split part `A` or `B`, from the sizes. -/
theorem stops_of_orient {sp : Finset ι → Finset ι} {θ : ℕ} {A B : Finset ι} (hAB : Disjoint A B)
    (hA : A.card ≤ θ) (hB : B.card ≤ θ) (hor : sp (A ∪ B) = A ∨ sp (A ∪ B) = B) :
    Stops sp θ (A ∪ B) := by
  have hBA : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hAB
  have hAB' : (A ∪ B) \ B = A := by
    rw [Finset.union_comm]; exact Finset.union_sdiff_cancel_left hAB.symm
  unfold Stops
  rcases hor with h | h
  · rw [h, hBA]; constructor <;> omega
  · rw [h, hAB']; constructor <;> omega

/-- The sizes of a core `A ∪ B` (with `B ⊆ F`, `F` disjoint from `A`) are at most `θ`. -/
theorem core_sizes {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ : 1 ≤ θ) {F A B : Finset ι}
    (hDisj : Disjoint F A) (hBF : B ⊆ F) (hM : θ < (F ∪ A).card) (hcore : coreSet sp θ (F ∪ A) = A ∪ B)
    (hor : sp (A ∪ B) = A ∨ sp (A ∪ B) = B) : A.card ≤ θ ∧ B.card ≤ θ := by
  have hs := coreSet_stops hsp hθ hM
  rw [hcore] at hs
  have hAB : Disjoint A B := (Finset.disjoint_of_subset_left hBF hDisj).symm
  have hBA : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hAB
  have hAB' : (A ∪ B) \ B = A := by
    rw [Finset.union_comm]; exact Finset.union_sdiff_cancel_left hAB.symm
  unfold Stops at hs
  obtain ⟨hs1, hs2⟩ := hs
  rcases hor with h | h
  · rw [h] at hs1 hs2
    rw [hBA] at hs2
    exact ⟨by omega, by omega⟩
  · rw [h] at hs1 hs2
    rw [hAB'] at hs2
    exact ⟨by omega, by omega⟩

/-- The sum over `B` of the case-1 data: the datum of `A` is carried by the unique small part `B`. -/
theorem sdiff_union_eq {F A B : Finset ι} (hBF : B ⊆ F) : (F \ B) ∪ (A ∪ B) = F ∪ A := by
  ext x
  by_cases hxB : x ∈ B
  · simp [hxB, hBF hxB]
  · simp [hxB]

/-- If `F \ B` is disjoint from `A ∪ B` and `A` is disjoint from `B`, then `F` is disjoint from `A`. -/
theorem disjoint_of_sdiff_union {F A B : Finset ι} (hAB : Disjoint A B) (hD : Disjoint (F \ B) (A ∪ B)) :
    Disjoint F A := by
  rw [Finset.disjoint_left] at hD ⊢
  intro x hxF hxA
  by_cases hxB : x ∈ B
  · exact Finset.disjoint_left.1 hAB hxA hxB
  · exact hD (Finset.mem_sdiff.2 ⟨hxF, hxB⟩) (Finset.mem_union_left _ hxA)

open Classical in
/-- One free set `B ⊆ F`: the slice identity for the letter sets `A ∪ B`, with coefficients depending on `B`
only. If `θ < k - f + |B|` fails, the left side vanishes (`coreSet_card`) and so does the right side with `q = 0`. -/
theorem slice_B_exists {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ}
    (hb : 1 ≤ b) (hθ : 1 ≤ k - b) (hf : f ≤ k) (g : ℕ) {F : Finset ι} (hF : F.card = f) (B : Finset ι) :
    ∃ q : ℕ → ℝ, ∀ A : Finset ι, A.card = k - f → Disjoint A B → B ⊆ F →
      (if Disjoint (F \ B) (A ∪ B) ∧ coreSet sp (k - b) ((F \ B) ∪ (A ∪ B)) = A ∪ B then
          sqVal C g ((F \ B) ∪ (A ∪ B)) else 0) =
        ∑ g' ∈ range C.size, q g' * (if Stops sp (k - b) (A ∪ B) then sqVal C g' (A ∪ B) else 0) := by
  by_cases hkc : k - b < k - f + B.card
  · obtain ⟨q, hq⟩ := slice hS hθ hkc g (F \ B)
    refine ⟨q, fun A hA hAB _ => ?_⟩
    have hcard : (A ∪ B).card = k - f + B.card := by
      rw [Finset.card_union_of_disjoint hAB, hA]
    exact hq (A ∪ B) hcard
  · refine ⟨fun _ => 0, fun A hA hAB hBF => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    refine if_neg ?_
    rintro ⟨hdisj, hcore⟩
    have hBk : B.card ≤ f := by rw [← hF]; exact Finset.card_le_card hBF
    have hcardU : ((F \ B) ∪ (A ∪ B)).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hAB,
        Finset.card_sdiff_of_subset hBF, hF, hA]
      omega
    have h1 := coreSet_card hS.1 (θ := k - b) (M := (F \ B) ∪ (A ∪ B)) (by rw [hcardU]; omega)
    rw [hcore] at h1
    have h2 := Finset.card_union_le A B
    omega

/-- A sizes-and-core condition forces the admissible sizes of `A` and `B` (`P` below). -/
theorem X_imp_P {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ} (hb : 1 ≤ b)
    (hθ : 1 ≤ k - b) (hf : f ≤ k) {F : Finset ι} (hF : F.card = f) {A B : Finset ι} (hA : A.card = k - f)
    (hBF : B ⊆ F)
    (h : Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧ coreSet sp (k - b) (F ∪ A) = A ∪ B ∧
      (sp (A ∪ B) = A ∨ sp (A ∪ B) = B)) :
    8 ≤ k - f ∧ (1 ≤ B.card ∧ B.card < 8) ∧ k - f ≤ k - b ∧ B.card ≤ k - b := by
  obtain ⟨hDisj, hB, h8, hcore, hor⟩ := h
  have hM : k - b < (F ∪ A).card := by
    rw [Finset.card_union_of_disjoint hDisj, hF, hA]; omega
  obtain ⟨hA1, hB1⟩ := core_sizes hS.1 hθ hDisj hBF hM hcore hor
  exact ⟨by omega, hB, by omega, hB1⟩

open Classical in
/-- Split of the case-1 datum over the small parts `B ⊆ F` of the core (`Finset.sum_eq_single`). -/
theorem split_sum {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ}
    (hb : 1 ≤ b) (hθ : 1 ≤ k - b) (hf : f ≤ k) (g : ℕ) {F : Finset ι} (hF : F.card = f) (A : Finset ι)
    (hA : A.card = k - f) :
    (if Disjoint F A ∧ IsD1 sp (k - b) (F ∪ A) A then sqVal C g (F ∪ A) else 0) =
      ∑ B ∈ F.powerset, (if Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
          coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) then
          sqVal C g (F ∪ A) else 0) := by
  have hsp := hS.1
  by_cases hD : Disjoint F A ∧ IsD1 sp (k - b) (F ∪ A) A
  · obtain ⟨hDisj, hD1⟩ := hD
    have hMk : k - b < (F ∪ A).card := by
      rw [Finset.card_union_of_disjoint hDisj, hF, hA]; omega
    obtain ⟨B0, hB0, hB01, hB08, hA8, hcore, hor⟩ := isD1_core hsp hθ hMk hD1
    have hB0F : B0 ⊆ F := fun x hx => by
      have := hB0 hx
      rw [Finset.mem_sdiff, Finset.mem_union] at this
      rcases this.1 with h | h
      · exact h
      · exact absurd h this.2
    have hB0mem : B0 ∈ F.powerset := Finset.mem_powerset.2 hB0F
    have hc0 : Disjoint F A ∧ (1 ≤ B0.card ∧ B0.card < 8) ∧ 8 ≤ A.card ∧
        coreSet sp (k - b) (F ∪ A) = A ∪ B0 ∧ (sp (A ∪ B0) = A ∨ sp (A ∪ B0) = B0) :=
      ⟨hDisj, ⟨hB01, hB08⟩, hA8, hcore, hor⟩
    have hzero : ∀ B ∈ F.powerset, B ≠ B0 → (if Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
          coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) then
          sqVal C g (F ∪ A) else 0) = 0 := by
      intro B hB hne
      have hBF : B ⊆ F := Finset.mem_powerset.1 hB
      have hABd : Disjoint A B := (Finset.disjoint_of_subset_left hBF hDisj).symm
      have hABd0 : Disjoint A B0 := (Finset.disjoint_of_subset_left hB0F hDisj).symm
      refine if_neg ?_
      rintro ⟨_, _, _, hcB, _⟩
      apply hne
      have hAB : A ∪ B = A ∪ B0 := hcB.symm.trans hcore
      calc B = (A ∪ B) \ A := (Finset.union_sdiff_cancel_left hABd).symm
        _ = (A ∪ B0) \ A := by rw [hAB]
        _ = B0 := Finset.union_sdiff_cancel_left hABd0
    rw [Finset.sum_eq_single B0 hzero (fun h => absurd hB0mem h), if_pos hc0, if_pos ⟨hDisj, hD1⟩]
  · rw [if_neg hD]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hBF : B ⊆ F := Finset.mem_powerset.1 hB
    refine if_neg ?_
    rintro ⟨hDisj, ⟨h1, h2⟩, h3, hcore, hor⟩
    exact hD ⟨hDisj, isD1_of_core (Finset.disjoint_of_subset_left hBF hDisj).symm h2 h3 hcore hor⟩

/-- Regrouping: pairing the coefficients `q` with `sqVal` at `A` gives the products of `mulPair`. -/
theorem combine_sum (C : Circuit ι) (S : Finset (Finset ι)) (w : Finset ι → ℕ → ℕ → ℝ) {A : Finset ι}
    (hA : 2 ≤ A.card) :
    ∑ g' ∈ range C.size, (∑ B ∈ S, ∑ g'' ∈ range C.size, ∑ t ∈ range C.size,
        w B g'' t * (lamL C t g' B + lamR C t g' B)) * sqVal C g' A =
      ∑ B ∈ S, ∑ g'' ∈ range C.size, ∑ t ∈ range C.size,
        w B g'' t * (mulPair C t A B + mulPair C t B A) := by
  have hterm : ∀ (B : Finset ι) (g'' t : ℕ), ∑ g' ∈ range C.size,
      (w B g'' t * (lamL C t g' B + lamR C t g' B)) * sqVal C g' A =
        w B g'' t * (mulPair C t A B + mulPair C t B A) := by
    intro B g'' t
    rw [mulPair_left_big C t hA B, mulPair_right_big C t hA B]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun g' _ => by ring
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g'' _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => hterm B g'' t

open Classical in
/-- The identity for one small part `B`: the case-1 term with `B` equals its gate-coefficient expansion. -/
theorem perB_eq {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ} (hb : 1 ≤ b)
    (hθ : 1 ≤ k - b) (hf : f ≤ k) (g : ℕ) {F : Finset ι} (hF : F.card = f)
    (κ : ℕ → ℕ → ℝ)
    (hκ : ∀ g' : ℕ, ∀ A B : Finset ι, A.Nonempty → B.Nonempty →
      ∑ t ∈ range C.size, κ g' t * mulPair C t A B =
        if Disjoint A B ∧ sp (A ∪ B) = A then sqVal C g' (A ∪ B) else 0)
    (q : ℕ → ℝ) (B : Finset ι)
    (hq : ∀ A : Finset ι, A.card = k - f → Disjoint A B → B ⊆ F →
      (if Disjoint (F \ B) (A ∪ B) ∧ coreSet sp (k - b) ((F \ B) ∪ (A ∪ B)) = A ∪ B then
          sqVal C g ((F \ B) ∪ (A ∪ B)) else 0) =
        ∑ g' ∈ range C.size, q g' * (if Stops sp (k - b) (A ∪ B) then sqVal C g' (A ∪ B) else 0))
    (A : Finset ι) (hA : A.card = k - f) (hBF : B ⊆ F) :
    (if Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
        coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) then
        sqVal C g (F ∪ A) else 0) =
      ∑ g'' ∈ range C.size, ∑ t ∈ range C.size,
        (if 8 ≤ k - f ∧ (1 ≤ B.card ∧ B.card < 8) ∧ k - f ≤ k - b ∧ B.card ≤ k - b then q g'' else 0) *
          κ g'' t * (mulPair C t A B + mulPair C t B A) := by
  by_cases hP : 8 ≤ k - f ∧ (1 ≤ B.card ∧ B.card < 8) ∧ k - f ≤ k - b ∧ B.card ≤ k - b
  · simp only [if_pos hP]
    obtain ⟨h8, ⟨hB1, hB8⟩, hk1, hk2⟩ := hP
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
    by_cases hAB : Disjoint A B
    · have hne : A ≠ B := by
        rintro rfl
        exact hAne.ne_empty ((Finset.disjoint_self_iff_empty _).1 hAB)
      have hRHS : ∀ g'' : ℕ, ∑ t ∈ range C.size, q g'' * κ g'' t * (mulPair C t A B + mulPair C t B A) =
          q g'' * (if sp (A ∪ B) = A ∨ sp (A ∪ B) = B then sqVal C g'' (A ∪ B) else 0) := by
        intro g''
        have e : ∀ t, q g'' * κ g'' t * (mulPair C t A B + mulPair C t B A) =
            q g'' * (κ g'' t * mulPair C t A B) + q g'' * (κ g'' t * mulPair C t B A) :=
          fun t => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hκ g'' A B hAne hBne, hκ g'' B A hBne hAne, Finset.union_comm B A]
        have hAB' : Disjoint B A := hAB.symm
        by_cases h1 : sp (A ∪ B) = A
        · have h2 : ¬ sp (A ∪ B) = B := fun h2 => hne (h1.symm.trans h2)
          rw [if_pos (show Disjoint A B ∧ sp (A ∪ B) = A from ⟨hAB, h1⟩),
            if_neg (show ¬(Disjoint B A ∧ sp (A ∪ B) = B) from fun h => h2 h.2),
            if_pos (show sp (A ∪ B) = A ∨ sp (A ∪ B) = B from Or.inl h1)]
          ring
        · by_cases h2 : sp (A ∪ B) = B
          · rw [if_neg (show ¬(Disjoint A B ∧ sp (A ∪ B) = A) from fun h => h1 h.2),
              if_pos (show Disjoint B A ∧ sp (A ∪ B) = B from ⟨hAB', h2⟩),
              if_pos (show sp (A ∪ B) = A ∨ sp (A ∪ B) = B from Or.inr h2)]
            ring
          · rw [if_neg (show ¬(Disjoint A B ∧ sp (A ∪ B) = A) from fun h => h1 h.2),
              if_neg (show ¬(Disjoint B A ∧ sp (A ∪ B) = B) from fun h => h2 h.2),
              if_neg (show ¬(sp (A ∪ B) = A ∨ sp (A ∪ B) = B) from fun h => h.elim h1 h2)]
            ring
      rw [Finset.sum_congr rfl fun g'' _ => hRHS g'']
      by_cases hor : sp (A ∪ B) = A ∨ sp (A ∪ B) = B
      · have hst : Stops sp (k - b) (A ∪ B) := stops_of_orient hAB (by omega) (by omega) hor
        have hsum : ∑ g'' ∈ range C.size, q g'' * (if sp (A ∪ B) = A ∨ sp (A ∪ B) = B then
            sqVal C g'' (A ∪ B) else 0) =
            ∑ g'' ∈ range C.size, q g'' * (if Stops sp (k - b) (A ∪ B) then
              sqVal C g'' (A ∪ B) else 0) := by
          refine Finset.sum_congr rfl fun g'' _ => ?_
          rw [if_pos hor, if_pos hst]
        rw [hsum, ← hq A hA hAB hBF]
        by_cases hDF : Disjoint F A
        · have hdFB : Disjoint (F \ B) (A ∪ B) := by
            rw [Finset.disjoint_union_right]
            exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hDF, Finset.sdiff_disjoint⟩
          rw [sdiff_union_eq hBF]
          by_cases hc : coreSet sp (k - b) (F ∪ A) = A ∪ B
          · rw [if_pos ⟨hDF, ⟨hB1, hB8⟩, by omega, hc, hor⟩, if_pos ⟨hdFB, hc⟩]
          · rw [if_neg (fun h => hc h.2.2.2.1), if_neg (fun h => hc h.2)]
        · have hnd : ¬ Disjoint (F \ B) (A ∪ B) := fun hd => hDF (disjoint_of_sdiff_union hAB hd)
          rw [if_neg (show ¬(Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
              coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B)) from
                fun h => hDF h.1),
            if_neg (show ¬(Disjoint (F \ B) (A ∪ B) ∧ coreSet sp (k - b) ((F \ B) ∪ (A ∪ B)) = A ∪ B) from
                fun h => hnd h.1)]
      · simp only [if_neg hor, mul_zero, Finset.sum_const_zero]
        refine if_neg (fun h => hor h.2.2.2.2)
    · have hX : (if Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
          coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) then
          sqVal C g (F ∪ A) else 0) = 0 :=
        if_neg (fun h => hAB (Finset.disjoint_of_subset_left hBF h.1).symm)
      rw [hX]
      symm
      apply Finset.sum_eq_zero
      intro g'' _
      have h0 : ∀ t, mulPair C t A B = 0 := fun t => by
        by_contra h
        exact hAB (mulPair_absorb hS hAne hBne h).1
      have h0' : ∀ t, mulPair C t B A = 0 := fun t => by
        by_contra h
        exact hAB (mulPair_absorb hS hBne hAne h).1.symm
      simp [h0, h0']
  · have hX : (if Disjoint F A ∧ (1 ≤ B.card ∧ B.card < 8) ∧ 8 ≤ A.card ∧
        coreSet sp (k - b) (F ∪ A) = A ∪ B ∧ (sp (A ∪ B) = A ∨ sp (A ∪ B) = B) then
        sqVal C g (F ∪ A) else 0) = 0 :=
      if_neg (fun h => hP (X_imp_P hS hb hθ hf hF hA hBF h))
    simp only [if_neg hP, zero_mul, Finset.sum_const_zero]
    exact hX

open Classical in
theorem final1 {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b k f : ℕ} (hb : 8 ≤ b)
    (hk : kLeaf b ≤ k) (hf : f ≤ k) (g : ℕ) (F : Finset ι) (hF : F.card = f) :
    ∃ q : ℕ → ℝ, ∀ A : Finset ι, A.card = k - f →
      (if Disjoint F A ∧ IsD1 sp (k - b) (F ∪ A) A then sqVal C g (F ∪ A) else 0) =
        ∑ g' ∈ range C.size, q g' * sqVal C g' A := by
  have hb1 : 1 ≤ b := by omega
  have hθ : 1 ≤ k - b := by unfold kLeaf at hk; omega
  choose κ hκ using fun g' : ℕ => level_pair hS g'
  choose q hq using fun B : Finset ι => slice_B_exists hS hb1 hθ hf g hF B
  by_cases h8 : 8 ≤ k - f
  · refine ⟨fun g' => ∑ B ∈ F.powerset, ∑ g'' ∈ range C.size, ∑ t ∈ range C.size,
        (if 8 ≤ k - f ∧ (1 ≤ B.card ∧ B.card < 8) ∧ k - f ≤ k - b ∧ B.card ≤ k - b then q B g'' else 0) *
          κ g'' t * (lamL C t g' B + lamR C t g' B), fun A hA => ?_⟩
    dsimp only
    have hA2 : 2 ≤ A.card := by omega
    rw [split_sum hS hb1 hθ hf g hF A hA, combine_sum C F.powerset (fun B g'' t =>
      (if 8 ≤ k - f ∧ (1 ≤ B.card ∧ B.card < 8) ∧ k - f ≤ k - b ∧ B.card ≤ k - b then q B g'' else 0) *
        κ g'' t) hA2]
    refine Finset.sum_congr rfl fun B hB => ?_
    exact perB_eq hS hb1 hθ hf g hF κ (fun g' A B hA hB => (hκ g').2 A B hA hB) (q B) B (hq B) A hA
      (Finset.mem_powerset.1 hB)
  · refine ⟨fun _ => 0, fun A hA => ?_⟩
    rw [split_sum hS hb1 hθ hf g hF A hA]
    simp only [zero_mul, Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro B _
    refine if_neg (fun h => ?_)
    have h3 := h.2.2.1
    omega

end GwExponent.Algebra
