-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrLevel
import GwExponent.Algebra.StrCore

/-!
# The slice lemma: the path to the core factors through the gates (package `StrSlice`)

For a fixed free set `F` and a fixed core size `kc > θ`, there are coefficients `q_{g'}` (depending on `g, F, θ, kc`
only) such that for every `K` with `|K| = kc`:
  `[F ∩ K = ∅ ∧ coreSet (F ∪ K) = K] · [x^{F ∪ K}] p_g = ∑_{g'} q_{g'} · [Stops K] · [x^K] p_{g'}`.
This is TREE Lemma 4.2 for the path part (upper paths and hanging pieces collected into `q`, a function of the free
letters) together with SPLIT Lemma 2.1 (the datum is a function of the letter set). Note the left side is `0` when `K`
meets `F`: the right side vanishes there too (structure).

Proof plan. Strong induction on `F` (`Finset.strongInduction`), generalising `g` (all `g : ℕ`).
`F = ∅`: `q := [· = g]` (`g ≥ size`: both sides `0`, `sqVal_of_ge`); `coreSet K = K ↔ Stops K` (`coreSet_eq_self_iff`,
`|K| = kc ≥ 2`).
`F ≠ ∅`: IH for every `F1 ⊂ F` and every gate gives `q^{F1}_{g'}` (`choose`). Take `κ` from `level_pair g`. Define
  `q_{g''} := ∑_{F1 ∈ F.powerset, F1 ≠ F} ∑_{t < size} ∑_{g' < size}`
     `( [θ < |F1| + kc] κ_t lamL C t g' (F \ F1) + [¬ θ < |F \ F1|] [θ < |F1| + kc] κ_t lamR C t g' (F \ F1) ) q^{F1}_{g'}(g'')`.
Fix `K` with `|K| = kc`; swap sums so that the right side is `∑_{F1} ∑_t ∑_{g'} (…) · LHS_{g'}(F1, K)` (IH backwards).
Use `mulPair_left_big`/`mulPair_right_big` (with `T = F1 ∪ K`, `|T| ≥ kc ≥ 2`) to recombine
`∑_{g'} lamL … · [core (F1 ∪ K) = K] [x^{F1 ∪ K}] p_{g'}` into `[…] mulPair C t (F1 ∪ K) (F \ F1)` when `K ∩ F1 = ∅`.
* If `K ∩ F ≠ ∅`: each term is `0`: either `K ∩ F1 ≠ ∅` (IH LHS `0`) or `K` meets `S = F \ F1` and then
  `mulPair C t (F1 ∪ K) S` (resp. `mulPair C t S (F1 ∪ K)`) is `0` by `mulPair_absorb` (not disjoint).
* If `K ∩ F = ∅`, `M := F ∪ K`: by `mulPair_absorb`, a nonzero term forces `sp M = F1 ∪ K` (left) resp. `sp M = F \ F1`
  (right); so for each orientation only `F1 = sp M \ K` (left, needs `K ⊆ sp M`) resp. `F1 = (M \ sp M) \ K` contributes
  (`Finset.sum_eq_single`), and `∑_t κ_t mulPair … = [x^M] p_g` (`level_pair`, first part, `M` with `|M| ≥ 2`).
  The size indicators are then `[θ < |sp M|]` (left) and `[¬ θ < |sp M|][θ < |M \ sp M|]` (right), and
  `coreSet M = coreSet (sp M)` resp. `coreSet (M \ sp M)` (`coreSet_left`, `coreSet_right`). If neither holds,
  `coreSet M = M ≠ K` (`F ≠ ∅`, `coreSet_of_stops`) and both sides are `0`. If `K ⊄ sp M` in the left case,
  `coreSet (sp M) ⊆ sp M` cannot be `K` (`coreSet_subset`) and the left side is `0` as well.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set identity: the letters of `F1 ∪ K` and `F \ F1` (disjoint from each other) cover `F ∪ K`. -/
private theorem slice_union_eq {F F1 K : Finset ι} (hF1 : F1 ⊆ F) :
    (F1 ∪ K) ∪ (F \ F1) = F ∪ K := by
  ext x
  have h1 := @hF1 x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- `F1 ∪ K` and `F \ F1` are disjoint when `F` and `K` are. -/
private theorem slice_disj {F F1 K : Finset ι} (hDK : Disjoint F K) :
    Disjoint (F1 ∪ K) (F \ F1) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases Finset.mem_union.1 hx with h | h
  · exact (Finset.mem_sdiff.1 hx').2 h
  · exact Finset.disjoint_left.1 hDK (Finset.mem_sdiff.1 hx').1 h

/-- Set identity: `(F ∪ K) \ (F \ F1) = F1 ∪ K` for `F1 ⊆ F` and `F ∩ K = ∅`. -/
private theorem slice_sdiff_eq {F F1 K : Finset ι} (hF1 : F1 ⊆ F) (hDK : Disjoint F K) :
    (F ∪ K) \ (F \ F1) = F1 ∪ K := by
  ext x
  have h1 := @hF1 x
  by_cases hxK : x ∈ K
  · have h2 : x ∉ F := fun hxF => Finset.disjoint_left.1 hDK hxF hxK
    simp [hxK, h2]
  · simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- Set identity: `(F ∪ K) \ N = (F \ N) ∪ K` when `N` is disjoint from `K` (and `F` from `K`). -/
private theorem slice_sdiff_eq2 {F K N : Finset ι} (hN : Disjoint N K) :
    (F ∪ K) \ N = (F \ N) ∪ K := by
  ext x
  by_cases hxK : x ∈ K
  · have h2 : x ∉ N := fun hxN => Finset.disjoint_left.1 hN hxN hxK
    simp [hxK, h2]
  · simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- Left branch of the slice recursion: the first split of `F ∪ K` keeps exactly `F1 ∪ K`, and the core is `K`. -/
private theorem slice_hA {sp : Finset ι → Finset ι} {θ kc : ℕ} (hkc : θ < kc) {F F1 K : Finset ι}
    (hDK : Disjoint F K) (hK : K.card = kc) (hF1 : F1 ⊆ F) :
    ((Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K) ∧ θ < (F1 ∪ K).card ∧ sp (F ∪ K) = F1 ∪ K) ↔
      (F1 = sp (F ∪ K) \ K ∧ K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K) := by
  have hdF1 : Disjoint F1 K := Finset.disjoint_of_subset_left hF1 hDK
  constructor
  · rintro ⟨⟨_, hco⟩, _, hsp⟩
    have hKs : K ⊆ sp (F ∪ K) := by
      rw [hsp]
      exact fun x hx => Finset.mem_union_right _ hx
    refine ⟨?_, hKs, by rw [hsp]; exact hco⟩
    rw [hsp, Finset.union_sdiff_cancel_right hdF1]
  · rintro ⟨rfl, hKs, hco⟩
    have hu : sp (F ∪ K) \ K ∪ K = sp (F ∪ K) := Finset.sdiff_union_of_subset hKs
    refine ⟨⟨Finset.sdiff_disjoint, ?_⟩, ?_, hu.symm⟩
    · rw [hu]
      exact hco
    · rw [hu]
      exact lt_of_lt_of_le hkc (by rw [← hK]; exact Finset.card_le_card hKs)

/-- Right branch of the slice recursion: the first split of `F ∪ K` removes exactly `F \ F1`, and `K` is the core
of `F1 ∪ K = (F ∪ K) \ sp (F ∪ K)`. -/
private theorem slice_hB {sp : Finset ι → Finset ι} {θ : ℕ} {F F1 K : Finset ι}
    (hDK : Disjoint F K) (hF1 : F1 ⊆ F) (hsub : sp (F ∪ K) ⊆ F ∪ K) :
    ((Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K) ∧ ¬ θ < (F \ F1).card ∧ θ < (F1 ∪ K).card ∧
        sp (F ∪ K) = F \ F1) ↔
      (F1 = F \ sp (F ∪ K) ∧ Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
        θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K) := by
  constructor
  · rintro ⟨⟨_, hco⟩, hθS, hθN, hsp⟩
    have hMN : (F ∪ K) \ sp (F ∪ K) = F1 ∪ K := by
      rw [hsp]
      exact slice_sdiff_eq hF1 hDK
    have hsubF : sp (F ∪ K) ⊆ F := by
      rw [hsp]
      exact Finset.sdiff_subset
    have hdisj : Disjoint (sp (F ∪ K)) K := Finset.disjoint_of_subset_left hsubF hDK
    refine ⟨?_, hdisj, by rw [hsp]; exact hθS, by rw [hMN]; exact hθN, by rw [hMN]; exact hco⟩
    rw [hsp, Finset.sdiff_sdiff_eq_self hF1]
  · rintro ⟨rfl, hdisj, hθS, hθN, hco⟩
    have hsubF : sp (F ∪ K) ⊆ F := fun x hx => by
      rcases Finset.mem_union.1 (hsub hx) with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.1 hdisj hx)
    have hSeq : F \ (F \ sp (F ∪ K)) = sp (F ∪ K) := Finset.sdiff_sdiff_eq_self hsubF
    have hMN : (F ∪ K) \ sp (F ∪ K) = (F \ sp (F ∪ K)) ∪ K := slice_sdiff_eq2 hdisj
    refine ⟨⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hDK, ?_⟩, ?_, ?_, hSeq.symm⟩
    · rw [← hMN]
      exact hco
    · rw [hSeq]
      exact hθS
    · rw [← hMN]
      exact hθN

/-- Final identity for the core: `coreSet (F ∪ K) = K` iff the left or the right split branch reproduces `K`. -/
private theorem slice_core_iff {sp : Finset ι → Finset ι} (hS : IsSplitRule sp) {θ kc : ℕ} (hθ : 1 ≤ θ)
    (hkc : θ < kc) {F K : Finset ι} (hne : F.Nonempty) (hDK : Disjoint F K) (hK : K.card = kc) :
    coreSet sp θ (F ∪ K) = K ↔
      (K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K) ∨
      (Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧ θ < ((F ∪ K) \ sp (F ∪ K)).card ∧
        coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K) := by
  have hKM : K.card ≤ (F ∪ K).card := Finset.card_le_card (fun x hx => Finset.mem_union_right _ hx)
  have hM2 : 2 ≤ (F ∪ K).card := by omega
  constructor
  · intro hco
    by_cases hL : θ < (sp (F ∪ K)).card
    · rw [coreSet_left hS hM2 hL] at hco
      refine Or.inl ⟨?_, hco⟩
      have hsub := coreSet_subset sp hS θ (sp (F ∪ K))
      rw [hco] at hsub
      exact hsub
    · by_cases hR : θ < ((F ∪ K) \ sp (F ∪ K)).card
      · rw [coreSet_right hS hM2 hL hR] at hco
        refine Or.inr ⟨?_, hL, hR, hco⟩
        have hsub := coreSet_subset sp hS θ ((F ∪ K) \ sp (F ∪ K))
        rw [hco] at hsub
        exact Finset.disjoint_left.2 fun x hx hxK => (Finset.mem_sdiff.1 (hsub hxK)).2 hx
      · exfalso
        have hst : Stops sp θ (F ∪ K) := by
          unfold Stops
          exact ⟨hL, hR⟩
        rw [coreSet_of_stops sp hst] at hco
        obtain ⟨x, hx⟩ := hne
        have hxK : x ∈ K := by
          rw [← hco]
          exact Finset.mem_union_left _ hx
        exact Finset.disjoint_left.1 hDK hx hxK
  · rintro (⟨hKs, hco⟩ | ⟨hdisj, hθS, hθN, hco⟩)
    · have hL : θ < (sp (F ∪ K)).card :=
        lt_of_lt_of_le hkc (by rw [← hK]; exact Finset.card_le_card hKs)
      rw [coreSet_left hS hM2 hL]
      exact hco
    · rw [coreSet_right hS hM2 hθS hθN]
      exact hco

/-- Transfer of an `if` along an equivalence of conditions. -/
private theorem slice_ite_iff {P Q : Prop} [Decidable P] [Decidable Q] {x : ℝ} (h : P ↔ Q) :
    (if P then x else 0) = if Q then x else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.1 hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.2 hQ))]

/-- Nested `if`s transfer along an equivalence of the two conjunctions of conditions. -/
private theorem slice_nest_iff {P Q P' Q' : Prop} [Decidable P] [Decidable Q] [Decidable P'] [Decidable Q']
    {x : ℝ} (h : P ∧ Q ↔ P' ∧ Q') :
    (if P then (if Q then x else 0) else 0) = (if P' then (if Q' then x else 0) else 0) := by
  rw [← ite_and, ← ite_and]
  exact slice_ite_iff h

open Classical in
/-- Slice lemma: for a fixed free set `F` and every gate `g`, there are coefficients `q` making the datum of `F ∪ K`
a combination of the datum of `K`. -/
theorem slice {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {θ kc : ℕ} (hθ : 1 ≤ θ)
    (hkc : θ < kc) (g : ℕ) (F : Finset ι) :
    ∃ q : ℕ → ℝ, ∀ K : Finset ι, K.card = kc →
      (if Disjoint F K ∧ coreSet sp θ (F ∪ K) = K then sqVal C g (F ∪ K) else 0) =
        ∑ g' ∈ range C.size, q g' * (if Stops sp θ K then sqVal C g' K else 0) := by
  have hkc2 : 2 ≤ kc := by omega
  have key : ∀ F : Finset ι, ∀ γ : ℕ, ∃ q : ℕ → ℝ, ∀ K : Finset ι, K.card = kc →
      (if Disjoint F K ∧ coreSet sp θ (F ∪ K) = K then sqVal C γ (F ∪ K) else 0) =
        ∑ g' ∈ range C.size, q g' * (if Stops sp θ K then sqVal C g' K else 0) := by
    intro F
    induction F using Finset.strongInduction with
    | H F ih =>
      intro γ
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · -- base case `F = ∅`
        refine ⟨fun g' => if g' = γ then 1 else 0, fun K hK => ?_⟩
        have h2 : 2 ≤ K.card := by omega
        simp only [Finset.empty_union, Finset.disjoint_empty_left, true_and, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        by_cases hγ : γ < C.size
        · simp [hγ, coreSet_eq_self_iff hS.1 h2]
        · simp [hγ, sqVal_of_ge C (not_lt.mp hγ)]
      · -- step `F ≠ ∅`
        have hmemT : ∀ F1 : Finset ι, F1 ∈ F.powerset.erase F ↔ F1 ⊂ F := by
          intro F1
          rw [Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne]
          exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
        have H : ∀ F1 : Finset ι, ∀ γ' : ℕ, ∃ q : ℕ → ℝ, F1 ∈ F.powerset.erase F →
            ∀ K : Finset ι, K.card = kc →
              (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then sqVal C γ' (F1 ∪ K) else 0) =
                ∑ g' ∈ range C.size, q g' * (if Stops sp θ K then sqVal C g' K else 0) := by
          intro F1 γ'
          by_cases hF1 : F1 ∈ F.powerset.erase F
          · obtain ⟨q, hq⟩ := ih F1 ((hmemT F1).1 hF1) γ'
            exact ⟨q, fun _ => hq⟩
          · exact ⟨fun _ => 0, fun h => absurd h hF1⟩
        choose Q hQ using H
        obtain ⟨κ, -, hκ⟩ := level_pair hS γ
        obtain ⟨cL, hcL⟩ : ∃ cL : Finset ι → ℕ → ℝ, ∀ F1 g', cL F1 g' =
            if θ < F1.card + kc then ∑ t ∈ range C.size, κ t * lamL C t g' (F \ F1) else 0 :=
          ⟨_, fun _ _ => rfl⟩
        obtain ⟨cR, hcR⟩ : ∃ cR : Finset ι → ℕ → ℝ, ∀ F1 g', cR F1 g' =
            if ¬ θ < (F \ F1).card ∧ θ < F1.card + kc then
              ∑ t ∈ range C.size, κ t * lamR C t g' (F \ F1) else 0 :=
          ⟨_, fun _ _ => rfl⟩
        refine ⟨fun γ'' => ∑ F1 ∈ F.powerset.erase F, ∑ g' ∈ range C.size,
          (cL F1 g' + cR F1 g') * Q F1 g' γ'', ?_⟩
        intro K hK
        have hKne : K.Nonempty := Finset.card_pos.1 (by omega)
        -- swap the sums: the right side becomes a sum over `F1` and `g'` of the left sides
        have hR : (∑ γ'' ∈ range C.size, (∑ F1 ∈ F.powerset.erase F, ∑ g' ∈ range C.size,
            (cL F1 g' + cR F1 g') * Q F1 g' γ'') *
              (if Stops sp θ K then sqVal C γ'' K else 0)) =
            ∑ F1 ∈ F.powerset.erase F, ∑ g' ∈ range C.size,
              (cL F1 g' + cR F1 g') *
                (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then sqVal C g' (F1 ∪ K) else 0) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun F1 hF1 => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g' _ => ?_
          rw [hQ F1 g' hF1 K hK, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ'' _ => by ring
        rw [hR]
        -- the two mulPair sums, for the left and the right orientation
        have hsumL : ∀ F1 : Finset ι, ∑ g' ∈ range C.size, cL F1 g' * sqVal C g' (F1 ∪ K) =
            if θ < F1.card + kc then ∑ t ∈ range C.size, κ t * mulPair C t (F1 ∪ K) (F \ F1) else 0 := by
          intro F1
          have hT2 : 2 ≤ (F1 ∪ K).card := by
            have : K.card ≤ (F1 ∪ K).card :=
              Finset.card_le_card (fun x hx => Finset.mem_union_right _ hx)
            omega
          by_cases h : θ < F1.card + kc
          · simp only [hcL, if_pos h]
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [mulPair_left_big C t hT2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g' _ => by ring
          · simp only [hcL, if_neg h, zero_mul, Finset.sum_const_zero, if_false]
        have hsumR : ∀ F1 : Finset ι, ∑ g' ∈ range C.size, cR F1 g' * sqVal C g' (F1 ∪ K) =
            if ¬ θ < (F \ F1).card ∧ θ < F1.card + kc then
              ∑ t ∈ range C.size, κ t * mulPair C t (F \ F1) (F1 ∪ K) else 0 := by
          intro F1
          have hT2 : 2 ≤ (F1 ∪ K).card := by
            have : K.card ≤ (F1 ∪ K).card :=
              Finset.card_le_card (fun x hx => Finset.mem_union_right _ hx)
            omega
          by_cases h : ¬ θ < (F \ F1).card ∧ θ < F1.card + kc
          · simp only [hcR, if_pos h]
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [mulPair_right_big C t hT2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g' _ => by ring
          · simp only [hcR, if_neg h, zero_mul, Finset.sum_const_zero, if_false]
        have hsplitF : ∀ F1 : Finset ι,
            (∑ g' ∈ range C.size, (cL F1 g' + cR F1 g') *
              (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then sqVal C g' (F1 ∪ K) else 0)) =
            (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then
              ((if θ < F1.card + kc then ∑ t ∈ range C.size, κ t * mulPair C t (F1 ∪ K) (F \ F1) else 0) +
               (if ¬ θ < (F \ F1).card ∧ θ < F1.card + kc then
                  ∑ t ∈ range C.size, κ t * mulPair C t (F \ F1) (F1 ∪ K) else 0))
            else 0) := by
          intro F1
          by_cases hI : Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K
          · simp only [hI, true_and, and_self, if_true, add_mul, Finset.sum_add_distrib]
            rw [hsumL F1, hsumR F1]
          · simp only [hI, if_false, mul_zero, Finset.sum_const_zero]
        -- the two level-pair evaluations of the mulPair sums
        have hLF : ∀ F1 ∈ F.powerset.erase F,
            ∑ t ∈ range C.size, κ t * mulPair C t (F1 ∪ K) (F \ F1) =
              if Disjoint (F1 ∪ K) (F \ F1) ∧ sp (F ∪ K) = F1 ∪ K then sqVal C γ (F ∪ K) else 0 := by
          intro F1 hF1
          have hF1s := (hmemT F1).1 hF1
          have hN : (F1 ∪ K).Nonempty := Finset.Nonempty.mono (fun x hx => Finset.mem_union_right _ hx) hKne
          obtain ⟨x, hxF, hxF1⟩ := Finset.exists_of_ssubset hF1s
          have hSne : (F \ F1).Nonempty := ⟨x, Finset.mem_sdiff.2 ⟨hxF, hxF1⟩⟩
          have hL := hκ (F1 ∪ K) (F \ F1) hN hSne
          rw [slice_union_eq hF1s.subset] at hL
          exact hL
        have hRF : ∀ F1 ∈ F.powerset.erase F,
            ∑ t ∈ range C.size, κ t * mulPair C t (F \ F1) (F1 ∪ K) =
              if Disjoint (F \ F1) (F1 ∪ K) ∧ sp (F ∪ K) = F \ F1 then sqVal C γ (F ∪ K) else 0 := by
          intro F1 hF1
          have hF1s := (hmemT F1).1 hF1
          have hN : (F1 ∪ K).Nonempty := Finset.Nonempty.mono (fun x hx => Finset.mem_union_right _ hx) hKne
          obtain ⟨x, hxF, hxF1⟩ := Finset.exists_of_ssubset hF1s
          have hSne : (F \ F1).Nonempty := ⟨x, Finset.mem_sdiff.2 ⟨hxF, hxF1⟩⟩
          have hR' := hκ (F \ F1) (F1 ∪ K) hSne hN
          have hSN : (F \ F1) ∪ (F1 ∪ K) = F ∪ K := by
            rw [Finset.union_comm (F \ F1) (F1 ∪ K)]
            exact slice_union_eq hF1s.subset
          rw [hSN] at hR'
          exact hR'
        by_cases hDK : Disjoint F K
        · -- the disjoint case `K ∩ F = ∅`
          have hM2 : 2 ≤ (F ∪ K).card := by
            have : K.card ≤ (F ∪ K).card :=
              Finset.card_le_card (fun x hx => Finset.mem_union_right _ hx)
            omega
          obtain ⟨hMsub, hMne, hMne'⟩ := hS.1 (F ∪ K) hM2
          -- the two candidate free sets: `a` (left branch) and `b` (right branch)
          have hTa : K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K →
              sp (F ∪ K) \ K ∈ F.powerset.erase F := by
            intro hLp
            refine (hmemT _).2 (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun ha => ?_⟩)
            · rcases Finset.mem_union.1 (hMsub (Finset.mem_sdiff.1 hx).1) with h | h
              · exact h
              · exact absurd h (Finset.mem_sdiff.1 hx).2
            · apply hMne'
              apply Finset.Subset.antisymm hMsub
              intro x hx
              rcases Finset.mem_union.1 hx with hxF | hxK
              · have hx' : x ∈ sp (F ∪ K) \ K := by
                  rw [ha]
                  exact hxF
                exact (Finset.mem_sdiff.1 hx').1
              · exact hLp.1 hxK
          have hTb : (Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
              θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K) →
              F \ sp (F ∪ K) ∈ F.powerset.erase F := by
            intro hRp
            refine (hmemT _).2 (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun hb => ?_⟩)
            obtain ⟨x, hx⟩ := hMne
            rcases Finset.mem_union.1 (hMsub hx) with hxF | hxK
            · have hx' : x ∈ F \ sp (F ∪ K) := by
                rw [hb]
                exact hxF
              exact (Finset.mem_sdiff.1 hx').2 hx
            · exact Finset.disjoint_left.1 hRp.1 hx hxK
          -- the summand for each `F1`, evaluated via the left and right characterisations
          have hpt : ∀ F1 ∈ F.powerset.erase F,
              (∑ g' ∈ range C.size, (cL F1 g' + cR F1 g') *
                (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then sqVal C g' (F1 ∪ K) else 0)) =
              (if F1 = sp (F ∪ K) \ K then
                (if K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K then sqVal C γ (F ∪ K) else 0)
              else 0) +
              (if F1 = F \ sp (F ∪ K) then
                (if Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
                    θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K then
                  sqVal C γ (F ∪ K)
                else 0)
              else 0) := by
            intro F1 hF1
            have hF1s := (hmemT F1).1 hF1
            have hF1sub : F1 ⊆ F := hF1s.subset
            have hD1 : Disjoint (F1 ∪ K) (F \ F1) := slice_disj hDK
            have hD2 : Disjoint (F \ F1) (F1 ∪ K) := hD1.symm
            have hcardI : Disjoint F1 K → (F1 ∪ K).card = F1.card + kc := fun h => by
              rw [Finset.card_union_of_disjoint h, hK]
            rw [hsplitF F1, hLF F1 hF1, hRF F1 hF1]
            simp only [hD1, hD2, true_and]
            have hA := slice_hA (sp := sp) hkc hDK hK hF1sub
            have hB := slice_hB (sp := sp) (θ := θ) hDK hF1sub hMsub
            by_cases hI : Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K
            · rw [if_pos hI]
              have hcard := hcardI hI.1
              have hA' : θ < F1.card + kc ∧ sp (F ∪ K) = F1 ∪ K ↔
                  F1 = sp (F ∪ K) \ K ∧ (K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K) := by
                rw [← hcard]
                constructor
                · rintro ⟨h1, h2⟩
                  exact hA.1 ⟨hI, h1, h2⟩
                · intro h
                  exact ⟨(hA.2 h).2.1, (hA.2 h).2.2⟩
              have hB' : (¬ θ < (F \ F1).card ∧ θ < F1.card + kc) ∧ sp (F ∪ K) = F \ F1 ↔
                  F1 = F \ sp (F ∪ K) ∧ (Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
                    θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K) := by
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  exact hB.1 ⟨hI, h1, by rw [hcard]; exact h2, h3⟩
                · intro h
                  have h' := hB.2 h
                  exact ⟨⟨h'.2.1, by rw [← hcard]; exact h'.2.2.1⟩, h'.2.2.2⟩
              congr 1
              · exact slice_nest_iff hA'
              · exact slice_nest_iff hB'
            · -- `F1` does not contribute when the disjointness fails
              have z1 : (if F1 = sp (F ∪ K) \ K then
                  (if K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K then sqVal C γ (F ∪ K) else 0)
                else 0) = 0 := by
                rw [← ite_and, if_neg (fun h => hI (hA.2 h).1)]
              have z2 : (if F1 = F \ sp (F ∪ K) then
                  (if Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
                    θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K then
                    sqVal C γ (F ∪ K)
                  else 0)
                else 0) = 0 := by
                rw [← ite_and, if_neg (fun h => hI (hB.2 h).1)]
              rw [if_neg hI, z1, z2, add_zero]
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          by_cases hLp : K ⊆ sp (F ∪ K) ∧ coreSet sp θ (sp (F ∪ K)) = K
          · have hRp : ¬ (Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
                θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K) := by
              rintro ⟨hd, -⟩
              obtain ⟨x, hx⟩ := hKne
              exact Finset.disjoint_left.1 hd (hLp.1 hx) hx
            have hcore := (slice_core_iff hS.1 hθ hkc hFne hDK hK).2 (Or.inl hLp)
            rw [if_pos (show Disjoint F K ∧ coreSet sp θ (F ∪ K) = K from ⟨hDK, hcore⟩),
              if_pos (hTa hLp), if_pos hLp, if_neg hRp]
            simp
          · by_cases hRp : Disjoint (sp (F ∪ K)) K ∧ ¬ θ < (sp (F ∪ K)).card ∧
                θ < ((F ∪ K) \ sp (F ∪ K)).card ∧ coreSet sp θ ((F ∪ K) \ sp (F ∪ K)) = K
            · have hcore := (slice_core_iff hS.1 hθ hkc hFne hDK hK).2 (Or.inr hRp)
              rw [if_pos (show Disjoint F K ∧ coreSet sp θ (F ∪ K) = K from ⟨hDK, hcore⟩),
                if_neg hLp, if_pos (hTb hRp), if_pos hRp]
              simp
            · have hcore : ¬ coreSet sp θ (F ∪ K) = K := fun h => by
                rcases (slice_core_iff hS.1 hθ hkc hFne hDK hK).1 h with h' | h'
                · exact hLp h'
                · exact hRp h'
              rw [if_neg (fun h => hcore h.2), if_neg hLp, if_neg hRp]
              simp
        · -- the non-disjoint case: both sides vanish
          have hz : ∀ F1 ∈ F.powerset.erase F,
              (∑ g' ∈ range C.size, (cL F1 g' + cR F1 g') *
                (if Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K then sqVal C g' (F1 ∪ K) else 0)) = 0 := by
            intro F1 hF1
            have hF1s := (hmemT F1).1 hF1
            obtain ⟨x, hxF, hxK⟩ := Finset.not_disjoint_iff.1 hDK
            rw [hsplitF F1, hLF F1 hF1, hRF F1 hF1]
            by_cases hx1 : x ∈ F1
            · have hI : ¬ (Disjoint F1 K ∧ coreSet sp θ (F1 ∪ K) = K) :=
                fun h => Finset.disjoint_left.1 h.1 hx1 hxK
              rw [if_neg hI]
            · have hnd : ¬ Disjoint (F1 ∪ K) (F \ F1) := fun h =>
                Finset.disjoint_left.1 h (Finset.mem_union_right _ hxK) (Finset.mem_sdiff.2 ⟨hxF, hx1⟩)
              have hnd' : ¬ Disjoint (F \ F1) (F1 ∪ K) := fun h => hnd h.symm
              simp [hnd, hnd']
          rw [if_neg (show ¬ (Disjoint F K ∧ coreSet sp θ (F ∪ K) = K) from fun h => hDK h.1),
            Finset.sum_eq_zero hz]
  exact key F g
