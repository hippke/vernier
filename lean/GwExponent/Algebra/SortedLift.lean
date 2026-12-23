-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# The sorted lift of a cube function (package `SortedLift`)

For an injective position map `pos : ι → ℕ`, the series supported on `pos`-increasing nonempty words with
coefficient `f̂(set I)` is an ordered lift of `F - F(0)`, supported on length `≤ |ι|`, with `‖g‖² = σ²`
(no norm loss). This is "the unique π-sorted lift with ‖g‖ = σ" of LOWER.md Cor. 2.2 / 2.3 (b).

Source: LOWER.md Cor. 2.2, proof.

Proof plan.
1. `List.IsChain (pos · < pos ·)` ⇒ `pos` strictly increasing along the word ⇒ `Nodup`
   (`List.IsChain.pairwise` for transitive relations, `List.Pairwise.nodup`-style), so length `≤ |ι|`
   (`List.Nodup.length_le_card`).
2. For `w : Fin j → ι`, `List.ofFn w` is `pos`-sorted iff `pos ∘ w` is strictly monotone
   (`List.isChain_ofFn`-type lemma or `List.pairwise_ofFn` + `StrictMono`). For each `j`-set `S` there is
   exactly one such `w` with image `S`: `w = (S.map ⟨pos,…⟩).orderEmbOfFin` transported back
   (`Finset.orderEmbOfFin`, `Finset.orderEmbOfFin_unique`). Use `Finset.sum_bij`/`Finset.sum_nbij'` between
   `{w : pos-sorted}` and `powersetCard j univ`.
3. Then `wordPart (sortedLift pos f) j y = degPart f j y` (`j ≥ 1`; `List.ofFn w = [] ↔ j = 0`), and
   `lenNormSq = degNormSq`, so `normSqUpTo … |ι| = ∑_{1≤j≤|ι|} ‖f_j‖² = nullVar f`
   (`nullVar_eq_sum_degNormSq`; the `j = 0` term is `0` since the empty word is removed).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helpers: pos-chains, sorted words, the sorted bijection -/

/-- A chain of the strict order `pos · < pos ·` is a `Nodup` list. -/
private lemma sl_chain_nodup (pos : ι → ℕ) {I : List ι}
    (h : List.IsChain (fun a b => pos a < pos b) I) : I.Nodup := by
  haveI : Trans (fun a b : ι => pos a < pos b) (fun a b : ι => pos a < pos b)
      (fun a b : ι => pos a < pos b) := ⟨fun h1 h2 => lt_trans h1 h2⟩
  rw [List.isChain_iff_pairwise] at h
  exact h.imp (fun {a b} hab heq => by subst heq; exact lt_irrefl _ hab)

/-- A word `ofFn w` is a `pos`-chain iff `pos ∘ w` is strictly monotone. -/
private lemma sl_chain_ofFn_iff (pos : ι → ℕ) {j : ℕ} (w : Fin j → ι) :
    List.IsChain (fun a b => pos a < pos b) (List.ofFn w) ↔ StrictMono (pos ∘ w) := by
  haveI : Trans (fun a b : ι => pos a < pos b) (fun a b : ι => pos a < pos b)
      (fun a b : ι => pos a < pos b) := ⟨fun h1 h2 => lt_trans h1 h2⟩
  rw [List.isChain_iff_pairwise, List.pairwise_ofFn]
  exact Iff.rfl

/-- The sorted lift vanishes on every word that is not `pos`-sorted. -/
private lemma sl_sortedLift_zero (pos : ι → ℕ) (f : (ι → Bool) → ℝ) {j : ℕ} (w : Fin j → ι)
    (hm : ¬ StrictMono (pos ∘ w)) : sortedLift pos f (List.ofFn w) = 0 := by
  by_cases h : List.ofFn w = []
  · simp [sortedLift, h]
  · have hc : ¬ List.IsChain (fun a b => pos a < pos b) (List.ofFn w) :=
      fun hc => hm ((sl_chain_ofFn_iff pos w).1 hc)
    simp [sortedLift, fullSorted, h, hc]

/-- On a `pos`-sorted word of length `j ≥ 1` the sorted lift is the Walsh coefficient of its support set. -/
private lemma sl_sortedLift_ofFn (pos : ι → ℕ) (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (w : Fin j → ι) (hw : StrictMono (pos ∘ w)) :
    sortedLift pos f (List.ofFn w) = walsh f (univ.image w) := by
  have hne : List.ofFn w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
    omega
  unfold sortedLift fullSorted
  rw [if_neg hne, if_pos ((sl_chain_ofFn_iff pos w).2 hw)]
  congr 1
  ext i
  simp [List.mem_ofFn']

/-- Two `pos`-sorted words with the same support set coincide (`pos` injective). -/
private lemma sl_sorted_unique (pos : ι → ℕ) (hpos : Function.Injective pos) {j : ℕ}
    (w1 w2 : Fin j → ι) (h1 : StrictMono (pos ∘ w1)) (h2 : StrictMono (pos ∘ w2))
    (heq : univ.image w1 = univ.image w2) : w1 = w2 := by
  have hinj1 : Function.Injective w1 := h1.injective.of_comp
  have hP : ((univ.image w1).image pos).card = j := by
    rw [Finset.card_image_of_injective _ hpos, Finset.card_image_of_injective _ hinj1,
      Finset.card_univ, Fintype.card_fin]
  have hmem1 : ∀ x, pos (w1 x) ∈ (univ.image w1).image pos := fun x =>
    Finset.mem_image.2 ⟨w1 x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩
  have hmem2 : ∀ x, pos (w2 x) ∈ (univ.image w1).image pos := fun x =>
    Finset.mem_image.2 ⟨w2 x, by rw [heq]; exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩
  have e1 := Finset.orderEmbOfFin_unique hP hmem1 h1
  have e2 := Finset.orderEmbOfFin_unique hP hmem2 h2
  have hcomp : pos ∘ w1 = pos ∘ w2 := e1.trans e2.symm
  funext x
  exact hpos (congrFun hcomp x)

/-- Every `j`-subset of `ι` is the support of a `pos`-sorted word of length `j`. -/
private lemma sl_exists_sorted (pos : ι → ℕ) (hpos : Function.Injective pos) {j : ℕ} (S : Finset ι)
    (hS : S.card = j) : ∃ w : Fin j → ι, StrictMono (pos ∘ w) ∧ univ.image w = S := by
  have hP : (S.image pos).card = j := by
    rw [Finset.card_image_of_injective _ hpos, hS]
  have hex : ∀ t : Fin j, ∃ i ∈ S, pos i = (S.image pos).orderEmbOfFin hP t := fun t => by
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem (S.image pos) hP t)
    exact ⟨i, hi, hie⟩
  choose w hwS hwe using hex
  have hmono : StrictMono (pos ∘ w) := by
    have hfun : pos ∘ w = (S.image pos).orderEmbOfFin hP := funext hwe
    rw [hfun]
    exact ((S.image pos).orderEmbOfFin hP).strictMono
  refine ⟨w, hmono, ?_⟩
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact hwS t
  · intro hi
    have hmem : pos i ∈ Set.range ((S.image pos).orderEmbOfFin hP) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem pos hi
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, hpos ((hwe t).trans ht)⟩

/-- Reindexing a sum over all words `Fin j → ι` by the support sets of the `pos`-sorted words:
a word term vanishing off the sorted words and equal to `H (support)` on them gives `∑_{|S| = j} H S`. -/
private lemma sl_sum_sorted (pos : ι → ℕ) (hpos : Function.Injective pos) {j : ℕ}
    (F : (Fin j → ι) → ℝ) (H : Finset ι → ℝ)
    (hF0 : ∀ w, ¬ StrictMono (pos ∘ w) → F w = 0)
    (hF : ∀ w, StrictMono (pos ∘ w) → F w = H (univ.image w)) :
    ∑ w, F w = ∑ S ∈ (univ : Finset ι).powersetCard j, H S := by
  classical
  have hfilt : ∑ w, F w = ∑ w ∈ (univ : Finset (Fin j → ι)).filter (fun w => StrictMono (pos ∘ w)), F w :=
    (Finset.sum_filter_of_ne fun w _ hw => by
      by_contra hm
      exact hw (hF0 w hm)).symm
  rw [hfilt]
  refine Finset.sum_bij (fun w _ => univ.image w) ?_ ?_ ?_ ?_
  · intro w hw
    have hw' := (Finset.mem_filter.1 hw).2
    refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hw'.injective.of_comp, Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb heq
    exact sl_sorted_unique pos hpos a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 heq
  · intro S hS
    obtain ⟨_, hSc⟩ := Finset.mem_powersetCard.1 hS
    obtain ⟨w, hw, hwS⟩ := sl_exists_sorted pos hpos S hSc
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, hwS⟩
  · intro w hw
    exact hF w (Finset.mem_filter.1 hw).2

/-! ### The three statements -/

theorem sortedLift_supported (pos : ι → ℕ) (f : (ι → Bool) → ℝ) :
    SupportedLen (sortedLift pos f) (Fintype.card ι) := by
  intro I hI
  by_cases hnil : I = []
  · subst hnil
    simp at hI
  by_cases hc : List.IsChain (fun a b => pos a < pos b) I
  · exfalso
    have hcard : I.toFinset.card = I.length := List.toFinset_card_of_nodup (sl_chain_nodup pos hc)
    have hle : I.toFinset.card ≤ Fintype.card ι := Finset.card_le_univ _
    omega
  · simp only [sortedLift, fullSorted, if_neg hnil, if_neg hc]

theorem sortedLift_isLift (pos : ι → ℕ) (hpos : Function.Injective pos) (f : (ι → Bool) → ℝ) :
    IsLift f (sortedLift pos f) := by
  unfold IsLift wordPart degPart
  intro j hj y
  refine sl_sum_sorted pos hpos (fun w => sortedLift pos f (List.ofFn w) * ∏ t, y (w t))
    (fun S => walsh f S * ∏ i ∈ S, y i) (fun w hm => ?_) (fun w hm => ?_)
  · rw [sl_sortedLift_zero pos f w hm, zero_mul]
  · have hinj : Function.Injective w := hm.injective.of_comp
    rw [sl_sortedLift_ofFn pos f hj w hm, Finset.prod_image hinj.injOn]

theorem sortedLift_normSq (pos : ι → ℕ) (hpos : Function.Injective pos) (f : (ι → Bool) → ℝ) :
    normSqUpTo (sortedLift pos f) (Fintype.card ι) = nullVar f := by
  have hlen : ∀ j, 1 ≤ j → lenNormSq (sortedLift pos f) j = degNormSq f j := by
    intro j hj
    unfold lenNormSq degNormSq
    refine sl_sum_sorted pos hpos (fun w => sortedLift pos f (List.ofFn w) ^ 2)
      (fun S => walsh f S ^ 2) (fun w hm => ?_) (fun w hm => ?_)
    · rw [sl_sortedLift_zero pos f w hm]
      ring
    · rw [sl_sortedLift_ofFn pos f hj w hm]
  have hlen0 : lenNormSq (sortedLift pos f) 0 = 0 := by
    unfold lenNormSq
    simp [sortedLift]
  have hsub : Icc 1 (Fintype.card ι) ⊆ range (Fintype.card ι + 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  have hzero : ∀ x ∈ range (Fintype.card ι + 1), x ∉ Icc 1 (Fintype.card ι) →
      lenNormSq (sortedLift pos f) x = 0 := by
    intro x hx hx'
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Icc] at hx'
    have hx0 : x = 0 := by omega
    subst hx0
    exact hlen0
  rw [nullVar_eq_sum_degNormSq]
  unfold normSqUpTo
  rw [← Finset.sum_subset hsub hzero]
  exact Finset.sum_congr rfl fun j hj => hlen j (Finset.mem_Icc.1 hj).1

end GwExponent.Algebra
