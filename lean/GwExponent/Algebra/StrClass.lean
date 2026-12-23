-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrCount
import GwExponent.Algebra.StrMask
import GwExponent.Algebra.StrCore

/-!
# Class sums: any placement = multinomial × canonical placement (package `StrClass`)

For a row-symmetric `Φ` (e.g. `x(w) y^w` or `x(w)²` with `x ∈ V_k`), the sum over the injective words of a class
(any placement of the free rows and of the children) is `w1 k f` (case 1) resp. `w2 k f k1` (case 2) times the sum over the
canonical placement, which is the support of `strD1` resp. `strD2`. SPLIT Lemma 1.1 / Lemma 2.0's orbit count.

Proof plan.
- `class1_sum`: `count_place (R0 := univ) (R1 := rowsGe k f) (sel := sel1 sp (k - b))` with `Φ' w := [inj ∧ IsD1 … (sel1 …)
  ∧ |sel1| = k - f] Φ w`; invariance: `Function.Injective (w ∘ σ) ↔ …`, `univ.image (w ∘ σ) = univ.image w`; hypotheses of
  `count_place`: `sel1 ⊆ coreSet ⊆ image w` (`coreSet_subset`; `sp K ⊆ K` by the split rule, since
  `|K| > k - b ≥ 1` by `coreSet_card`, so `|K| ≥ 2`). The hypotheses `IsSplitRule sp` and `b < k` are needed: for an
  arbitrary `sp`, `sel1` need not lie in `M` and the identity fails. `card_rowsGe`, `Nat.choose_symm hf`, `w1`. In the canonical sum,
  `rowsGe.image w = sel1 (image w)` together with injectivity gives the card condition (`Finset.card_image_of_injective`).
- `class2_sum`: two applications: first `R0 = univ`, `R1 = rowsGe k f`, `sel M = coreSet sp (k-b) M` (the union of the two
  children); then `R0 = rowsGe k f`, `R1 = rowsIco k f (f + k1)`, `sel M = sp (coreSet …)`, with
  `Φ'' w = Φ' w · [(rowsGe k f).image w = coreSet …]`, invariant under permutations fixing the rows `< f` (they map
  `rowsGe k f` onto itself). In the end `(rowsGe k (f+k1)).image w = K \ sp K` from injectivity
  (`rowsGe k f = rowsIco k f (f+k1) ∪ rowsGe k (f+k1)` disjointly, `Finset.image_union`). `w2 = C(k,f) C(k-f,k1)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A permutation fixing the complement of `S` maps `S` into `S` (if `σ r ∉ S` then `σ (σ r) = σ r`, so `σ r = r`). -/
private theorem perm_mem_of_fix {k : ℕ} {S : Finset (Fin k)} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ r, r ∉ S → σ r = r) {r : Fin k} (hr : r ∈ S) : σ r ∈ S := by
  by_contra h
  have h1 : σ (σ r) = σ r := hσ _ h
  have h2 : σ r = r := σ.injective h1
  exact h (by rw [h2]; exact hr)

/-- A row permutation fixing the complement of `S` leaves the image of `S` unchanged. -/
private theorem image_perm_fix {k : ℕ} {S : Finset (Fin k)} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ r, r ∉ S → σ r = r) (w : Fin k → ι) : S.image (w ∘ σ) = S.image w := by
  have hσ' : ∀ r, r ∉ S → σ.symm r = r := fun r hr => by
    rw [Equiv.symm_apply_eq]
    exact (hσ r hr).symm
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨σ r, perm_mem_of_fix σ hσ hr, rfl⟩
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨σ.symm r, perm_mem_of_fix σ.symm hσ' hr, ?_⟩
    simp

/-- Injectivity of a row word is invariant under row permutations. -/
private theorem injective_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (w : Fin k → ι) :
    Function.Injective (w ∘ σ) ↔ Function.Injective w :=
  Equiv.injective_comp σ w

/-- The letter set of a word is invariant under row permutations. -/
private theorem univ_image_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (w : Fin k → ι) :
    (univ : Finset (Fin k)).image (w ∘ σ) = univ.image w :=
  image_perm_fix σ (fun r hr => absurd (Finset.mem_univ r) hr) w

/-- An injective word of length `k` has `k` letters. -/
private theorem card_univ_image {k : ℕ} {w : Fin k → ι} (hw : Function.Injective w) :
    (univ.image w).card = k := by
  rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]

/-- The iterated split keeps at least two letters when `θ ≥ 1` and `|M| ≥ 2`. -/
private theorem two_le_coreSet {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ : 1 ≤ θ)
    {M : Finset ι} (hM : 2 ≤ M.card) : 2 ≤ (coreSet sp θ M).card := by
  by_cases h : θ < M.card
  · have := coreSet_card hsp h
    omega
  · have hs : (sp M).card ≤ M.card := Finset.card_le_card (hsp M hM).1
    have hd : (M \ sp M).card ≤ M.card := Finset.card_le_card Finset.sdiff_subset
    have hstop : Stops sp θ M := by
      unfold Stops
      constructor <;> omega
    rw [coreSet_of_stops sp hstop]
    exact hM

/-- For a set `K` with at least two letters, `sp K ⊆ K` and the two parts of the split add up to `|K|`. -/
private theorem core_split {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {K : Finset ι} (hK : 2 ≤ K.card) :
    sp K ⊆ K ∧ (sp K).card + (K \ sp K).card = K.card := by
  refine ⟨(hsp K hK).1, ?_⟩
  have := Finset.card_sdiff_add_card_eq_card (hsp K hK).1
  omega

/-- The big child of a case-1 datum lies in the core. -/
private theorem sel1_subset_core {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} {M : Finset ι}
    (hc : 2 ≤ (coreSet sp θ M).card) : sel1 sp θ M ⊆ coreSet sp θ M := by
  unfold sel1
  split_ifs
  · exact (hsp _ hc).1
  · exact Finset.sdiff_subset

/-- Rows `≥ f + k1` are the rows `≥ f` minus the rows in `[f, f + k1)`. -/
private theorem rowsGe_succ (k f k1 : ℕ) : rowsGe k (f + k1) = rowsGe k f \ rowsIco k f (f + k1) := by
  ext r
  simp only [rowsGe, rowsIco, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Rows `≥ f` split into the rows in `[f, f + k1)` and the rows `≥ f + k1`. -/
private theorem rowsGe_split (k f k1 : ℕ) :
    rowsGe k f = rowsIco k f (f + k1) ∪ rowsGe k (f + k1) := by
  ext r
  simp only [rowsGe, rowsIco, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The rows `≥ f + k1` of an injective word: the letters of `rowsGe k f` minus those of `rowsIco`. -/
private theorem image_rowsGe_succ (k f k1 : ℕ) (w : Fin k → ι) (hi : Function.Injective w) :
    (rowsGe k (f + k1)).image w = (rowsGe k f).image w \ (rowsIco k f (f + k1)).image w := by
  rw [rowsGe_succ, Finset.image_sdiff _ _ hi]

/-- The rows `≥ f` split into the two images. -/
private theorem image_rowsGe_split (k f k1 : ℕ) (w : Fin k → ι) :
    (rowsGe k f).image w = (rowsIco k f (f + k1)).image w ∪ (rowsGe k (f + k1)).image w := by
  rw [← Finset.image_union, ← rowsGe_split]

/-- The rows `[f, f + k1)` lie in the rows `≥ f`. -/
private theorem rowsIco_subset_rowsGe (k f k1 : ℕ) : rowsIco k f (f + k1) ⊆ rowsGe k f := by
  intro r hr
  simp only [rowsIco, rowsGe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

open Classical in
/-- Pointwise identity behind `class1_sum`: the canonical placement of the big child gives the class indicator. -/
private theorem class1_pt {sp : Finset ι → Finset ι} {θ k f : ℕ} (hf : f ≤ k) (v : ℝ) (w : Fin k → ι) :
    (if (rowsGe k f).image w = sel1 sp θ (univ.image w) then
        (if Function.Injective w ∧ IsD1 sp θ (univ.image w) (sel1 sp θ (univ.image w)) ∧
          (sel1 sp θ (univ.image w)).card = k - f then v else 0) else 0) =
      (if Function.Injective w ∧ IsD1 sp θ (univ.image w) ((rowsGe k f).image w) then v else 0) := by
  by_cases hA : (rowsGe k f).image w = sel1 sp θ (univ.image w)
  · rw [if_pos hA]
    by_cases hi : Function.Injective w
    · have hc : (sel1 sp θ (univ.image w)).card = k - f := by
        rw [← hA, Finset.card_image_of_injective _ hi, card_rowsGe k f hf]
      rw [hA]
      simp only [hc, and_true]
    · simp [hi]
  · have hn : ¬ (Function.Injective w ∧ IsD1 sp θ (univ.image w) ((rowsGe k f).image w)) := by
      rintro ⟨-, hD⟩
      unfold IsD1 at hD
      exact hA hD.1
    rw [if_neg hA, if_neg hn]

open Classical in
theorem class1_sum {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {b k f : ℕ} (hbk : b < k) (hf : f ≤ k) (Φ : (Fin k → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → ι), Φ (w ∘ σ) = Φ w) :
    ∑ w : Fin k → ι, (if Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) (sel1 sp (k - b) (univ.image w)) ∧
        (sel1 sp (k - b) (univ.image w)).card = k - f then Φ w else 0) =
      (w1 k f : ℝ) * ∑ w : Fin k → ι,
        (if Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w) then Φ w else 0) := by
  have hkb : 1 ≤ k - b := by omega
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : (Fin k → ι) → ℝ, ∀ w, Φ' w = (if Function.Injective w ∧
      IsD1 sp (k - b) (univ.image w) (sel1 sp (k - b) (univ.image w)) ∧
      (sel1 sp (k - b) (univ.image w)).card = k - f then Φ w else 0) := ⟨_, fun w => rfl⟩
  have hinv : ∀ (σ : Equiv.Perm (Fin k)), (∀ r, r ∉ (univ : Finset (Fin k)) → σ r = r) →
      ∀ w : Fin k → ι, Φ' (w ∘ σ) = Φ' w := by
    intro σ _ w
    simp only [hΦ', univ_image_perm, injective_comp_perm, hΦ]
  have hsel : ∀ w : Fin k → ι, Φ' w ≠ 0 → Function.Injective w ∧
      sel1 sp (k - b) (univ.image w) ⊆ (univ : Finset (Fin k)).image w ∧
      (sel1 sp (k - b) (univ.image w)).card = (rowsGe k f).card := by
    intro w hw
    rw [hΦ'] at hw
    split_ifs at hw with hcond
    · obtain ⟨hi, hD, hc⟩ := hcond
      unfold IsD1 at hD
      obtain ⟨-, h8, -⟩ := hD
      have hM : 2 ≤ (univ.image w).card := by
        rw [card_univ_image hi]
        omega
      refine ⟨hi, ?_, ?_⟩
      · exact (sel1_subset_core hsp (two_le_coreSet hsp hkb hM)).trans (coreSet_subset sp hsp (k - b) _)
      · rw [card_rowsGe k f hf]
        exact hc
    · exact absurd rfl hw
  have key := count_place (k := k) univ (rowsGe k f) (Finset.subset_univ _) Φ' (sel1 sp (k - b)) hinv hsel
  have hc : (((univ : Finset (Fin k)).card.choose (rowsGe k f).card : ℕ) : ℝ) = (w1 k f : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin, card_rowsGe k f hf, w1, Nat.choose_symm hf]
  calc _ = ∑ w : Fin k → ι, Φ' w := by simp only [hΦ']
    _ = (((univ : Finset (Fin k)).card.choose (rowsGe k f).card : ℕ) : ℝ) * ∑ w : Fin k → ι,
          (if (rowsGe k f).image w = sel1 sp (k - b) (univ.image w) then Φ' w else 0) := key
    _ = (w1 k f : ℝ) * ∑ w : Fin k → ι,
          (if Function.Injective w ∧ IsD1 sp (k - b) (univ.image w) ((rowsGe k f).image w) then Φ w else 0) := by
        rw [hc]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hΦ']
        exact class1_pt hf (Φ w) w

open Classical in
/-- Pointwise identity behind the second step of `class2_sum`, for one row word. -/
private theorem class2_pt {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ k f k1 : ℕ} (hf : f + k1 ≤ k)
    (v : ℝ) (w : Fin k → ι) :
    (if (rowsIco k f (f + k1)).image w = sp (coreSet sp θ (univ.image w)) then
        (if (rowsGe k f).image w = coreSet sp θ (univ.image w) then
          (if Function.Injective w ∧
              IsD2 sp θ (univ.image w) (sp (coreSet sp θ (univ.image w)))
                (coreSet sp θ (univ.image w) \ sp (coreSet sp θ (univ.image w))) ∧
              (sp (coreSet sp θ (univ.image w))).card = k1 ∧
              (coreSet sp θ (univ.image w) \ sp (coreSet sp θ (univ.image w))).card = k - f - k1
            then v else 0)
        else 0)
      else 0) =
    (if Function.Injective w ∧ IsD2 sp θ (univ.image w) ((rowsIco k f (f + k1)).image w)
        ((rowsGe k (f + k1)).image w) then v else 0) := by
  by_cases hI : (rowsIco k f (f + k1)).image w = sp (coreSet sp θ (univ.image w))
  · rw [if_pos hI]
    by_cases hG : (rowsGe k f).image w = coreSet sp θ (univ.image w)
    · rw [if_pos hG]
      by_cases hi : Function.Injective w
      · have hc1 : (sp (coreSet sp θ (univ.image w))).card = k1 := by
          rw [← hI, Finset.card_image_of_injective _ hi, card_rowsIco k f (f + k1) (by omega) hf]
          omega
        have hX : (rowsGe k (f + k1)).image w =
            coreSet sp θ (univ.image w) \ sp (coreSet sp θ (univ.image w)) := by
          rw [image_rowsGe_succ k f k1 w hi, hG, hI]
        have hc2 : (coreSet sp θ (univ.image w) \ sp (coreSet sp θ (univ.image w))).card = k - f - k1 := by
          rw [← hX, Finset.card_image_of_injective _ hi, card_rowsGe k (f + k1) (by omega)]
          omega
        rw [hI, hX, hc1, hc2]
        simp
      · simp [hi]
    · rw [if_neg hG]
      symm
      rw [if_neg]
      rintro ⟨-, hD⟩
      unfold IsD2 at hD
      obtain ⟨hA, hB, h8A, h8B⟩ := hD
      have h1 : (coreSet sp θ (univ.image w) \ sp (coreSet sp θ (univ.image w))).card ≤
          (coreSet sp θ (univ.image w)).card := Finset.card_le_card Finset.sdiff_subset
      rw [← hB] at h1
      have hK : 2 ≤ (coreSet sp θ (univ.image w)).card := by omega
      obtain ⟨hsub, -⟩ := core_split hsp hK
      apply hG
      rw [image_rowsGe_split k f k1 w, hA, hB, Finset.union_sdiff_of_subset hsub]
  · rw [if_neg hI]
    symm
    rw [if_neg]
    rintro ⟨-, hD⟩
    unfold IsD2 at hD
    exact hI hD.1

open Classical in
theorem class2_sum {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {b k f k1 : ℕ} (hbk : b < k) (hf : f + k1 ≤ k) (Φ : (Fin k → ι) → ℝ)
    (hΦ : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → ι), Φ (w ∘ σ) = Φ w) :
    ∑ w : Fin k → ι, (if Function.Injective w ∧
        IsD2 sp (k - b) (univ.image w) (sp (coreSet sp (k - b) (univ.image w)))
          (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))) ∧
        (sp (coreSet sp (k - b) (univ.image w))).card = k1 ∧
        (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card = k - f - k1
        then Φ w else 0) =
      (w2 k f k1 : ℝ) * ∑ w : Fin k → ι,
        (if Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
            ((rowsGe k (f + k1)).image w) then Φ w else 0) := by
  have hkb : 1 ≤ k - b := by omega
  have hfk : f ≤ k := by omega
  have hf2 : f + k1 ≤ k := hf
  -- first step: the class condition on the two children (`Φ1`)
  obtain ⟨Φ1, hΦ1⟩ : ∃ Φ1 : (Fin k → ι) → ℝ, ∀ w, Φ1 w = (if Function.Injective w ∧
      IsD2 sp (k - b) (univ.image w) (sp (coreSet sp (k - b) (univ.image w)))
        (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))) ∧
      (sp (coreSet sp (k - b) (univ.image w))).card = k1 ∧
      (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card = k - f - k1
      then Φ w else 0) := ⟨_, fun w => rfl⟩
  have hinv1 : ∀ (σ : Equiv.Perm (Fin k)) (w : Fin k → ι), Φ1 (w ∘ σ) = Φ1 w := by
    intro σ w
    simp only [hΦ1, univ_image_perm, injective_comp_perm, hΦ]
  have hsel1 : ∀ w : Fin k → ι, Φ1 w ≠ 0 → Function.Injective w ∧
      coreSet sp (k - b) (univ.image w) ⊆ (univ : Finset (Fin k)).image w ∧
      (coreSet sp (k - b) (univ.image w)).card = (rowsGe k f).card := by
    intro w hw
    rw [hΦ1] at hw
    split_ifs at hw with hcond
    · obtain ⟨hi, hD, hc1, hc2⟩ := hcond
      unfold IsD2 at hD
      obtain ⟨-, -, -, h8B⟩ := hD
      have h1 : (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card ≤
          (coreSet sp (k - b) (univ.image w)).card := Finset.card_le_card Finset.sdiff_subset
      have hK : 2 ≤ (coreSet sp (k - b) (univ.image w)).card := by omega
      obtain ⟨-, hsum⟩ := core_split hsp hK
      refine ⟨hi, coreSet_subset sp hsp (k - b) _, ?_⟩
      rw [card_rowsGe k f (by omega)]
      omega
    · exact absurd rfl hw
  have key1 := count_place (k := k) univ (rowsGe k f) (Finset.subset_univ _) Φ1 (coreSet sp (k - b))
    (fun σ _ w => hinv1 σ w) hsel1
  -- second step: the big child of the case-2 datum on the rows `[f, f + k1)`
  obtain ⟨Φ2, hΦ2⟩ : ∃ Φ2 : (Fin k → ι) → ℝ, ∀ w, Φ2 w = (if (rowsGe k f).image w =
      coreSet sp (k - b) (univ.image w) then Φ1 w else 0) := ⟨_, fun w => rfl⟩
  have hinv2 : ∀ (σ : Equiv.Perm (Fin k)), (∀ r, r ∉ rowsGe k f → σ r = r) →
      ∀ w : Fin k → ι, Φ2 (w ∘ σ) = Φ2 w := by
    intro σ hσ w
    simp only [hΦ2, image_perm_fix σ hσ w, univ_image_perm, hinv1]
  have hsel2 : ∀ w : Fin k → ι, Φ2 w ≠ 0 → Function.Injective w ∧
      sp (coreSet sp (k - b) (univ.image w)) ⊆ (rowsGe k f).image w ∧
      (sp (coreSet sp (k - b) (univ.image w))).card = (rowsIco k f (f + k1)).card := by
    intro w hw
    rw [hΦ2] at hw
    split_ifs at hw with hG
    · rw [hΦ1] at hw
      split_ifs at hw with hcond
      · obtain ⟨hi, hD, hc1, hc2⟩ := hcond
        unfold IsD2 at hD
        obtain ⟨-, -, -, h8B⟩ := hD
        have h1 : (coreSet sp (k - b) (univ.image w) \ sp (coreSet sp (k - b) (univ.image w))).card ≤
            (coreSet sp (k - b) (univ.image w)).card := Finset.card_le_card Finset.sdiff_subset
        have hK : 2 ≤ (coreSet sp (k - b) (univ.image w)).card := by omega
        obtain ⟨hsub, -⟩ := core_split hsp hK
        refine ⟨hi, ?_, ?_⟩
        · rw [hG]
          exact hsub
        · rw [card_rowsIco k f (f + k1) (by omega) hf2]
          omega
      · exact absurd rfl hw
    · exact absurd rfl hw
  have hR : rowsIco k f (f + k1) ⊆ rowsGe k f := rowsIco_subset_rowsGe k f k1
  have key2 := count_place (k := k) (rowsGe k f) (rowsIco k f (f + k1)) hR Φ2
    (fun M => sp (coreSet sp (k - b) M)) (fun σ hσ w => hinv2 σ hσ w) hsel2
  have hw2 : (((univ : Finset (Fin k)).card.choose (rowsGe k f).card : ℕ) : ℝ) *
      ((((rowsGe k f).card).choose (rowsIco k f (f + k1)).card : ℕ) : ℝ) = (w2 k f k1 : ℝ) := by
    rw [← Nat.cast_mul, Finset.card_univ, Fintype.card_fin, card_rowsGe k f hfk,
      card_rowsIco k f (f + k1) (by omega) hf2, Nat.add_sub_cancel_left]
    unfold w2
    rw [Nat.choose_symm hfk]
  calc _ = ∑ w : Fin k → ι, Φ1 w := by simp only [hΦ1]
    _ = (((univ : Finset (Fin k)).card.choose (rowsGe k f).card : ℕ) : ℝ) * ∑ w : Fin k → ι, Φ2 w := by
        rw [key1]
        simp only [hΦ2]
    _ = (((univ : Finset (Fin k)).card.choose (rowsGe k f).card : ℕ) : ℝ) *
          ((((rowsGe k f).card).choose (rowsIco k f (f + k1)).card : ℕ) : ℝ) *
          ∑ w : Fin k → ι, (if (rowsIco k f (f + k1)).image w =
            sp (coreSet sp (k - b) (univ.image w)) then Φ2 w else 0) := by
        rw [key2]
        ring
    _ = (w2 k f k1 : ℝ) * ∑ w : Fin k → ι,
        (if Function.Injective w ∧ IsD2 sp (k - b) (univ.image w) ((rowsIco k f (f + k1)).image w)
            ((rowsGe k (f + k1)).image w) then Φ w else 0) := by
        rw [hw2]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hΦ2, hΦ1]
        exact class2_pt hsp hf (Φ w) w

end GwExponent.Algebra
