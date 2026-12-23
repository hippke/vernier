-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs
import GwExponent.Algebra.Walsh

/-!
# The colourful part as a set-multilinear tensor (package `CutColTensor`)

For `χ : ι → Fin j`, `colTensor f χ` is set-multilinear, represents the colourful part
(`tEval (colTensor f χ) = colPart f χ`), and `‖colTensor f χ‖² = ∑_{colourful S} f̂(S)² ≤ ‖f_j‖² ≤ σ²`.
Source: LOWER.md sect. 3.2 ("f_j^χ is the rows = colours output"); CANCEL.md sect. 1 (`H = ⊗_c ℝ^{q_c}`).

Proof plan.
1. `setML_colTensor`: unfold, `if_neg`.
2. Bijection (`Finset.sum_nbij'` or `Finset.sum_bij`) between sections `w : Fin j → ι` and colourful
   `S ∈ powersetCard j univ` with `Set.InjOn χ S`: `w ↦ univ.image w`. A section is injective
   (`χ ∘ w = id`), so the image has card `j` (`Finset.card_image_of_injective`) and `χ` is injective on it.
   Inverse `S ↦ (c ↦ the unique i ∈ S with χ i = c)`: `χ` restricted to `S` is injective between sets of
   size `j`, hence onto `Fin j` (`Finset.surj_on_of_inj_on_of_card_le` or `Finset.image` card argument;
   choose with `Classical.choose`). Non-sections contribute `0` (`Finset.sum_filter`).
3. `tEval_colTensor`: on a section, `∏ c, y (w c) = ∏ i ∈ univ.image w, y i` (`Finset.prod_image`).
4. `tNormSq_colTensor`: same bijection with squares. `tNormSq_colTensor_le`: the filtered sum is at most the
   full sum over `powersetCard j` (`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.filter_subset`).
5. `tNorm_colTensor_le`: `Real.sqrt_le_sqrt`, `degNormSq_le_nullVar` (needs `1 ≤ j`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A section `w` (with `χ ∘ w = id`) is injective. -/
private lemma isSection_injective {j : ℕ} {χ : ι → Fin j} {w : Fin j → ι} (hw : IsSection χ w) :
    Function.Injective w := by
  intro a b h
  calc a = χ (w a) := (hw a).symm
    _ = χ (w b) := by rw [h]
    _ = b := hw b

/-- The image of a section is a colourful set of size `j`. -/
private lemma section_image_mem {j : ℕ} {χ : ι → Fin j} {w : Fin j → ι} (hw : IsSection χ w) :
    univ.image w ∈ (univ.powersetCard j).filter (fun S : Finset ι => Set.InjOn χ (↑S : Set ι)) := by
  have hinj := isSection_injective hw
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact congrArg w (hw a |>.symm.trans (hxy.trans (hw b)))

/-- On a section, the tensor is the Walsh coefficient of the image. -/
private lemma colTensor_of_section {j : ℕ} (f : (ι → Bool) → ℝ) {χ : ι → Fin j} {w : Fin j → ι}
    (hw : IsSection χ w) : colTensor f χ w = walsh f (univ.image w) := by
  simp [colTensor, hw]

/-- Off sections the tensor vanishes. -/
private lemma colTensor_of_not_section {j : ℕ} (f : (ι → Bool) → ℝ) {χ : ι → Fin j} {w : Fin j → ι}
    (hw : ¬ IsSection χ w) : colTensor f χ w = 0 := by
  simp [colTensor, hw]

/-- Reindexing a sum over row words by their sections: the sum over all `w` of `G w`, where `G`
equals `F (image w)` on sections and `0` off sections, is the sum of `F` over the colourful sets. -/
private lemma sum_sections {j : ℕ} (χ : ι → Fin j) (G : (Fin j → ι) → ℝ) (F : Finset ι → ℝ)
    (hG : ∀ w, IsSection χ w → G w = F (univ.image w)) (hG0 : ∀ w, ¬ IsSection χ w → G w = 0) :
    ∑ w, G w = ∑ S ∈ (univ.powersetCard j).filter (fun S : Finset ι => Set.InjOn χ (↑S : Set ι)), F S := by
  classical
  have h1 : ∑ w, G w = ∑ w ∈ (univ : Finset (Fin j → ι)).filter (IsSection χ), G w :=
    (Finset.sum_filter_of_ne (fun w _ hw => by_contra fun h => hw (hG0 w h))).symm
  rw [h1]
  refine Finset.sum_bij (fun w _ => univ.image w) ?_ ?_ ?_ ?_
  · intro w hw
    exact section_image_mem (Finset.mem_filter.1 hw).2
  · intro w1 h1 w2 h2 heq
    have hw1 := (Finset.mem_filter.1 h1).2
    have hw2 := (Finset.mem_filter.1 h2).2
    funext c
    have hc : w1 c ∈ univ.image w2 := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.1 hc
    have hcc : c' = c := by
      calc c' = χ (w2 c') := (hw2 c').symm
        _ = χ (w1 c) := by rw [hc']
        _ = c := hw1 c
    rw [← hc', hcc]
  · intro S hS
    obtain ⟨hpow, hinj⟩ := Finset.mem_filter.1 hS
    have hcard : S.card = j := by simpa using (Finset.mem_powersetCard.1 hpow).2
    have himg : S.image χ = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have hsurj : ∀ c : Fin j, ∃ i, i ∈ S ∧ χ i = c := by
      intro c
      have hc : c ∈ S.image χ := by rw [himg]; exact Finset.mem_univ c
      obtain ⟨i, hi, hic⟩ := Finset.mem_image.1 hc
      exact ⟨i, hi, hic⟩
    choose w hwS hwχ using hsurj
    have hw : IsSection χ w := hwχ
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx
      exact hwS c
    · rw [Finset.card_image_of_injective _ (isSection_injective hw), Finset.card_univ,
        Fintype.card_fin, hcard]
  · intro w hw
    exact hG w (Finset.mem_filter.1 hw).2

theorem setML_colTensor {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) : SetML χ (colTensor f χ) := by
  intro w hw
  exact colTensor_of_not_section f hw

theorem tEval_colTensor {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) (y : ι → ℝ) :
    tEval (colTensor f χ) y = colPart f χ y := by
  unfold tEval colPart
  refine sum_sections χ (fun w => colTensor f χ w * ∏ a, y (w a))
    (fun S => walsh f S * ∏ i ∈ S, y i) ?_ ?_
  · intro w hw
    rw [colTensor_of_section f hw, Finset.prod_image (isSection_injective hw).injOn]
  · intro w hw
    simp [colTensor_of_not_section f hw]

theorem tNormSq_colTensor {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) :
    tNormSq (colTensor f χ) =
      ∑ S ∈ ((univ : Finset ι).powersetCard j).filter (fun S : Finset ι => Set.InjOn χ (↑S : Set ι)),
        walsh f S ^ 2 := by
  unfold tNormSq
  refine sum_sections χ (fun w => colTensor f χ w ^ 2) (fun S => walsh f S ^ 2) ?_ ?_
  · intro w hw
    simp [colTensor_of_section f hw]
  · intro w hw
    simp [colTensor_of_not_section f hw]

theorem tNormSq_colTensor_le {j : ℕ} (f : (ι → Bool) → ℝ) (χ : ι → Fin j) :
    tNormSq (colTensor f χ) ≤ degNormSq f j := by
  rw [tNormSq_colTensor]
  unfold degNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ => sq_nonneg _

theorem tNorm_colTensor_le {j : ℕ} (hj : 1 ≤ j) (f : (ι → Bool) → ℝ) (χ : ι → Fin j) :
    tNorm (colTensor f χ) ≤ Real.sqrt (nullVar f) := by
  unfold tNorm
  exact Real.sqrt_le_sqrt ((tNormSq_colTensor_le f χ).trans (degNormSq_le_nullVar f hj))

end GwExponent.Algebra
