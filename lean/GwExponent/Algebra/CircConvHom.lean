-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircRows

/-!
# Row components are a homomorphic image of the squarefree coefficients (package `CircConvHom`)

hamilton Lemma 3.3, first paragraph: "At a product, sum over decompositions of `I` into two disjoint row sets.
Every discarded monomial has degree at least two in some row and cannot contribute to a later `1_I` component."
Here: `compMap χ` maps the subset convolution `sconv` to the row convolution `rconv`; hence the component
semantics `compI χ` computes `compMap χ` of the squarefree coefficients of every gate.

Proof plan.
1. `compMap_add`: unfold `compMap`; `split_ifs`; `ring`.
2. `compMap_sconv`. Case `SecOn χ I w`: the left side is `∑_{T ⊆ I.image w} F T * G (I.image w \ T)`.
   Every `I₁ ⊆ I` and `I \ I₁` satisfy `SecOn` (restriction), so the right side is
   `∑_{I₁ ⊆ I} F (I₁.image w) * G ((I \ I₁).image w)`. Reindex with `I₁ ↦ I₁.image w`
   (`Finset.sum_nbij'` with inverse `T ↦ I.filter (fun c => w c ∈ T)`, or `Finset.powerset_image` plus
   `Finset.sum_image` with injectivity from `secOn_injOn` / `Finset.image_injOn_powerset`-style argument), and
   `(I \ I₁).image w = I.image w \ I₁.image w` (`Finset.image_sdiff_of_injOn` or by `ext` with
   `secOn_injOn`). Case `¬ SecOn χ I w`: the left side is `0`; pick `c ∈ I` with `χ (w c) ≠ c`; in each summand
   `c ∈ I₁` or `c ∈ I \ I₁`, so one factor is `0` (`Finset.sum_eq_zero`).
3. `compI_val_eq`, `compI_run_eq`: `Interp.val_map` / `Interp.run_map` with `I = sqI`, `J = compI χ`,
   `φ = compMap χ`: `hadd` by step 1 (`funext`), `hmul` by step 2 (`funext`), `hvar`, `hconst` are `rfl`
   (definitions of `compI`), `hzero`: `compMap χ (fun _ => 0) = fun _ _ => 0` (`split_ifs`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Unfolding `compMap` on a section: the squarefree coefficient at the image of `w` on `I`. -/
private theorem compMap_of_secOn (χ : ι → Fin j) (F : Finset ι → ℝ) {I : Finset (Fin j)} {w : Fin j → ι}
    (h : SecOn χ I w) : compMap χ F I w = F (I.image w) := by
  unfold compMap
  rw [if_pos h]

/-- Unfolding `compMap` off a section: the component is zero. -/
private theorem compMap_of_not_secOn (χ : ι → Fin j) (F : Finset ι → ℝ) {I : Finset (Fin j)} {w : Fin j → ι}
    (h : ¬ SecOn χ I w) : compMap χ F I w = 0 := by
  unfold compMap
  rw [if_neg h]

/-- Restriction: a section on `I` is a section on every subset of `I`. -/
private theorem secOn_of_subset {χ : ι → Fin j} {I J : Finset (Fin j)} {w : Fin j → ι} (hJ : J ⊆ I)
    (h : SecOn χ I w) : SecOn χ J w := by
  intro c hc
  exact h c (hJ hc)

/-- `compMap` of the zero function is zero. -/
private theorem compMap_zero_fun (χ : ι → Fin j) (I : Finset (Fin j)) (w : Fin j → ι) :
    compMap χ (fun _ : Finset ι => (0 : ℝ)) I w = 0 := by
  unfold compMap
  split_ifs <;> rfl

theorem compMap_add (χ : ι → Fin j) (F G : Finset ι → ℝ) (I : Finset (Fin j)) (w : Fin j → ι) :
    compMap χ (fun S => F S + G S) I w = compMap χ F I w + compMap χ G I w := by
  unfold compMap
  split_ifs <;> simp

theorem compMap_sconv (χ : ι → Fin j) (F G : Finset ι → ℝ) (I : Finset (Fin j)) (w : Fin j → ι) :
    compMap χ (sconv F G) I w = rconv (compMap χ F) (compMap χ G) I w := by
  by_cases hs : SecOn χ I w
  · -- Section case: reindex the row subsets `I₁ ⊆ I` by their images `I₁.image w`.
    rw [compMap_of_secOn χ (sconv F G) hs]
    unfold sconv rconv
    symm
    refine Finset.sum_nbij' (fun I1 => I1.image w) (fun T => I.filter (fun c => w c ∈ T)) ?_ ?_ ?_ ?_ ?_
    · intro I1 hI1
      exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hI1))
    · intro T _
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro I1 hI1
      have ha' : I1 ⊆ I := Finset.mem_powerset.mp hI1
      ext c
      constructor
      · intro hc
        obtain ⟨hcI, hc'⟩ := Finset.mem_filter.mp hc
        obtain ⟨c', hc'', hw'⟩ := Finset.mem_image.mp hc'
        have hcc : c' = c := secOn_injOn hs (ha' hc'') hcI hw'
        rw [← hcc]
        exact hc''
      · intro hc
        exact Finset.mem_filter.mpr ⟨ha' hc, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
    · intro T hT0
      have hT : T ⊆ I.image w := Finset.mem_powerset.mp hT0
      ext t
      constructor
      · intro ht
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp hc).2
      · intro ht
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hT ht)
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ht⟩, rfl⟩
    · intro I1 hI1
      have ha' : I1 ⊆ I := Finset.mem_powerset.mp hI1
      rw [compMap_of_secOn χ F (secOn_of_subset ha' hs),
        compMap_of_secOn χ G (secOn_of_subset Finset.sdiff_subset hs),
        Finset.image_sdiff_of_injOn (secOn_injOn hs) ha']
  · -- Non-section case: some row `c ∈ I` carries a wrong colour, and every summand vanishes at `c`.
    rw [compMap_of_not_secOn χ (sconv F G) hs]
    unfold rconv
    symm
    obtain ⟨c, hcI, hc⟩ : ∃ c ∈ I, χ (w c) ≠ c := by
      unfold SecOn at hs
      push_neg at hs
      exact hs
    apply Finset.sum_eq_zero
    intro I1 _
    by_cases h1 : c ∈ I1
    · rw [compMap_of_not_secOn χ F (fun h => hc (h c h1)), zero_mul]
    · rw [compMap_of_not_secOn χ G (fun h => hc (h c (Finset.mem_sdiff.mpr ⟨hcI, h1⟩))), mul_zero]

/-- The squarefree semantics maps homomorphically onto the component semantics under `compMap χ`. -/
private theorem compMap_hom (χ : ι → Fin j) :
    (∀ a b, compMap χ (sqI.add a b) = (compI χ).add (compMap χ a) (compMap χ b)) ∧
    (∀ a b, compMap χ (sqI.mul a b) = (compI χ).mul (compMap χ a) (compMap χ b)) ∧
    (∀ i, compMap χ (sqI.var i) = (compI χ).var i) ∧
    (∀ c, compMap χ (sqI.const c) = (compI χ).const c) ∧
    compMap χ sqI.zero = (compI χ).zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    funext I w
    exact compMap_add χ a b I w
  · intro a b
    funext I w
    exact compMap_sconv χ a b I w
  · intro i
    rfl
  · intro c
    rfl
  · funext I w
    exact compMap_zero_fun χ I w

theorem compI_val_eq (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) :
    (compI χ).val gs k = compMap χ (sqI.val gs k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := compMap_hom χ
  exact Interp.val_map sqI (compI χ) (compMap χ) h1 h2 h3 h4 h5 gs k

theorem compI_run_eq (χ : ι → Fin j) (C : Circuit ι) :
    (compI χ).run C = compMap χ (sqCoef C) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := compMap_hom χ
  exact Interp.run_map sqI (compI χ) (compMap χ) h1 h2 h3 h4 h5 C

end GwExponent.Algebra
