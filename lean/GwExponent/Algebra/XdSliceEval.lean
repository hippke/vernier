-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs
import GwExponent.Algebra.SrCat

/-!
# Xd: explicit values of the child slices of a set-form tensor (package `XdSliceEval`)

Source: MSR.md sect. 3, Lemma 3.1 (b) ("contract `D_π g` over the rows of `F'` and of the other child");
in Sr's size form the slices of `SrClosed`. For `SetForm x G` (`x w = G(img w)` on injective words, `0` elsewhere):

* `xd_mask_cat1_eval` (`h : f + k1 = k`): `srMask δ k f k1 x (catW h u v) = [u, v injective, img u ⊥ img v,
  δ(img u ∪ img v) = ⟨img u, img v, ∅⟩] · G(img u ∪ img v)`.
* `xd_mask_cat2_eval` (`h : f + (k1 + k2) = k`): `srMask δ k f k1 x (catW h u (Fin.append v1 v2)) =
  [u, v1, v2 injective, img u ⊥ img v1 ∪ img v2, img v1 ⊥ img v2,
   δ(img u ∪ (img v1 ∪ img v2)) = ⟨img u, img v1, img v2⟩] · G(img u ∪ (img v1 ∪ img v2))`.
* `xd_enum S hS`: every finite letter set `S` with `|S| = n` is the image of an injective word of length `n`
  (stated with `n` and `hS : |S| = n` so that it can be used at lengths like `k - f - k1` without casts).

Proof plan (about 60 lines).
* `xd_mask_cat1_eval`: `rw [srMask_apply]`; `by_cases hm : srMaskP δ k f k1 (catW h u v)`.
  - mask holds: `rw [if_pos hm]`; `(srMaskP_cat1 δ h u v).1 hm` gives the four conjuncts, so the right `if` is
    `if_pos`; the word `catW h u v` is injective (`(srCat_inj h u v).2 ⟨hu, hv, hd⟩`), so `hx (catW h u v)` gives
    `G (univ.image (catW h u v))`, and `srCat_image h u v` rewrites the image.
  - mask fails: `rw [if_neg hm]`, and the right `if` is `if_neg` (`fun hc => hm ((srMaskP_cat1 δ h u v).2 hc)`).
* `xd_mask_cat2_eval`: identical with `srMaskP_cat2`; injectivity of the whole word: `srCat_inj h` for the outer
  `catW`, and for `Fin.append v1 v2 = catW rfl v1 v2` (`catW_rfl`, TreeCat) `srCat_inj rfl`; image: `srCat_image h`,
  then `← catW_rfl` and `srCat_image rfl`.
* `xd_enum`: `subst hS`; `refine ⟨fun i => (S.equivFin.symm i).1, ?_, ?_⟩`; injective: `Subtype.ext` after
  `Equiv.injective`; image: `ext a`, `simp`, for `a ∈ S` use `i = S.equivFin ⟨a, ha⟩`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
theorem xd_mask_cat1_eval (δ : Finset ι → SrDatum ι) {f k1 k : ℕ} (h : f + k1 = k)
    {x : (Fin k → ι) → ℝ} {G : Finset ι → ℝ} (hx : SetForm x G) (u : Fin f → ι) (v : Fin k1 → ι) :
    srMask δ k f k1 x (catW h u v) =
      if Function.Injective u ∧ Function.Injective v ∧ Disjoint (univ.image u) (univ.image v) ∧
          δ (univ.image u ∪ univ.image v) = ⟨univ.image u, univ.image v, ∅⟩
        then G (univ.image u ∪ univ.image v) else 0 := by
  rw [srMask_apply]
  by_cases hm : srMaskP δ k f k1 (catW h u v)
  · have hP := (srMaskP_cat1 δ h u v).1 hm
    have hw : Function.Injective (catW h u v) := (srCat_inj h u v).2 ⟨hP.1, hP.2.1, hP.2.2.1⟩
    rw [if_pos hm, if_pos hP, hx (catW h u v), if_pos hw, srCat_image h]
  · rw [if_neg hm, if_neg (fun hc => hm ((srMaskP_cat1 δ h u v).2 hc))]

open Classical in
theorem xd_mask_cat2_eval (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    {x : (Fin k → ι) → ℝ} {G : Finset ι → ℝ} (hx : SetForm x G) (u : Fin f → ι)
    (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    srMask δ k f k1 x (catW h u (Fin.append v1 v2)) =
      if Function.Injective u ∧ Function.Injective v1 ∧ Function.Injective v2 ∧
          Disjoint (univ.image u) (univ.image v1 ∪ univ.image v2) ∧
          Disjoint (univ.image v1) (univ.image v2) ∧
          δ (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) =
            ⟨univ.image u, univ.image v1, univ.image v2⟩
        then G (univ.image u ∪ (univ.image v1 ∪ univ.image v2)) else 0 := by
  -- the inner word `Fin.append v1 v2` is `catW rfl v1 v2` (`catW_rfl`)
  have hI : univ.image (Fin.append v1 v2) = univ.image v1 ∪ univ.image v2 := by
    have h0 := srCat_image (rfl : k1 + k2 = k1 + k2) v1 v2
    rwa [catW_rfl] at h0
  rw [srMask_apply]
  by_cases hm : srMaskP δ k f k1 (catW h u (Fin.append v1 v2))
  · have hP := (srMaskP_cat2 δ h u v1 v2).1 hm
    have hA : Function.Injective (Fin.append v1 v2) := by
      have h0 := (srCat_inj (rfl : k1 + k2 = k1 + k2) v1 v2).2 ⟨hP.2.1, hP.2.2.1, hP.2.2.2.2.1⟩
      rwa [catW_rfl] at h0
    have hw : Function.Injective (catW h u (Fin.append v1 v2)) :=
      (srCat_inj h u (Fin.append v1 v2)).2 ⟨hP.1, hA, by rw [hI]; exact hP.2.2.2.1⟩
    rw [if_pos hm, if_pos hP, hx (catW h u (Fin.append v1 v2)), if_pos hw, srCat_image h, hI]
  · rw [if_neg hm, if_neg (fun hc => hm ((srMaskP_cat2 δ h u v1 v2).2 hc))]

theorem xd_enum (S : Finset ι) {n : ℕ} (hS : S.card = n) :
    ∃ u : Fin n → ι, Function.Injective u ∧ univ.image u = S := by
  subst hS
  refine ⟨fun i => (S.equivFin.symm i).1, ?_, ?_⟩
  · intro i j hij
    exact S.equivFin.symm.injective (Subtype.ext hij)
  · ext a
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
    · intro ha
      exact ⟨S.equivFin ⟨a, ha⟩, by simp⟩

end GwExponent.Algebra
