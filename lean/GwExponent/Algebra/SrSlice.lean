-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrCat

/-!
# Child slices of Schur restrictions stay symmetric with distinct letters (package `SrSlice`)

Source: BLOCKSYS.md sect. 2, Thm 2 proof, first bullet ("every element of U(R) is S_R-symmetric and supported on
distinct-letter tuples, by induction ... the K-marginals are S_K-symmetric; coordinate restriction and contraction
preserve distinct letters"). In the set form (`SetForm x g`: `x w = g(img w)` on injective words, `0` elsewhere)
symmetry needs no permutations: a slice of `srMask x` is again of set form, with an explicit set function.

Statements (`x ∈ setSub k`, i.e. `SetForm x g` for some `g`).
* `srSlice1_set` (`h : f + k1 = k`, fixed free word `u`): `v ↦ srMask δ k f k1 x (catW h u v)` is in `setSub k1`.
* `srSliceA_set` (`h : f + (k1 + k2) = k`, fixed `u`, `v2`): `v1 ↦ srMask δ k f k1 x (catW h u (Fin.append v1 v2))`
  is in `setSub k1`.
* `srSliceB_set` (fixed `u`, `v1`): the slice in `v2` is in `setSub k2`.

Proof plan. `obtain ⟨g, hg⟩ := hx`. For `srSlice1_set` take
`g' S := if Function.Injective u ∧ Disjoint (img u) S ∧ δ (img u ∪ S) = ⟨img u, S, ∅⟩ then g (img u ∪ S) else 0`
(`open Classical` / `classical` for the `if`). For each `v`: `srMask_apply`, `srMaskP_cat1`, `hg`, `srCat_inj`,
`srCat_image`; then `by_cases` on `Function.Injective v` and on the remaining conjuncts; `simp` closes each case
(when the mask holds, `catW h u v` is injective, so `hg` gives `g (img u ∪ img v)`).
`srSliceA_set`: `g' S := if inj u ∧ inj v2 ∧ Disjoint (img u) (S ∪ img v2) ∧ Disjoint S (img v2) ∧
δ (img u ∪ (S ∪ img v2)) = ⟨img u, S, img v2⟩ then g (img u ∪ (S ∪ img v2)) else 0`, with `srMaskP_cat2`, and for
injectivity of the whole word `srCat_inj` twice (outer `catW`, inner `Fin.append` = `catW rfl` by `catW_rfl`) and
`srCat_image` twice. `srSliceB_set`: symmetric (`S` in the second-child slot).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The image of `Fin.append v1 v2` is the union of the two images (`srCat_image` at `rfl`). -/
private lemma img_append {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    univ.image (Fin.append v1 v2) = univ.image v1 ∪ univ.image v2 := by
  have h := srCat_image (f := k1) (k1 := k2) (k := k1 + k2) rfl v1 v2
  rwa [catW_rfl] at h

/-- Injectivity of `Fin.append v1 v2` (`srCat_inj` at `rfl`). -/
private lemma inj_append {k1 k2 : ℕ} (v1 : Fin k1 → ι) (v2 : Fin k2 → ι) :
    Function.Injective (Fin.append v1 v2) ↔
      Function.Injective v1 ∧ Function.Injective v2 ∧ Disjoint (univ.image v1) (univ.image v2) := by
  have h := srCat_inj (f := k1) (k1 := k2) (k := k1 + k2) rfl v1 v2
  rwa [catW_rfl] at h

theorem srSlice1_set (δ : Finset ι → SrDatum ι) {f k1 k : ℕ} (h : f + k1 = k) {x : (Fin k → ι) → ℝ}
    (hx : x ∈ setSub k) (u : Fin f → ι) :
    (fun v : Fin k1 → ι => srMask δ k f k1 x (catW h u v)) ∈ setSub k1 := by
  classical
  obtain ⟨g, hg⟩ := hx
  have hg' : ∀ w, x w = if Function.Injective w then g (univ.image w) else 0 := hg
  show ∃ g' : Finset ι → ℝ, SetForm (fun v : Fin k1 → ι => srMask δ k f k1 x (catW h u v)) g'
  refine ⟨fun S => if Function.Injective u ∧ Disjoint (univ.image u) S ∧
      δ (univ.image u ∪ S) = ⟨univ.image u, S, ∅⟩ then g (univ.image u ∪ S) else 0, fun v => ?_⟩
  simp only [srMask_apply, hg', srMaskP_cat1, srCat_inj, srCat_image]
  by_cases hu : Function.Injective u <;> by_cases hv : Function.Injective v <;>
    by_cases hd : Disjoint (univ.image u) (univ.image v) <;>
    by_cases hδ : δ (univ.image u ∪ univ.image v) = ⟨univ.image u, univ.image v, ∅⟩ <;>
    simp [hu, hv, hd, hδ]

theorem srSliceA_set (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    {x : (Fin k → ι) → ℝ} (hx : x ∈ setSub k) (u : Fin f → ι) (v2 : Fin k2 → ι) :
    (fun v1 : Fin k1 → ι => srMask δ k f k1 x (catW h u (Fin.append v1 v2))) ∈ setSub k1 := by
  classical
  obtain ⟨g, hg⟩ := hx
  have hg' : ∀ w, x w = if Function.Injective w then g (univ.image w) else 0 := hg
  show ∃ g' : Finset ι → ℝ,
    SetForm (fun v1 : Fin k1 → ι => srMask δ k f k1 x (catW h u (Fin.append v1 v2))) g'
  refine ⟨fun S => if Function.Injective u ∧ Function.Injective v2 ∧
      Disjoint (univ.image u) (S ∪ univ.image v2) ∧ Disjoint S (univ.image v2) ∧
      δ (univ.image u ∪ (S ∪ univ.image v2)) = ⟨univ.image u, S, univ.image v2⟩
    then g (univ.image u ∪ (S ∪ univ.image v2)) else 0, fun v1 => ?_⟩
  simp only [srMask_apply, hg', srMaskP_cat2, srCat_inj, srCat_image, inj_append, img_append]
  split_ifs <;> simp_all

theorem srSliceB_set (δ : Finset ι → SrDatum ι) {f k1 k2 k : ℕ} (h : f + (k1 + k2) = k)
    {x : (Fin k → ι) → ℝ} (hx : x ∈ setSub k) (u : Fin f → ι) (v1 : Fin k1 → ι) :
    (fun v2 : Fin k2 → ι => srMask δ k f k1 x (catW h u (Fin.append v1 v2))) ∈ setSub k2 := by
  classical
  obtain ⟨g, hg⟩ := hx
  have hg' : ∀ w, x w = if Function.Injective w then g (univ.image w) else 0 := hg
  show ∃ g' : Finset ι → ℝ,
    SetForm (fun v2 : Fin k2 → ι => srMask δ k f k1 x (catW h u (Fin.append v1 v2))) g'
  refine ⟨fun S => if Function.Injective u ∧ Function.Injective v1 ∧
      Disjoint (univ.image u) (univ.image v1 ∪ S) ∧ Disjoint (univ.image v1) S ∧
      δ (univ.image u ∪ (univ.image v1 ∪ S)) = ⟨univ.image u, univ.image v1, S⟩
    then g (univ.image u ∪ (univ.image v1 ∪ S)) else 0, fun v2 => ?_⟩
  simp only [srMask_apply, hg', srMaskP_cat2, srCat_inj, srCat_image, inj_append, img_append]
  split_ifs <;> simp_all

end GwExponent.Algebra
