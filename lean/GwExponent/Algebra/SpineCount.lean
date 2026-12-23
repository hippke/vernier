-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Injective words and sets (package `SpineCount`)

Every `j`-subset `S ⊆ ι` is the image of exactly `j!` injective words `w : Fin j → ι`, hence
`∑_{w injective} F(image w) · g(w) = j! ∑_{|S| = j} F(S) g'(S)` when `g(w)` depends only on `image w`
(used for `⟨P_j, y^{⊗j}⟩ = j! f_j(y)` and `‖P_j‖² = j! ‖f_j‖²`, MLS Lemma 2.1 (b)).

Proof plan. `Finset.sum_fiberwise_of_maps_to` with the map `w ↦ univ.image w` into `powersetCard j univ`
(`Finset.card_image_of_injective`, `Finset.card_fin`); the fibre over `S` is in bijection with `Fin j ≃ S`
(`Fintype.card_equiv`/`Fintype.card_perm` after fixing one bijection, or `Finset.card_univ` of embeddings
`Fintype.card_embedding_eq` with `Nat.descFactorial_self`). For injective `w`, `∏_k y (w k) = ∏_{i ∈ image w} y i`
(`Finset.prod_image`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reindexing of a fixed bijection `e : Fin j ≃ S` by a permutation `σ`: `k ↦ e (σ k)`. -/
private def reindexWord {j : ℕ} {S : Finset ι} (e : Fin j ≃ S) (σ : Equiv.Perm (Fin j)) : Fin j → ι :=
  fun k => (e (σ k) : ι)

/-- The injective words with image `S` (`|S| = j`) are exactly the reindexings of a fixed bijection
`Fin j ≃ S` by permutations of `Fin j`; the reindexing is injective, so the fibre has `j!` elements. -/
theorem card_inj_fiber (j : ℕ) (S : Finset ι) (hS : S.card = j) :
    (univ.filter (fun w : Fin j → ι => Function.Injective w ∧ univ.image w = S)).card = j.factorial := by
  let e : Fin j ≃ S := (finCongr hS.symm).trans S.equivFin.symm
  have hfib : univ.filter (fun w : Fin j → ι => Function.Injective w ∧ univ.image w = S)
      = univ.image (reindexWord e) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hw, himg⟩
      have hmem : ∀ k, w k ∈ S := fun k => by
        rw [← himg]; exact mem_image_of_mem w (mem_univ k)
      let p : Fin j → Fin j := fun k => e.symm ⟨w k, hmem k⟩
      have hp : Function.Injective p := by
        intro a b hab
        apply hw
        simpa [p] using congrArg e hab
      refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp), ?_⟩
      funext k
      simp [p, reindexWord]
    · rintro ⟨σ, rfl⟩
      refine ⟨?_, ?_⟩
      · intro a b hab
        exact σ.injective (e.injective (Subtype.ext hab))
      · ext x
        simp only [mem_image, mem_univ, true_and, reindexWord]
        constructor
        · rintro ⟨k, rfl⟩
          exact (e (σ k)).2
        · intro hx
          refine ⟨σ.symm (e.symm ⟨x, hx⟩), ?_⟩
          simp
  have hinj : Function.Injective (reindexWord e) := by
    intro σ τ h
    apply Equiv.ext
    intro k
    exact e.injective (Subtype.ext (congrFun h k))
  rw [hfib, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem sum_inj_words (j : ℕ) (F : Finset ι → ℝ) :
    ∑ w : Fin j → ι, (if Function.Injective w then F (univ.image w) else 0) =
      (j.factorial : ℝ) * ∑ S ∈ (univ : Finset ι).powersetCard j, F S := by
  have hmaps : ∀ w ∈ univ.filter (fun w : Fin j → ι => Function.Injective w),
      univ.image w ∈ (univ : Finset ι).powersetCard j := by
    intro w hw
    have hinj : Function.Injective w := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
  rw [← Finset.sum_filter]
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to hmaps (fun w => F (univ.image w))).symm ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hS' : S.card = j := (Finset.mem_powersetCard.mp hS).2
  have hsum : ∑ x ∈ (univ.filter (fun w : Fin j → ι => Function.Injective w)).filter
      (fun x => univ.image x = S), F (univ.image x)
      = ∑ x ∈ (univ.filter (fun w : Fin j → ι => Function.Injective w)).filter
      (fun x => univ.image x = S), F S :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, card_inj_fiber j S hS']

theorem prod_inj_word {j : ℕ} (y : ι → ℝ) {w : Fin j → ι} (hw : Function.Injective w) :
    ∏ k, y (w k) = ∏ i ∈ univ.image w, y i := by
  exact (Finset.prod_image hw.injOn).symm

end GwExponent.Algebra
