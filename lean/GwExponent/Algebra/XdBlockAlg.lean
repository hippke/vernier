-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs
import GwExponent.Algebra.DbarGraph

/-!
# Xd: set algebra of partial matchings and weights (package `XdBlockAlg`)

Source: MSR.md sect. 3, proof of Theorem D ("reached monomials are partial matchings, and a weight is a block
(R, S)"); the weight `w(a, c) = (e_a, e'_c)` is additive on partial matchings, so a weight determines the weight
of the complement of a common part.

Statements.
* `xd_pm_sub`: a subset of a partial matching is a partial matching.
* `xd_block_cancel`: if `X ∪ S` and `X ∪ A` are partial matchings, `X` is disjoint from `S` and from `A`, and
  `dbarBlock (X ∪ S) = dbarBlock (X ∪ A)`, then `dbarBlock S = dbarBlock A`.
* `xd_graph_pm`: a permutation graph is a partial matching of weight `(univ, univ)`.

Proof plan (about 80 lines).
* `xd_pm_sub`: `Set.InjOn.mono` (coercion `Finset.coe_subset`) for both components.
* `xd_block_cancel`: `dbarBlock` is `(image fst, image snd)`; `Prod.ext`, then for the row part show
  `S.image fst = (X ∪ S).image fst \ X.image fst` (and the same for `A`): `Finset.image_union`; the row sets of `X` and
  `S` are disjoint because `X ∪ S` is injective on rows and `X ∩ S = ∅` (if `l ∈ X`, `l' ∈ S`, `l.1 = l'.1`, then
  `l = l'` by `InjOn`, contradicting disjointness). So `image fst (X ∪ S) = image fst X ⊔ image fst S` disjointly,
  `Finset.union_sdiff_cancel_left`. The column part is identical with `Prod.snd`.
* `xd_graph_pm`: `mem_dbarGraph` (`l ∈ graph σ ↔ l.1 = σ l.2`). Columns: `l.2 = l'.2` gives `l.1 = σ l.2 = l'.1`.
  Rows: `σ l.2 = σ l'.2` gives `l.2 = l'.2` by `σ.injective`. Weight: every column `i` occurs (`(σ i, i)`) and every
  row `a` occurs (`(a, σ⁻¹ a)`, `Equiv.apply_symm_apply`); `Finset.eq_univ_iff_forall`.
-/

open Finset

namespace GwExponent.Algebra

variable {J : ℕ}

theorem xd_pm_sub {τ τ' : Finset (DLet J)} (hτ : XdPM τ) (h : τ' ⊆ τ) : XdPM τ' := by
  exact ⟨hτ.1.mono (Finset.coe_subset.2 h), hτ.2.mono (Finset.coe_subset.2 h)⟩

/-- Cancelling a common part `X`: if `g` is injective on `X ∪ S` and `X`, `S` are disjoint, then the image
of `S` is the image of `X ∪ S` with the image of `X` removed. -/
private lemma xd_image_cancel {α : Type*} [DecidableEq α] (g : DLet J → α) {X S : Finset (DLet J)}
    (hinj : Set.InjOn g (X ∪ S : Finset (DLet J))) (hXS : Disjoint X S) :
    S.image g = (X ∪ S).image g \ X.image g := by
  have hdisj : Disjoint (X.image g) (S.image g) := by
    refine Finset.disjoint_left.2 fun r hrX hrS => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hrX
    obtain ⟨s, hs, hsx⟩ := Finset.mem_image.1 hrS
    have hxs : x = s := hinj (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
      (Finset.mem_coe.2 (Finset.mem_union_right _ hs)) hsx.symm
    exact Finset.disjoint_left.1 hXS hx (by rw [hxs]; exact hs)
  rw [Finset.image_union, Finset.union_sdiff_cancel_left hdisj]

theorem xd_block_cancel {X S A : Finset (DLet J)} (hS : XdPM (X ∪ S)) (hA : XdPM (X ∪ A))
    (hXS : Disjoint X S) (hXA : Disjoint X A) (hβ : dbarBlock (X ∪ S) = dbarBlock (X ∪ A)) :
    dbarBlock S = dbarBlock A := by
  unfold dbarBlock at hβ ⊢
  rw [Prod.mk.injEq] at hβ ⊢
  obtain ⟨h1, h2⟩ := hβ
  refine ⟨?_, ?_⟩
  · rw [xd_image_cancel Prod.fst hS.1 hXS, xd_image_cancel Prod.fst hA.1 hXA, h1]
  · rw [xd_image_cancel Prod.snd hS.2 hXS, xd_image_cancel Prod.snd hA.2 hXA, h2]

theorem xd_graph_pm (σ : Equiv.Perm (Fin J)) :
    XdPM (dbarGraph σ) ∧ dbarBlock (dbarGraph σ) = (univ, univ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- rows: `l.1 = l'.1` gives `σ l.2 = σ l'.2`, so `l.2 = l'.2`
    intro l hl l' hl' h
    rw [Finset.mem_coe, mem_dbarGraph] at hl hl'
    have h2 : l.2 = l'.2 := σ.injective (by rw [← hl, ← hl']; exact h)
    exact Prod.ext h h2
  · -- columns: `l.2 = l'.2` gives `l.1 = σ l.2 = l'.1`
    intro l hl l' hl' h
    rw [Finset.mem_coe, mem_dbarGraph] at hl hl'
    have h1 : l.1 = l'.1 := by rw [hl, hl', h]
    exact Prod.ext h1 h
  · unfold dbarBlock
    rw [Prod.mk.injEq]
    refine ⟨Finset.eq_univ_iff_forall.2 fun a => ?_, Finset.eq_univ_iff_forall.2 fun a => ?_⟩
    · exact Finset.mem_image.2 ⟨(a, σ.symm a), (mem_dbarGraph σ _).2 (Equiv.apply_symm_apply σ a).symm, rfl⟩
    · exact Finset.mem_image.2 ⟨(σ a, a), (mem_dbarGraph σ _).2 rfl, rfl⟩

end GwExponent.Algebra
