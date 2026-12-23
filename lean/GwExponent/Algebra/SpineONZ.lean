-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineWords
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal-or-zero bases of a span (package `SpineONZ`)

For a family `G : Fin s → (Fin n → ι) → ℝ` there is an orthonormal-or-zero family `ψ : Fin s → …` with the same
span: every `G g` is a combination of the `ψ k` and every `ψ k` a combination of the `G g`.
This is MLS Lemma 4.1's "fix orthonormal bases `psi^(t)` of `W_t`", padded with zeros to `s` vectors
(`r_t = dim W_t ≤ s`).

Proof plan (either route).
(a) Mathlib Gram-Schmidt. Transport to `E := EuclideanSpace ℝ (Fin n → ι)` (`WithLp.equiv`, `PiLp.inner_apply`,
    `inner = wInner`); `ψ k := gramSchmidtNormed ℝ (G') k` (`G' g` = `G g` in `E`, index type `Fin s` is a
    well order). Orthogonality: `gramSchmidtNormed_orthogonal`/`gramSchmidt_orthogonal`; norms: `gramSchmidtNormed`
    is `normalize`, so its norm is `1` if `gramSchmidt … k ≠ 0` (`gramSchmidtNormed_unit_length'`) and the vector is
    `0` otherwise (`gramSchmidt … k = 0` gives `normalize 0 = 0`). Spans: `span_gramSchmidtNormed_range`,
    `span_gramSchmidt`; `Submodule.mem_span_range_iff_exists_fun` gives the coefficients `A`, `B`.
(b) Self-contained induction on `s` (Gram-Schmidt by hand): orthogonalise `G (Fin.last s)` against the ONZ family of
    the first `s` vectors (`r := G last - ∑ k ⟨ψ k, G last⟩ ψ k`), normalise if `r ≠ 0`, else use `0`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean copy of a function on words: the same coordinates, with the `ℓ²` inner product. -/
private abbrev toE {n : ℕ} (F : (Fin n → ι) → ℝ) : EuclideanSpace ℝ (Fin n → ι) :=
  WithLp.toLp 2 F

/-- The word inner product `wInner` is the Euclidean inner product of the coordinate copies. -/
private lemma wInner_eq_inner {n : ℕ} (F G : (Fin n → ι) → ℝ) :
    wInner F G = inner ℝ (toE F) (toE G) := by
  simp [wInner, toE, PiLp.inner_apply, mul_comm]

/-- Same as `wInner_eq_inner`, stated for the coordinate functions of two Euclidean vectors. -/
private lemma wInner_ofLp {n : ℕ} (x y : EuclideanSpace ℝ (Fin n → ι)) :
    wInner (WithLp.ofLp x) (WithLp.ofLp y) = inner ℝ x y := by
  rw [wInner_eq_inner]

/-- Evaluation at a word of a linear combination of Euclidean vectors. -/
private lemma ofLp_sum_apply {n s : ℕ} (c : Fin s → ℝ) (v : Fin s → EuclideanSpace ℝ (Fin n → ι))
    (u : Fin n → ι) :
    (∑ k, c k • v k).ofLp u = ∑ k, c k * (v k).ofLp u := by
  simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- Gram-Schmidt (Mathlib, on the Euclidean copies `toE (G g)`) gives an orthonormal-or-zero family
`ψE` with the same span. Its coordinate functions are the required `ψ`; the coefficient matrices
`A`, `B` come from the span memberships. -/
theorem onz_exists {n s : ℕ} (G : Fin s → (Fin n → ι) → ℝ) :
    ∃ ψ : Fin s → (Fin n → ι) → ℝ, IsONZ ψ ∧
      (∃ A : Fin s → Fin s → ℝ, ∀ g u, G g u = ∑ k, A g k * ψ k u) ∧
      (∃ B : Fin s → Fin s → ℝ, ∀ k u, ψ k u = ∑ g, B k g * G g u) := by
  let G' : Fin s → EuclideanSpace ℝ (Fin n → ι) := fun g => toE (G g)
  let ψE : Fin s → EuclideanSpace ℝ (Fin n → ι) := InnerProductSpace.gramSchmidtNormed ℝ G'
  have hspan : Submodule.span ℝ (Set.range ψE) = Submodule.span ℝ (Set.range G') :=
    (InnerProductSpace.span_gramSchmidtNormed_range G').trans (InnerProductSpace.span_gramSchmidt ℝ G')
  -- orthogonality of distinct Gram-Schmidt vectors
  have horth : ∀ k k', k ≠ k' → inner ℝ (ψE k) (ψE k') = 0 := by
    intro k k' h
    simp [ψE, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ G' h]
  -- each squared norm is 0 (zero vector) or 1 (normalised nonzero vector)
  have hnorm : ∀ k, inner ℝ (ψE k) (ψE k) = 0 ∨ inner ℝ (ψE k) (ψE k) = 1 := by
    intro k
    by_cases h : InnerProductSpace.gramSchmidt ℝ G' k = 0
    · left
      simp [ψE, InnerProductSpace.gramSchmidtNormed, h]
    · right
      have hn : ψE k ≠ 0 :=
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h)) h
      rw [real_inner_self_eq_norm_sq, InnerProductSpace.gramSchmidtNormed_unit_length' hn]
      norm_num
  have hG : ∀ g, G' g ∈ Submodule.span ℝ (Set.range ψE) := fun g => by
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self g)
  have hψ : ∀ k, ψE k ∈ Submodule.span ℝ (Set.range G') := fun k => by
    rw [← hspan]; exact Submodule.subset_span (Set.mem_range_self k)
  choose A hA using fun g => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hG g)
  choose B hB using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hψ k)
  refine ⟨fun k => WithLp.ofLp (ψE k), ⟨?_, ?_⟩, ⟨A, ?_⟩, ⟨B, ?_⟩⟩
  · intro k k' h
    rw [wInner_ofLp]
    exact horth k k' h
  · intro k
    rw [wInner_ofLp]
    exact hnorm k
  · intro g u
    have h := congrFun (congrArg WithLp.ofLp (hA g)) u
    simp only [ofLp_sum_apply] at h
    simpa [G', toE] using h.symm
  · intro k u
    have h := congrFun (congrArg WithLp.ofLp (hB k)) u
    simp only [ofLp_sum_apply] at h
    simpa [G', toE] using h.symm

end GwExponent.Algebra
