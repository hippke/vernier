-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevThmA
import GwExponent.Algebra.LevGS

/-!
# Thm A for the span of arbitrary A-side factors

Source: LEVELSET.md sect. 0 item 1 and Thm A ("V the span of the A-side factors").

Statement (`thmA_span`). `T = ∑_{k<M} a_k b_k` with arbitrary `a_k ∈ L²₀(A)` and `b_k ∈ W ⊆ L²₀(B)`
(`SubFrame μ W Γ`), `σ_T > 0`, `c > 0`, `T` `(c, K)`-spread. Then there is an orthonormal basis `v` of
`V := span (a_k)` (`R ≤ M` elements, all in `L²₀(A)`), and `Γ > 0`, and for every `E` with `P(E) ≤ 1/(4K)`:
`c²/(4Γ) ≤ E_θ[1_{E^c} ‖α_V(θ)‖²]`. By `lev_alphaSq_eq_of_span_eq` the right side is the same for every
orthonormal basis of `V`.

Plan. `lev_exists_orthonormal a` gives `v`; `a_k ∈ span a = span v` (`Submodule.subset_span`,
`Set.mem_range_self`); `v_r ∈ span a` hence `InL20 A (v r)` by `lev_inL20_of_mem_span`. Apply `thmA`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem thmA_span (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {M : ℕ}
    (a b : Fin M → (ι → Bool) → ℝ) (haA : ∀ k, InL20 A (a k))
    (W : Submodule ℝ ((ι → Bool) → ℝ)) (hWB : ∀ w ∈ W, InL20 B w) {Γ : ℝ} (hΓ : SubFrame μ W Γ)
    (hb : ∀ k, b k ∈ W) {c K : ℝ} (hc : 0 < c) (hσ : 0 < nullVar (fun x => ∑ k, a k x * b k x))
    (hsp : IsSpread μ (fun x => ∑ k, a k x * b k x) c K) :
    ∃ (R : ℕ) (v : Fin R → (ι → Bool) → ℝ), R ≤ M ∧ NullOrthonormal v ∧ (∀ r, InL20 A (v r)) ∧
      Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range a) ∧ 0 < Γ ∧
      ∀ E : Finset Θ, lmass E ≤ 1 / (4 * K) → c ^ 2 / (4 * Γ) ≤ offE E (alphaSq μ v) := by
  -- A null-orthonormal basis `v` of `span a`.
  obtain ⟨R, v, hRM, hv, hspan⟩ := lev_exists_orthonormal a
  -- Each `a_k` lies in `span v`, hence each `v_r` lies in `span a`, hence in `L²₀(A)`.
  have ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v) := fun k => by
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self k)
  have hvA : ∀ r, InL20 A (v r) := fun r =>
    lev_inL20_of_mem_span haA (by
      rw [← hspan]; exact Submodule.subset_span (Set.mem_range_self r))
  obtain ⟨hΓpos, hbound⟩ := thmA μ hAB v hvA hv W hWB hΓ a b ha hb hc hσ hsp
  exact ⟨R, v, hRM, hv, hvA, hspan, hΓpos, hbound⟩

end GwExponent.Algebra
