-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Cjd: orthonormal bases of a subspace of `ι → ℝ` for the dot product (linear algebra helper)

Statement (`cjd_orthonormal`): every subspace `U ≤ (ι → ℝ)` (`ι` finite) has vectors `e 0, …, e (r-1)` in `U`,
`r = finrank U`, orthonormal for `⬝ᵥ`, such that `x ⬝ᵥ y = ∑_i (x ⬝ᵥ e i) (e i ⬝ᵥ y)` for all `x ∈ U` and ALL `y`
(Parseval against the orthogonal projection onto `U`). Used for `‖Π_U X‖_F² ≤ dim U · ‖X‖_op²` (CONJD Thm C).

Proof plan (about 80 lines).
* Transport to `EuclideanSpace ℝ ι` with `e₀ := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm` (or `EuclideanSpace.equiv`);
  inner product there is `∑ x i * y i` (`EuclideanSpace.inner_eq_star_dotProduct` / `PiLp.inner_apply`), i.e. the dot product.
  `U' := U.map e₀`, `finrank U' = finrank U` (`LinearEquiv.finrank_map_eq`).
* `b := stdOrthonormalBasis ℝ U'` indexed by `Fin (finrank ℝ U')`; reindex to `Fin (finrank ℝ U)` (`Fin.cast`).
  `e i := e₀.symm (b i)`; membership from `Submodule.mem_map`; orthonormality from `b.orthonormal`
  (`orthonormal_iff_ite`).
* Parseval: for `x ∈ U'` and any `y`, `⟪x, y⟫ = ⟪x, P y⟫` with `P = U'.orthogonalProjection`
  (`Submodule.inner_orthogonalProjection_left_eq_right` or `inner_orthogonalProjection_eq_of_mem_left`), then
  `OrthonormalBasis.sum_inner_mul_inner b x (P y)` and `⟪b i, P y⟫ = ⟪b i, y⟫` (same lemma).
-/

open Finset
open scoped InnerProductSpace

namespace GwExponent.Algebra

/-- Parseval for a subspace: `⟪x, y⟫ = ∑ ⟪x, bᵢ⟫ ⟪bᵢ, y⟫` for `x ∈ K`. -/
private lemma cjd_parseval_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (K : Submodule ℝ E) (b : OrthonormalBasis (Fin n) ℝ K)
    (x : E) (hx : x ∈ K) (y : E) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪x, (b i : E)⟫_ℝ * ⟪(b i : E), y⟫_ℝ := by
  set p := K.starProjection y with hpdef
  have hp : p ∈ K := K.starProjection_apply_mem y
  have hq : y - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal y
  have key : ∀ z ∈ K, ⟪z, y⟫_ℝ = ⟪z, p⟫_ℝ := by
    intro z hz
    have h0 : ⟪z, y - p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hz hq
    have : y = p + (y - p) := by abel
    conv_lhs => rw [this]
    rw [inner_add_right, h0, add_zero]
  have h1 : ⟪x, y⟫_ℝ = ⟪(⟨x, hx⟩ : K), (⟨p, hp⟩ : K)⟫_ℝ := by
    rw [Submodule.coe_inner]
    exact key x hx
  have h2 : ∀ i, ⟪(b i : E), y⟫_ℝ = ⟪(b i : E), p⟫_ℝ := fun i => key _ (b i).2
  rw [h1, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2 i, Submodule.coe_inner, Submodule.coe_inner]

/-- The dot product is the Euclidean inner product after transport to `EuclideanSpace`. -/
private lemma cjd_dot_eq {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪(WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm x, (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm y⟫_ℝ
      = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem cjd_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Submodule ℝ (ι → ℝ)) :
    ∃ e : Fin (Module.finrank ℝ U) → (ι → ℝ),
      (∀ i, e i ∈ U) ∧ (∀ i i', e i ⬝ᵥ e i' = if i = i' then 1 else 0) ∧
      ∀ x ∈ U, ∀ y : ι → ℝ, x ⬝ᵥ y = ∑ i, (x ⬝ᵥ e i) * (e i ⬝ᵥ y) := by
  set e₀ : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm with he₀
  set U' : Submodule ℝ (EuclideanSpace ℝ ι) := U.map (e₀ : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι) with hU'
  have hfin : Module.finrank ℝ U' = Module.finrank ℝ U := LinearEquiv.finrank_map_eq e₀ U
  let b : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U' :=
    (stdOrthonormalBasis ℝ U').reindex (finCongr hfin)
  have hdot : ∀ x y : ι → ℝ, ⟪e₀ x, e₀ y⟫_ℝ = x ⬝ᵥ y := fun x y => cjd_dot_eq x y
  have hmem : ∀ i, e₀.symm (b i : EuclideanSpace ℝ ι) ∈ U := by
    intro i
    obtain ⟨x, hxU, hx⟩ := Submodule.mem_map.mp (b i).2
    have : e₀.symm (b i : EuclideanSpace ℝ ι) = x := by
      rw [← hx]
      exact LinearEquiv.symm_apply_apply e₀ x
    rw [this]
    exact hxU
  refine ⟨fun i => e₀.symm (b i : EuclideanSpace ℝ ι), hmem, ?_, ?_⟩
  · intro i i'
    rw [← orthonormal_iff_ite.mp b.orthonormal i i', ← hdot]
    simp
  · intro x hxU y
    have hxU' : e₀ x ∈ U' := Submodule.mem_map_of_mem hxU
    have hpar := cjd_parseval_aux U' b (e₀ x) hxU' (e₀ y)
    rw [← hdot, hpar]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hdot, ← hdot]
    simp

end GwExponent.Algebra
