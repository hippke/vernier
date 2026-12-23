-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: rank-one gates (package `XpGate`)

The pair-response moment hypothesis of the paper (`exponent_twelve`: `∫ (sᵀ A s)^6 dμ ≤ F` for every gate, i.e. every
PSD `A` with `‖A‖_F = 1`) is used here only for rank-one projections `A = v vᵀ`, `‖v‖ = 1`, whose response is the
one-dimensional energy `⟪v, s⟫²`.

* `xp_rankOne_gate`: for a unit vector `v` there is a gate with `response g x = ⟪v, x⟫²` for all `x`.
  Plan: `A := Matrix.vecMulVec (fun i => v i) (fun i => v i)`, `b := 0`.
  PSD: `Matrix.posSemidef_vecMulVec_self_star` (or directly: `xᴴ A x = (∑ vᵢ xᵢ)² ≥ 0`; `Matrix.PosSemidef` via
  `Matrix.posSemidef_iff_dotProduct_mulVec`/`IsHermitian` from `Matrix.vecMulVec_transpose`).
  `frob2 A = ∑ᵢⱼ vᵢ² vⱼ² = (∑ vᵢ²)² = ‖v‖⁴ = 1` (`Finset.sum_mul_sum`, `EuclideanSpace.norm_eq`,
  `Real.sq_sqrt`). `response g x = qf A x = ∑ᵢⱼ xᵢ vᵢ vⱼ xⱼ = (∑ᵢ vᵢ xᵢ)² = ⟪v, x⟫²`
  (`Matrix.vecMulVec_apply`, `Finset.sum_mul_sum`, `PiLp.inner_apply`/`EuclideanSpace.inner_eq_star_dotProduct`,
  `RCLike.inner_apply`, `conj_trivial`, `ring`).
-/

namespace GwExponent.Algebra

open GwExponent

/-- A unit vector has unit squared Euclidean norm: `∑ᵢ vᵢ² = 1`. -/
private theorem xp_sum_sq_of_norm_eq_one {d : ℕ} (v : Sp d) (hv : ‖v‖ = 1) :
    ∑ i, v i ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [hv] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

/-- The rank-one matrix `v vᵀ`, with `vᵀ` written as the second factor of `vecMulVec`. -/
private noncomputable def xpRankOneMat {d : ℕ} (v : Sp d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (fun i => v i) (fun i => v i)

/-- `v vᵀ` is positive semidefinite. -/
private theorem xp_rankOne_psd {d : ℕ} (v : Sp d) : (xpRankOneMat v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (fun i => v i)
  simpa [xpRankOneMat] using h

/-- The Frobenius norm of `v vᵀ` is `(∑ᵢ vᵢ²)²`, which is `1` for a unit vector. -/
private theorem xp_rankOne_frob {d : ℕ} (v : Sp d) (hv : ‖v‖ = 1) :
    frob2 (xpRankOneMat v) = 1 := by
  have hs := xp_sum_sq_of_norm_eq_one v hv
  have e : frob2 (xpRankOneMat v) = (∑ i, v i ^ 2) * (∑ j, v j ^ 2) := by
    unfold frob2
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [xpRankOneMat, Matrix.vecMulVec_apply]
    ring
  rw [e, hs]
  norm_num

/-- The response of the rank-one gate is the squared one-dimensional projection `⟪v, x⟫²`. -/
private theorem xp_rankOne_response {d : ℕ} (v x : Sp d) :
    qf (xpRankOneMat v) x = inner ℝ v x ^ 2 := by
  have hinner : inner ℝ v x = ∑ i, v i * x i := by
    simp [PiLp.inner_apply, mul_comm]
  unfold qf
  rw [hinner, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [xpRankOneMat, Matrix.vecMulVec_apply]
  ring

theorem xp_rankOne_gate {d : ℕ} (v : Sp d) (hv : ‖v‖ = 1) :
    ∃ g : Gate d, ∀ x, response g x = inner ℝ v x ^ 2 := by
  refine ⟨{ A := xpRankOneMat v
            b := 0
            psd := xp_rankOne_psd v
            frob := xp_rankOne_frob v hv
            b_nonneg := le_rfl }, fun x => ?_⟩
  exact xp_rankOne_response v x

end GwExponent.Algebra
