-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDefs

/-!
# Elementary interface to the spectral norm (package `SpkOpNorm`)

`specNorm` is Mathlib's L2 operator norm of a rectangular complex matrix. This file states the facts the
rest of part Spk uses, in terms of `cnsq` (squared Euclidean norm of plain vectors `n → ℂ`):
* `cnsq x = ‖x‖²` in `EuclideanSpace ℂ n`;
* `cnsq (X x) ≤ ‖X‖² cnsq x`;  `‖X‖ ≤ B` as soon as `cnsq (X x) ≤ B² cnsq x` for all `x` (`B ≥ 0`);
* `‖Xᴴ‖ = ‖X‖`, `‖Xᴴ X‖ = ‖X‖²`, `‖z • X‖ = |z| ‖X‖`, `‖X‖ ≥ 0`.

Source: standard (SPIKE.md uses these implicitly).

Proof plan. Work under `open scoped Matrix.Norms.L2Operator`; then `specNorm X = ‖X‖` by `rfl`.
1. `cnsq_nonneg`: `Finset.sum_nonneg` + `sq_nonneg`/`positivity`.
2. `cnsq_eq_norm_sq`: `rw [EuclideanSpace.norm_sq_eq]; rfl` (checked by the designer).
3. `specNorm_nonneg`: `norm_nonneg`.
4. `cnsq_mulVec_le`: `Matrix.l2_opNorm_mulVec X ((EuclideanSpace.equiv n ℂ).symm x)` gives
   `‖equiv.symm (X *ᵥ x)‖ ≤ ‖X‖ ‖equiv.symm x‖` (the coercion of `equiv.symm x` back to a function is `x`;
   `simp` / `rfl`); square with `pow_le_pow_left₀ (norm_nonneg _)`, `mul_pow`, then step 2 twice.
5. `specNorm_le_of`: `Matrix.l2_opNorm_def`, `ContinuousLinearMap.opNorm_le_bound _ hB`; for `v` put
   `x = (EuclideanSpace.equiv n ℂ) v`; the image is `equiv.symm (X *ᵥ x)` (`Matrix.toEuclideanLin` apply
   lemmas / `simp [Matrix.toEuclideanLin]`); from `h x` and step 2: `‖X v‖² ≤ (B ‖v‖)²`, conclude with
   `pow_le_pow_iff_left₀` (or `abs_le_abs` + `sq_le_sq'`), both sides nonnegative.
6. `specNorm_conjTranspose`: `Matrix.l2_opNorm_conjTranspose`.
7. `specNorm_conjTranspose_mul_self`: `Matrix.l2_opNorm_conjTranspose_mul_self`, `sq`.
8. `specNorm_smul`: `norm_smul` with the scoped `Matrix.instL2OpNormedSpace` (or via `l2_opNorm_def`,
   `map_smul`, `norm_smul`).
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace GwExponent.Algebra

/-- `specNorm` is the L2 operator norm `‖X‖` (definitional unfolding of the scoped instance). -/
theorem specNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) :
    specNorm X = ‖X‖ := rfl

/-- Squared norm of a vector in `EuclideanSpace` equals `cnsq` of its coordinates. -/
private theorem cnsq_eq_euclid_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    cnsq x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem cnsq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ cnsq x := by
  unfold cnsq
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

theorem cnsq_eq_norm_sq {n : Type*} [Fintype n] (x : n → ℂ) :
    cnsq x = ‖(EuclideanSpace.equiv n ℂ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem specNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) :
    0 ≤ specNorm X := by
  rw [specNorm_eq_norm]
  exact norm_nonneg X

theorem cnsq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ)
    (x : n → ℂ) : cnsq (X *ᵥ x) ≤ specNorm X ^ 2 * cnsq x := by
  have h1 := Matrix.l2_opNorm_mulVec X ((EuclideanSpace.equiv n ℂ).symm x)
  have h2 : ((EuclideanSpace.equiv n ℂ).symm x).ofLp = x := rfl
  rw [h2] at h1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, ← cnsq_eq_norm_sq, ← cnsq_eq_norm_sq] at h3
  rw [specNorm_eq_norm]
  calc cnsq (X *ᵥ x) ≤ _ := le_of_eq (by rw [cnsq_eq_norm_sq])
    _ ≤ _ := h3

theorem specNorm_le_of {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x : n → ℂ, cnsq (X *ᵥ x) ≤ B ^ 2 * cnsq x) : specNorm X ≤ B := by
  rw [specNorm_eq_norm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  have hv : ‖((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X) v‖
      = ‖(EuclideanSpace.equiv m ℂ).symm (X *ᵥ v.ofLp)‖ := rfl
  have key := h v.ofLp
  have k1 := cnsq_eq_norm_sq (X *ᵥ v.ofLp)
  have k2 := cnsq_eq_euclid_sq v
  rw [k1, k2, ← mul_pow] at key
  rw [hv]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)) two_ne_zero).mp key

theorem specNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) : specNorm Xᴴ = specNorm X := by
  rw [specNorm_eq_norm, specNorm_eq_norm]
  exact Matrix.l2_opNorm_conjTranspose X

theorem specNorm_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : specNorm (Xᴴ * X) = specNorm X ^ 2 := by
  rw [specNorm_eq_norm, specNorm_eq_norm, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

theorem specNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (z : ℂ)
    (X : Matrix m n ℂ) : specNorm (z • X) = ‖z‖ * specNorm X := by
  rw [specNorm_eq_norm, specNorm_eq_norm]
  exact norm_smul z X

end GwExponent.Algebra
