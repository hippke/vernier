-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs

/-!
# Xd: Jacobi's formula for the characteristic matrix (package `XdJacobi`)

Source: standard (Jacobi's formula `d/dt det(tI - A) = tr adj(tI - A)`), the step of Faddeev-LeVerrier that turns
the adjugate expansion into the Newton identities. Mathlib only has the value at `0` of the derivative of
`det (1 + X • M)` (`Matrix.derivative_det_one_add_X_smul`), not the full identity.

Statement (`xd_jacobi`): `derivative (det (charmatrix A)) = trace (adjugate (charmatrix A))` for
`A : Matrix (Fin n) (Fin n) ℝ`.

Proof plan (about 120 lines; implemented below). Write `C := charmatrix A`; entries `C a c = (if a = c then X else 0) - Polynomial.C (A a c)`
(`Matrix.charmatrix_apply`, `Matrix.diagonal_apply`), so `derivative (C a c) = if a = c then 1 else 0`
(`Polynomial.derivative_X`, `derivative_C`, `derivative_sub`).
* LHS: `Matrix.det_apply`: `det C = ∑_σ sign σ • ∏_i C (σ i) i`. `derivative` is additive and commutes with the
  `ℤˣ`-smul (`map_sum`, `Units.smul_def`, `derivative_smul`/`zsmul`). `Polynomial.derivative_prod_finset`:
  `derivative (∏_i C (σ i) i) = ∑_k (∏_{i ∈ univ.erase k} C (σ i) i) * derivative (C (σ k) k)`
  `= ∑_k [σ k = k] ∏_{i ≠ k} C (σ i) i`.
* RHS: `Matrix.trace`, `Matrix.adjugate_apply`: `adjugate C k k = det (C.updateRow k (Pi.single k 1))`;
  `Matrix.det_apply` again; the entry `(C.updateRow k (Pi.single k 1)) (σ i) i` is `Pi.single k 1 i = [i = k]` if
  `σ i = k`, else `C (σ i) i` (`Matrix.updateRow_apply`). So the product is `[σ k = k] ∏_{i ≠ k} C (σ i) i`
  (`Finset.prod_eq_mul_prod_diff_singleton` at `i = k`; for `σ k ≠ k` the factor at `i = σ⁻¹ k ≠ k` is `0`).
* Both sides are `∑_σ ∑_k sign σ • [σ k = k] ∏_{i ≠ k} C (σ i) i`; `Finset.sum_comm`, `Finset.sum_congr`.
-/

open Finset Polynomial

namespace GwExponent.Algebra

variable {n : ℕ}

/-- The derivative of an entry of the characteristic matrix is the identity matrix entry. -/
private lemma xd_jacobi_deriv_entry (A : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    derivative (Matrix.charmatrix A a c) = if a = c then 1 else 0 := by
  rw [Matrix.charmatrix_apply]
  by_cases h : a = c <;> simp [h]

/-- The product over the matrix with row `k` replaced by the `k`-th unit vector. -/
private lemma xd_jacobi_prod_update (C : Matrix (Fin n) (Fin n) ℝ[X]) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    ∏ i, (C.updateRow k (Pi.single k 1)) (σ i) i =
      if σ k = k then ∏ i ∈ univ.erase k, C (σ i) i else 0 := by
  by_cases hk : σ k = k
  · simp only [hk, ↓reduceIte]
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
    have h1 : (C.updateRow k (Pi.single k 1)) (σ k) k = 1 := by
      simp [Matrix.updateRow_apply, hk]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have : σ i ≠ k := fun h => hik (σ.injective (h.trans hk.symm))
    simp [Matrix.updateRow_apply, this]
  · simp only [hk, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm k)) ?_
    have hne : σ.symm k ≠ k := fun h => hk (by simpa [h] using (σ.apply_symm_apply k))
    simp [Matrix.updateRow_apply, hne]

/-- Derivative term of the product: nonzero only at fixed points. -/
private lemma xd_jacobi_term (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ((∏ b ∈ univ.erase k, Matrix.charmatrix A (σ b) b) * derivative (Matrix.charmatrix A (σ k) k)) =
      if σ k = k then ∏ i ∈ univ.erase k, Matrix.charmatrix A (σ i) i else 0 := by
  rw [xd_jacobi_deriv_entry]
  split_ifs <;> simp

theorem xd_jacobi (A : Matrix (Fin n) (Fin n) ℝ) :
    derivative (Matrix.charmatrix A).det = (Matrix.adjugate (Matrix.charmatrix A)).trace := by
  set C := Matrix.charmatrix A with hC
  have hL : derivative C.det = ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
      Equiv.Perm.sign σ • (if σ k = k then ∏ i ∈ univ.erase k, C (σ i) i else 0) := by
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, derivative_prod_finset, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Units.smul_def, xd_jacobi_term A σ k]
  have hR : (Matrix.adjugate C).trace = ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
      Equiv.Perm.sign σ • (if σ k = k then ∏ i ∈ univ.erase k, C (σ i) i else 0) := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => by rw [xd_jacobi_prod_update]
  rw [hL, hR]

end GwExponent.Algebra
