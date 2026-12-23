-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdJacobi
import GwExponent.Algebra.XdAdjMul
import GwExponent.Algebra.XdAdjUniq

/-!
# Xd: Newton identities in Horner form, `tr H_k = (n - k) χ_(n-k)` (package `XdTraceCoef`)

Source: Faddeev-LeVerrier (standard). From `adj(tI - A) = ∑_{k<n} t^(n-1-k) H_k` (XdAdjMul + XdAdjUniq) and Jacobi
`χ' = tr adj(tI - A)` (XdJacobi), compare the coefficients of `t^(n-1-k)`.

Statement (`xd_trace_coef`, `k < n`): `((n - k : ℕ) : ℝ) * χ_(n-k) = trace (xdHorner A k)`.

Proof plan (about 80 lines).
* `hadj : xdAdjS A = adjugate (charmatrix A)`: `xd_adj_uniq _ _ (Matrix.charpoly_monic A) (xd_adj_mul A hn)`
  (`A.charpoly = det (charmatrix A)` by `rfl`/`Matrix.charpoly`), with `hn : 1 ≤ n` from `k < n`.
* `derivative A.charpoly = trace (xdAdjS A)` (`xd_jacobi`, `hadj`). Trace of the sum:
  `trace (xdAdjS A) = ∑_{k'<n} X^(n-1-k') * Polynomial.C (trace (xdHorner A k'))` (`Matrix.trace_sum`,
  `Matrix.trace_smul`, trace of `M.map C` is `C (trace M)`: `Matrix.trace`, `Matrix.map_apply`, `map_sum`).
* Coefficient of `X^(n-1-k)`: LHS `Polynomial.coeff_derivative`: `coeff (n-1-k) = χ_(n-k) * ((n-1-k : ℕ) + 1)`
  (`n - 1 - k + 1 = n - k`). RHS `Polynomial.finset_sum_coeff`, `Polynomial.coeff_X_pow_mul'`/`coeff_C_mul_X_pow`:
  only `k' = k` contributes (`n-1-k' = n-1-k ↔ k' = k` for `k, k' < n`; `Finset.sum_eq_single`).
  Rearrange (`mul_comm`, `Nat.cast_sub`, `push_cast`).
-/

open Finset Polynomial

namespace GwExponent.Algebra

variable {n : ℕ}

theorem xd_trace_coef (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < n) :
    ((n - k : ℕ) : ℝ) * A.charpoly.coeff (n - k) = (xdHorner A k).trace := by
  have hn : 1 ≤ n := by omega
  have hadj : xdAdjS A = Matrix.adjugate (Matrix.charmatrix A) :=
    xd_adj_uniq _ _ (Matrix.charpoly_monic A) (xd_adj_mul A hn)
  have hder : derivative A.charpoly = (xdAdjS A).trace := by
    rw [hadj]; exact xd_jacobi A
  have htr : (xdAdjS A).trace =
      ∑ k' ∈ range n, (X ^ (n - 1 - k') : ℝ[X]) * Polynomial.C (xdHorner A k').trace := by
    unfold xdAdjS
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp [Matrix.trace, Matrix.map_apply]
  have hc := congrArg (fun p : ℝ[X] => p.coeff (n - 1 - k)) hder
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (d : ℕ),
      (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := fun s f d =>
    map_sum (Polynomial.lcoeff ℝ d) f s
  have key : ∀ (a b : ℕ) (c : ℝ), ((X : ℝ[X]) ^ a * Polynomial.C c).coeff b =
      if b = a then c else 0 := by
    intro a b c
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
  rw [htr, hsum, Polynomial.coeff_derivative] at hc
  simp only [key] at hc
  rw [Finset.sum_eq_single k] at hc
  · have h1 : n - 1 - k + 1 = n - k := by omega
    rw [if_pos rfl, h1] at hc
    have h2 : ((n - 1 - k : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
      rw [← h1]; push_cast; ring
    rw [h2] at hc
    rw [mul_comm]; exact hc
  · intro k' hk' hne
    rw [Finset.mem_range] at hk'
    rw [if_neg]
    omega
  · intro h; exact absurd (Finset.mem_range.2 hk) h

end GwExponent.Algebra
