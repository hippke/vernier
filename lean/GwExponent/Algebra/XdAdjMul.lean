-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdHorner

/-!
# Xd: the characteristic matrix times the Horner expansion is `χ • 1` (package `XdAdjMul`)

Source: Faddeev-LeVerrier (standard): `adj(tI - A) = ∑_{k<n} t^(n-1-k) H_k` with the Horner sums `H_k`; here the
product identity `(tI - A) · ∑_k t^(n-1-k) H_k = χ(t) I`, which uses the Horner recursion and Cayley-Hamilton.

Statement (`xd_adj_mul`, `1 ≤ n`): `charmatrix A * xdAdjS A = A.charpoly • 1` in `Matrix (Fin n) (Fin n) ℝ[X]`.

Proof plan (about 150 lines). Notation `φ := Polynomial.C`, `M^φ := M.map φ` (a ring hom on matrices:
`Matrix.map_mul`, `Matrix.map_add`, `Matrix.map_smul`/`(c • 1)^φ = φ c • 1`, `Matrix.map_one`).
* `charmatrix A = X • 1 - A^φ` (`Matrix.charmatrix`, `Matrix.scalar_apply`, `smul_one_eq_diagonal` or `ext` +
  `Matrix.charmatrix_apply`).
* `(X • 1 - A^φ) * ∑_{k<n} X^(n-1-k) • H_k^φ = ∑_{k<n} X^(n-k) • H_k^φ - ∑_{k<n} X^(n-1-k) • (A H_k)^φ`
  (`Matrix.sub_mul`, `Finset.mul_sum`, `Matrix.smul_mul`, `Matrix.mul_smul`, `smul_smul`, `pow_succ`, with
  `n - 1 - k + 1 = n - k` for `k < n`).
* Substitute `A H_k = H_(k+1) - χ_(n-(k+1)) • 1` for `k + 1 < n` (`xd_horner_succ`) and
  `A H_(n-1) = -χ_0 • 1` (`xd_horner_CH`). Peel `k = 0` from the first sum (`Finset.sum_range_succ'`,
  `H_0 = 1` by `xd_horner_zero`) and `k = n-1` from the second (`Finset.sum_range_succ`); the `H`-terms telescope
  (`∑_{k<n-1} X^(n-1-k) H_(k+1)` in both), leaving `X^n • 1 + ∑_{k<n} X^(n-1-k) • φ χ_(n-1-k) • 1`.
* `A.charpoly • 1 = (∑_{l ≤ n} φ χ_l * X^l) • 1` (`Polynomial.as_sum_range_C_mul_X_pow`, `natDegree = n`), reindex
  `l = n-1-k` (`Finset.sum_range_reflect`) and use `χ_n = 1` (`xd_charpoly_coeff_n`). Alternatively compare entries
  and coefficients (`Matrix.ext`, `Polynomial.ext`), whichever is shorter.
-/

open Finset Polynomial

namespace GwExponent.Algebra

variable {n : ℕ}

/-- `charmatrix A = X • 1 - A.map C`. -/
private lemma charmatrix_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.charmatrix A = (X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) - A.map Polynomial.C := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.charmatrix_apply]
  · simp [Matrix.charmatrix_apply, h, Matrix.one_apply]

/-- Mapping a scalar matrix along `C`. -/
private lemma map_smul_one (c : ℝ) :
    ((c • (1 : Matrix (Fin n) (Fin n) ℝ)).map Polynomial.C) =
      (Polynomial.C c) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply]

/-- `(X • 1 - A) * H_k = X • H_k - H_(k+1) + χ_(n-(k+1)) • 1` over `ℝ[X]`. -/
private lemma step (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.charmatrix A * (xdHorner A k).map Polynomial.C =
      (X : ℝ[X]) • (xdHorner A k).map Polynomial.C - (xdHorner A (k + 1)).map Polynomial.C
        + (Polynomial.C (A.charpoly.coeff (n - (k + 1)))) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  have h1 : A.map Polynomial.C * (xdHorner A k).map Polynomial.C =
      (xdHorner A (k + 1)).map Polynomial.C -
        (Polynomial.C (A.charpoly.coeff (n - (k + 1)))) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
    have hsub : ∀ M N : Matrix (Fin n) (Fin n) ℝ, (M - N).map Polynomial.C = M.map Polynomial.C - N.map Polynomial.C := by
      intro M N; ext i j; simp
    rw [← Matrix.map_mul, ← map_smul_one, ← hsub, xd_horner_succ]
    congr 1
    abel
  rw [charmatrix_eq, Matrix.sub_mul, Matrix.smul_mul, one_mul, h1]
  abel

/-- The partial Horner sums `S_m = ∑_{k<m} X^(m-1-k) • H_k`. -/
private noncomputable def S (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  ∑ k ∈ range m, (X ^ (m - 1 - k) : ℝ[X]) • (xdHorner A k).map Polynomial.C

private lemma S_succ (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    S A (m + 1) = (X : ℝ[X]) • S A m + (xdHorner A m).map Polynomial.C := by
  unfold S
  rw [Finset.sum_range_succ, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [smul_smul, ← pow_succ']
    congr 2
    omega
  · simp

/-- Invariant: `(X • 1 - A) * S_m + H_m = X^m • 1 + ∑_{j<m} X^(m-1-j) χ_(n-1-j) • 1`. -/
private lemma inv (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix.charmatrix A * S A m + (xdHorner A m).map Polynomial.C =
      ((X : ℝ[X]) ^ m + ∑ j ∈ range m, (X : ℝ[X]) ^ (m - 1 - j) * Polynomial.C (A.charpoly.coeff (n - 1 - j)))
        • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  induction m with
  | zero => simp [S, xd_horner_zero]
  | succ m ih =>
    rw [S_succ, mul_add, Matrix.mul_smul, step, add_smul, Finset.sum_range_succ]
    have e : (X : ℝ[X]) • (Matrix.charmatrix A * S A m + (xdHorner A m).map Polynomial.C) =
        (X : ℝ[X]) • (((X : ℝ[X]) ^ m + ∑ j ∈ range m, (X : ℝ[X]) ^ (m - 1 - j) *
          Polynomial.C (A.charpoly.coeff (n - 1 - j))) • (1 : Matrix (Fin n) (Fin n) ℝ[X])) := by rw [ih]
    have hs : ∑ j ∈ range m, (X : ℝ[X]) ^ (m + 1 - 1 - j) * Polynomial.C (A.charpoly.coeff (n - 1 - j)) =
        X * ∑ j ∈ range m, (X : ℝ[X]) ^ (m - 1 - j) * Polynomial.C (A.charpoly.coeff (n - 1 - j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    have hn : n - 1 - m = n - (m + 1) := by omega
    rw [hs, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, hn, pow_succ']
    rw [smul_smul, mul_add] at e
    simp only [add_smul, smul_sub, smul_add, smul_smul, mul_add] at e ⊢
    rw [← sub_eq_zero] at e ⊢
    rw [← e]
    abel

theorem xd_adj_mul (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) :
    Matrix.charmatrix A * xdAdjS A = A.charpoly • (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  have hS : xdAdjS A = S A n := rfl
  have hH : xdHorner A n = 0 := by
    have h1 := xd_horner_succ A (n - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_self] at h1
    exact h1.trans (xd_horner_CH A hn)
  have := inv A n
  rw [hH, Matrix.map_zero _ (map_zero _), add_zero] at this
  rw [hS, this]
  congr 1
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow A.charpoly, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Finset.sum_range_succ, xd_charpoly_coeff_n]
  rw [← Finset.sum_range_reflect]
  simp only [map_one, one_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [mul_comm]
  congr 3 <;> omega

end GwExponent.Algebra
