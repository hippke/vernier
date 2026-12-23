-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs

/-!
# Xd: a right inverse up to a monic determinant is the adjugate (package `XdAdjUniq`)

Source: standard linear algebra over the polynomial ring (`det (tI - A)` is monic, hence a non-zero-divisor).

Statement (`xd_adj_uniq`): for `M : Matrix (Fin n) (Fin n) ℝ[X]` with `M.det` monic and `M * S = M.det • 1`,
`S = adjugate M`.

Proof plan (about 40 lines).
* `Matrix.adjugate_mul M : adjugate M * M = M.det • 1`. Multiply `h` on the left by `adjugate M`:
  `adjugate M * (M * S) = (adjugate M * M) * S = M.det • S` (`Matrix.mul_assoc`, `Matrix.smul_mul`, `Matrix.one_mul`)
  and `adjugate M * (M.det • 1) = M.det • adjugate M` (`Matrix.mul_smul`, `Matrix.mul_one`).
* So `M.det • (S - adjugate M) = 0`; entrywise `M.det * (S i j - adjugate M i j) = 0` (`Matrix.ext_iff`,
  `Matrix.smul_apply`, `smul_eq_mul`), and `Polynomial.Monic.mul_right_eq_zero_iff hm` gives `S i j = adjugate M i j`
  (`sub_eq_zero`).
-/

open Polynomial

namespace GwExponent.Algebra

variable {n : ℕ}

theorem xd_adj_uniq (M S : Matrix (Fin n) (Fin n) ℝ[X]) (hm : M.det.Monic)
    (h : M * S = M.det • (1 : Matrix (Fin n) (Fin n) ℝ[X])) : S = Matrix.adjugate M := by
  have hsmul : M.det • S = M.det • Matrix.adjugate M := by
    calc M.det • S = (Matrix.adjugate M * M) * S := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = Matrix.adjugate M * (M * S) := by rw [Matrix.mul_assoc]
      _ = Matrix.adjugate M * (M.det • (1 : Matrix (Fin n) (Fin n) ℝ[X])) := by rw [h]
      _ = M.det • Matrix.adjugate M := by rw [Matrix.mul_smul, Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  have hij := congrFun (congrFun hsmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact hm.isRegular.left hij

end GwExponent.Algebra
