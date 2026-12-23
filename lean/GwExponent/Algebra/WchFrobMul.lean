-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkFrob

/-!
# Frobenius norm of a product (package `WchFrobMul`)

Source: `TOEPLITZ.md` sect. 8 (`trace_holder`, second route: `‖A^(j-1)‖_F ≤ ‖A‖^(j-2) ‖A‖_F`).

Statement. For complex matrices `X : m × n`, `Y : n × p`: `‖XY‖_F² ≤ ‖X‖² ‖Y‖_F²`
(`cfrob`, `specNorm` of `SpkDefs`; `cfrob` is the SQUARED Frobenius norm).

Proof plan. `rw [cfrob_eq_sum_col (X * Y), cfrob_eq_sum_col Y, Finset.mul_sum]` (`SpkFrob`; needs `DecidableEq p`),
then `Finset.sum_le_sum`; for each column `b`: `(X * Y) *ᵥ e_b = X *ᵥ (Y *ᵥ e_b)` (`(Matrix.mulVec_mulVec _ _ _).symm`)
and `cnsq_mulVec_le X (Y *ᵥ Pi.single b 1)` (`SpkOpNorm`).
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- `‖XY‖_F² ≤ ‖X‖_op² ‖Y‖_F²`. -/
theorem wch_cfrob_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (X : Matrix m n ℂ) (Y : Matrix n p ℂ) : cfrob (X * Y) ≤ specNorm X ^ 2 * cfrob Y := by
  rw [cfrob_eq_sum_col (X * Y), cfrob_eq_sum_col Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Matrix.mulVec_mulVec]
  exact cnsq_mulVec_le X (Y *ᵥ Pi.single b 1)

end GwExponent.Algebra
