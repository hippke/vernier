-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchFrobMul

/-!
# Frobenius norm of a power (package `WchFrobPow`)

Source: `TOEPLITZ.md` sect. 8 (`trace_holder`).

Statement. For a complex square matrix `A` and `k : ℕ`: `‖A^(k+1)‖_F² ≤ ‖A‖^(2k) ‖A‖_F²`.

Proof plan. Induction on `k`. `k = 0`: `pow_one`, `pow_zero`, `one_mul` (`le_refl`).
Step: `A ^ (k + 2) = A * A ^ (k + 1)` (`pow_succ'`), `wch_cfrob_mul_le A (A ^ (k + 1))`, then the induction
hypothesis multiplied by `specNorm A ^ 2 ≥ 0` (`mul_le_mul_of_nonneg_left`, `sq_nonneg`), and
`specNorm A ^ 2 * specNorm A ^ (2 * k) = specNorm A ^ (2 * (k + 1))` (`← pow_add`, `ring_nf`), `mul_assoc`.
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- `‖A^(k+1)‖_F² ≤ ‖A‖_op^(2k) ‖A‖_F²`. -/
theorem wch_cfrob_pow_succ_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (k : ℕ) :
    cfrob (A ^ (k + 1)) ≤ specNorm A ^ (2 * k) * cfrob A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A (k + 1)]
    calc cfrob (A * A ^ (k + 1)) ≤ specNorm A ^ 2 * cfrob (A ^ (k + 1)) :=
          wch_cfrob_mul_le A (A ^ (k + 1))
      _ ≤ specNorm A ^ 2 * (specNorm A ^ (2 * k) * cfrob A) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = specNorm A ^ (2 * (k + 1)) * cfrob A := by ring

end GwExponent.Algebra
