-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDilAlg
import GwExponent.Algebra.SpkHerm

/-!
# `‖dil X ^ 8‖_F² ≥ 2 ‖X‖¹⁶` (package `SpkDilNorm`)

Source: SPIKE.md Thm 1 step 1 (`‖M~⁸‖_F² = tr (MMᴴ)⁸ + tr (MᴴM)⁸ ≥ 2 ‖M‖¹⁶`).

Proof plan.
1. `cfrob_fromBlocks_diag`: `Fintype.sum_sum_type` (rows and columns), `Matrix.fromBlocks_apply₁₁` etc.,
   `Matrix.zero_apply`, `norm_zero`, zero powers, `Finset.sum_const_zero`.
2. `specNorm_pow16_le_dil`: `dil_pow_eight`, step 1, `specNorm_pow16_le'` (for `(X Xᴴ)⁴`) and
   `specNorm_pow16_le` (for `(Xᴴ X)⁴`), `linarith`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- The squared Frobenius norm of a block-diagonal matrix is the sum of those of the diagonal blocks. -/
theorem cfrob_fromBlocks_diag (P : Matrix r r ℂ) (Q : Matrix c c ℂ) :
    cfrob (Matrix.fromBlocks P 0 0 Q) = cfrob P + cfrob Q := by
  unfold cfrob
  simp [Fintype.sum_sum_type]

/-- `2 ‖X‖¹⁶ ≤ ‖dil X ^ 8‖_F²`: the two diagonal blocks of `dil X ^ 8` each dominate `‖X‖¹⁶`. -/
theorem specNorm_pow16_le_dil (X : Matrix r c ℂ) : 2 * specNorm X ^ 16 ≤ cfrob (dil X ^ 8) := by
  have h1 := specNorm_pow16_le' X
  have h2 := specNorm_pow16_le X
  rw [dil_pow_eight, cfrob_fromBlocks_diag]
  linarith

end GwExponent.Algebra
