-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchFrobPow
import GwExponent.Algebra.WchTraceCS

/-!
# Trace Hölder bound (package `WchTraceHolder`, Lemma ON of TOEPLITZ)

Source: `TOEPLITZ.md` sect. 8 (`trace_holder`).

Statement. For a complex square matrix `A` and `j ≥ 2`: `|tr A^j| ≤ ‖A‖^(j-2) ‖A‖_F²`
(`specNorm` = operator norm, `cfrob` = SQUARED Frobenius norm, so the right side is `specNorm A ^ (j-2) * cfrob A`).
Real matrices are the special case of real entries.

Proof plan. `obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩`; `Nat.add_sub_cancel` for `k + 2 - 2 = k`.
`A ^ (k + 2) = A * A ^ (k + 1)` (`pow_succ'`). `wch_trace_mul_sq_le A (A ^ (k + 1))` and `wch_cfrob_pow_succ_le A k`
give `‖tr‖² ≤ cfrob A * (specNorm A ^ (2k) * cfrob A) = (specNorm A ^ k * cfrob A)²` (`mul_le_mul_of_nonneg_left`,
`cfrob_nonneg`, `ring`). Conclude with `(pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp`
(`specNorm_nonneg`, `cfrob_nonneg`).
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- Lemma ON: `|tr A^j| ≤ ‖A‖_op^(j-2) ‖A‖_F²` for `j ≥ 2`. -/
theorem wch_trace_holder {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {j : ℕ} (hj : 2 ≤ j) :
    ‖Matrix.trace (A ^ j)‖ ≤ specNorm A ^ (j - 2) * cfrob A := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpow : A ^ (k + 2) = A * A ^ (k + 1) := pow_succ' A (k + 1)
  have hs : 0 ≤ specNorm A := specNorm_nonneg A
  have hc : 0 ≤ cfrob A := cfrob_nonneg A
  have h1 := wch_trace_mul_sq_le A (A ^ (k + 1))
  have h2 := wch_cfrob_pow_succ_le A k
  have h3 : cfrob A * cfrob (A ^ (k + 1)) ≤ cfrob A * (specNorm A ^ (2 * k) * cfrob A) :=
    mul_le_mul_of_nonneg_left h2 hc
  have key : ‖Matrix.trace (A ^ (k + 2))‖ ^ 2 ≤ (specNorm A ^ k * cfrob A) ^ 2 := by
    rw [hpow]
    calc ‖Matrix.trace (A * A ^ (k + 1))‖ ^ 2 ≤ cfrob A * cfrob (A ^ (k + 1)) := h1
      _ ≤ cfrob A * (specNorm A ^ (2 * k) * cfrob A) := h3
      _ = (specNorm A ^ k * cfrob A) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hs _) hc) two_ne_zero).mp key

end GwExponent.Algebra
