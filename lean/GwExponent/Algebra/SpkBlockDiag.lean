-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkAttain
import GwExponent.Algebra.SpkFrob

/-!
# Block-diagonal matrices: norms (package `SpkBlockDiag`)

For `M : P → Matrix r c ℂ` and `B = blockDiagonal M` (rows `r × P`, columns `c × P`):
* `|B v|² = ∑_k |M_k v_k|²` with `v_k = v(·, k)`;
* `‖B‖_F² = ∑_k ‖M_k‖_F²`;
* `‖M_k‖ ≤ ‖B‖` for every block `k`.

Source: standard; used for "several lifts are one block-diagonal lift" (SPIKE.md sect. 1, Cor. 2).

Proof plan.
1. `blockDiagonal_mulVec_apply` (private): `(B *ᵥ v) (i, k) = (M k *ᵥ fun j => v (j, k)) i`
   (`Matrix.mulVec`, `dotProduct`, `Fintype.sum_prod_type`, `Matrix.blockDiagonal_apply`, `ite_mul`, `zero_mul`,
   `Finset.sum_ite_eq`). Then `cnsq_blockDiagonal_mulVec` by `Fintype.sum_prod_type` and `Finset.sum_comm`.
2. `cfrob_blockDiagonal`: `Fintype.sum_prod_type` on rows and columns, `Matrix.blockDiagonal_apply`, off-diagonal
   terms `‖0‖² = 0` (`Finset.sum_ite_eq`).
3. `specNorm_le_blockDiagonal`: `exists_specNorm_attained (M k)`: `x` with `cnsq x ≤ 1`,
   `‖M_k‖² ≤ cnsq (M_k x)`. Put `v (j, k') = if k' = k then x j else 0`; by step 1
   `cnsq (B v) ≥ cnsq (M_k x)` (`Finset.single_le_sum`, `cnsq_nonneg`; for `k' ≠ k` the term is `cnsq 0`),
   `cnsq v = cnsq x ≤ 1`. `cnsq_mulVec_le B v`: `cnsq (B v) ≤ ‖B‖² cnsq v ≤ ‖B‖²`. So `‖M_k‖² ≤ ‖B‖²`; conclude with
   `pow_le_pow_iff_left₀` / `abs_le_abs` and `specNorm_nonneg`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {P r c : Type*} [Fintype P] [DecidableEq P] [Fintype r] [Fintype c] [DecidableEq c]

omit [Fintype r] [DecidableEq c] in
/-- Block `k` of `blockDiagonal M` applied to `v`: rows `(i, k)` see only the column slice `v(·, k)`. -/
private theorem blockDiagonal_mulVec_apply (M : P → Matrix r c ℂ) (v : c × P → ℂ) (i : r) (k : P) :
    (Matrix.blockDiagonal M *ᵥ v) (i, k) = (M k *ᵥ fun j => v (j, k)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply', ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq c] in
theorem cnsq_blockDiagonal_mulVec (M : P → Matrix r c ℂ) (v : c × P → ℂ) :
    cnsq (Matrix.blockDiagonal M *ᵥ v) = ∑ k, cnsq (M k *ᵥ fun j => v (j, k)) := by
  unfold cnsq
  rw [Fintype.sum_prod_type_right]
  simp only [blockDiagonal_mulVec_apply]

omit [DecidableEq c] in
/-- The squared Frobenius norm of a block-diagonal matrix is the sum of the block norms: the
off-diagonal blocks contribute zero, so for each entry `(i, j)` only the block `k` with `k' = k` survives. -/
theorem cfrob_blockDiagonal (M : P → Matrix r c ℂ) :
    cfrob (Matrix.blockDiagonal M) = ∑ k, cfrob (M k) := by
  have h : ∀ (i : r) (k : P) (j : c), ∑ k', ‖(Matrix.blockDiagonal M (i, k) (j, k'))‖ ^ 2
      = ‖M k i j‖ ^ 2 := by
    intro i k j
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Matrix.blockDiagonal_apply_ne _ _ _ (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold cfrob
  simp only [Fintype.sum_prod_type, h]
  exact Finset.sum_comm

/-- The spectral norm of each block is at most the spectral norm of the block-diagonal matrix:
test the big operator on a vector supported on the block `k`. -/
theorem specNorm_le_blockDiagonal (M : P → Matrix r c ℂ) (k : P) :
    specNorm (M k) ≤ specNorm (Matrix.blockDiagonal M) := by
  obtain ⟨x, hx1, hx2⟩ := exists_specNorm_attained (M k)
  set v : c × P → ℂ := fun p => if p.2 = k then x p.1 else 0 with hv_def
  have hcol : ∀ k', (fun j => v (j, k')) = if k' = k then x else 0 := by
    intro k'
    funext j
    by_cases h : k' = k <;> simp [hv_def, h]
  -- the block-`k` term of `cnsq (B v)` is `cnsq (M k x)`
  have h1 : cnsq (M k *ᵥ x) ≤ cnsq (Matrix.blockDiagonal M *ᵥ v) := by
    rw [cnsq_blockDiagonal_mulVec]
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (f := fun k' => cnsq (M k' *ᵥ fun j => v (j, k')))
        (fun k' _ => cnsq_nonneg _) (Finset.mem_univ k))
    simp [hcol]
  -- `cnsq v = cnsq x ≤ 1`
  have h2 : cnsq v ≤ 1 := by
    have hsum : ∀ k', ∑ j, ‖v (j, k')‖ ^ 2 = if k' = k then cnsq x else 0 := by
      intro k'
      by_cases h : k' = k
      · simp [hv_def, h, cnsq]
      · simp [hv_def, h]
    unfold cnsq
    rw [Fintype.sum_prod_type_right]
    simp only [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hx1
  have h3 := cnsq_mulVec_le (Matrix.blockDiagonal M) v
  have h4 : specNorm (M k) ^ 2 ≤ specNorm (Matrix.blockDiagonal M) ^ 2 := by
    have hB : 0 ≤ specNorm (Matrix.blockDiagonal M) ^ 2 := sq_nonneg _
    have h5 : specNorm (Matrix.blockDiagonal M) ^ 2 * cnsq v ≤ specNorm (Matrix.blockDiagonal M) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left h2 hB
    linarith
  exact (pow_le_pow_iff_left₀ (specNorm_nonneg _) (specNorm_nonneg _) two_ne_zero).mp h4

end GwExponent.Algebra
