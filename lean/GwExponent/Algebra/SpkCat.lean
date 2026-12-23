-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkOpNorm

/-!
# Concatenations: `‖∑ A Aᴴ‖ = ‖[A_1 ⋯ A_n]ᴴ‖²` (package `SpkCat`)

With `B = rowCat A = [A_1 ⋯ A_n]` and `C = colCat A` (vertical stack):
* `B Bᴴ = ∑ A Aᴴ`, `Cᴴ C = ∑ Aᴴ A`;
* `|Bᴴ x|² = ∑_l |A_lᴴ x|²`, `|C y|² = ∑_l |A_l y|²`;
* `‖∑ A Aᴴ‖ = ‖Bᴴ‖²`, `‖∑ Aᴴ A‖ = ‖C‖²` (C*-identity).
These turn the two quadratic forms of `σ²` into norms of single matrices, so that the bound
`∑_l |A_lᴴ x|² ≤ σ² |x|²` and its maximiser come from `SpkOpNorm`/`SpkAttain`.

Source: SPIKE.md sect. 1 (definition of `σ²`); standard.

Proof plan.
1. `rowCat_mul_conjTranspose`: `ext a a'`; `Matrix.mul_apply`, `Fintype.sum_prod_type`, `Matrix.sum_apply`,
   `Matrix.conjTranspose_apply`, `rowCat`.
2. `conjTranspose_colCat_mul`: same.
3. `cnsq_rowCat`: `((rowCat A)ᴴ *ᵥ x) (l, b) = ((A l)ᴴ *ᵥ x) b` (`Matrix.mulVec`, `dotProduct`,
   `Matrix.conjTranspose_apply`), then `Fintype.sum_prod_type`.
4. `cnsq_colCat`: `(colCat A *ᵥ y) (l, a) = (A l *ᵥ y) a`, `Fintype.sum_prod_type`.
5. `specNorm_sum_AAH`: rewrite `∑ A Aᴴ = (Bᴴ)ᴴ * Bᴴ` (step 1, `Matrix.conjTranspose_conjTranspose`), then
   `specNorm_conjTranspose_mul_self` with `X = Bᴴ`.
6. `specNorm_sum_AHA`: step 2, `specNorm_conjTranspose_mul_self` with `X = C`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- `B Bᴴ = ∑ A Aᴴ` for the horizontal concatenation `B = [A_1 ⋯ A_n]`: sum over the block index. -/
theorem rowCat_mul_conjTranspose (A : L → Matrix r c ℂ) :
    rowCat A * (rowCat A)ᴴ = ∑ l, A l * (A l)ᴴ := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, rowCat,
    Fintype.sum_prod_type]

/-- `Cᴴ C = ∑ Aᴴ A` for the vertical stack `C = colCat A`: sum over the block index. -/
theorem conjTranspose_colCat_mul (A : L → Matrix r c ℂ) :
    (colCat A)ᴴ * colCat A = ∑ l, (A l)ᴴ * A l := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, colCat,
    Fintype.sum_prod_type]

/-- Squared norm of `Bᴴ x` splits over the blocks: `|Bᴴ x|² = ∑_l |A_lᴴ x|²`. -/
theorem cnsq_rowCat (A : L → Matrix r c ℂ) (x : r → ℂ) :
    cnsq ((rowCat A)ᴴ *ᵥ x) = ∑ l, cnsq ((A l)ᴴ *ᵥ x) := by
  have key : ∀ (l : L) (b : c), ((rowCat A)ᴴ *ᵥ x) (l, b) = ((A l)ᴴ *ᵥ x) b := by
    intro l b
    simp [Matrix.mulVec, dotProduct, rowCat, Matrix.conjTranspose_apply]
  simp only [cnsq, Fintype.sum_prod_type, key]

/-- Squared norm of the stacked product `C y` splits over the blocks: `|C y|² = ∑_l |A_l y|²`. -/
theorem cnsq_colCat (A : L → Matrix r c ℂ) (y : c → ℂ) :
    cnsq (colCat A *ᵥ y) = ∑ l, cnsq (A l *ᵥ y) := by
  have key : ∀ (l : L) (a : r), (colCat A *ᵥ y) (l, a) = (A l *ᵥ y) a := by
    intro l a
    simp [Matrix.mulVec, dotProduct, colCat]
  simp only [cnsq, Fintype.sum_prod_type, key]

/-- `‖∑ A Aᴴ‖ = ‖Bᴴ‖²`: rewrite `∑ A Aᴴ = (Bᴴ)ᴴ Bᴴ` and use the C*-identity. -/
theorem specNorm_sum_AAH (A : L → Matrix r c ℂ) :
    specNorm (∑ l, A l * (A l)ᴴ) = specNorm ((rowCat A)ᴴ) ^ 2 := by
  have h : ∑ l, A l * (A l)ᴴ = ((rowCat A)ᴴ)ᴴ * (rowCat A)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, rowCat_mul_conjTranspose]
  rw [h]
  exact specNorm_conjTranspose_mul_self (rowCat A)ᴴ

/-- `‖∑ Aᴴ A‖ = ‖C‖²`: rewrite `∑ Aᴴ A = Cᴴ C` and use the C*-identity. -/
theorem specNorm_sum_AHA (A : L → Matrix r c ℂ) :
    specNorm (∑ l, (A l)ᴴ * A l) = specNorm (colCat A) ^ 2 := by
  rw [← conjTranspose_colCat_mul]
  exact specNorm_conjTranspose_mul_self (colCat A)

end GwExponent.Algebra
