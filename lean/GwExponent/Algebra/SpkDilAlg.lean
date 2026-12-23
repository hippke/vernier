-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDefs

/-!
# Algebra of the Hermitian dilation (package `SpkDilAlg`)

* `dil (liftM A (cmean μ θ)) = ∑_{k : L × Fin 2} μ_θ(k) · rlet A k` (real coefficients);
* `dil X * dil X = diag(X Xᴴ, Xᴴ X)` and `dil X ^ 8 = diag((X Xᴴ)⁴, (Xᴴ X)⁴)`.

Source: SPIKE.md Thm 1 steps 1-2.

Proof plan.
1. `dil_add`, `dil_sum`: `Matrix.conjTranspose_add`, `Matrix.fromBlocks_add`, `add_zero`; `dil_sum` by
   `Finset.induction_on` (or `map_sum` after packaging `dil` as an `AddMonoidHom`), `dil_zero` from
   `Matrix.conjTranspose_zero`, `Matrix.fromBlocks_zero`.
2. `dil_smul_real`: `Matrix.conjTranspose_smul`, `Complex.star_def`, `Complex.conj_ofReal`,
   `Matrix.fromBlocks_smul`, `smul_zero`.
3. `dil_liftM_cmean`: unfold `liftM`, `cmean`; `add_smul`, `mul_smul` (write `(a + b * I) • A = (a:ℂ) • (1 • A)
   + (b:ℂ) • (I • A)`), `dil_sum`, `dil_add`, `dil_smul_real`; RHS: `Fintype.sum_prod_type`, `Fin.sum_univ_two`,
   `rlet`, `phq` (`if_pos rfl`, `if_neg (by decide)`), `one_smul`.
4. `dil_mul_self`: `Matrix.fromBlocks_multiply`, `Matrix.zero_mul`, `Matrix.mul_zero`, `add_zero`, `zero_add`.
5. `dil_pow_eight`: `pow_mul` (`8 = 2 * 4`), `sq`, step 4, `Matrix.fromBlocks_diagonal_pow`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- The dilation of the zero matrix is zero. -/
private lemma dil_zero : dil (0 : Matrix r c ℂ) = 0 := by
  simp [dil]

/-- The Hermitian dilation is additive. -/
theorem dil_add (X Y : Matrix r c ℂ) : dil (X + Y) = dil X + dil Y := by
  simp only [dil, Matrix.conjTranspose_add, Matrix.fromBlocks_add, add_zero]

/-- The Hermitian dilation commutes with finite sums. -/
theorem dil_sum {β : Type*} (s : Finset β) (X : β → Matrix r c ℂ) :
    dil (∑ i ∈ s, X i) = ∑ i ∈ s, dil (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dil_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dil_add, ih]

/-- The Hermitian dilation is homogeneous under real scalars. -/
theorem dil_smul_real (t : ℝ) (X : Matrix r c ℂ) : dil ((t : ℂ) • X) = (t : ℂ) • dil X := by
  simp only [dil, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.fromBlocks_smul, smul_zero]

theorem dil_liftM_cmean (A : L → Matrix r c ℂ) (μ : Θ → L × Fin 2 → ℝ) (θ : Θ) :
    dil (liftM A (cmean μ θ)) = ∑ k : L × Fin 2, (μ θ k : ℂ) • rlet A k := by
  -- Split the complex scalar `μ(l,0) + i μ(l,1)` into its two real letters.
  have key : ∀ l : L, cmean μ θ l • A l
      = (μ θ (l, 0) : ℂ) • A l + (μ θ (l, 1) : ℂ) • (phq 1 • A l) := by
    intro l
    simp [cmean, phq, add_smul, mul_smul]
  have h0 : ∀ l : L, rlet A (l, 0) = dil (A l) := by
    intro l
    simp [rlet, phq]
  have h1 : ∀ l : L, rlet A (l, 1) = dil (phq 1 • A l) := fun l => rfl
  unfold liftM
  simp only [key]
  rw [dil_sum]
  simp only [dil_add, dil_smul_real]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, h0, h1]

/-- The square of the dilation is block diagonal: `dil X ^ 2 = diag(X Xᴴ, Xᴴ X)`. -/
theorem dil_mul_self (X : Matrix r c ℂ) :
    dil X * dil X = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  simp only [dil, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- Eighth power of the dilation: `dil X ^ 8 = diag((X Xᴴ)⁴, (Xᴴ X)⁴)`. -/
theorem dil_pow_eight (X : Matrix r c ℂ) :
    dil X ^ 8 = Matrix.fromBlocks ((X * Xᴴ) ^ 4) 0 0 ((Xᴴ * X) ^ 4) := by
  have h2 : dil X ^ 2 = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [sq, dil_mul_self]
  rw [show dil X ^ 8 = (dil X ^ 2) ^ 4 by rw [← pow_mul], h2, Matrix.fromBlocks_diagonal_pow]

end GwExponent.Algebra
