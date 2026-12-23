-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkOpNorm

/-!
# Frobenius norm and Cauchy-Schwarz for complex vectors (package `SpkFrob`)

Elementary facts about `cnsq` and `cfrob` (squared Euclidean / Frobenius norms):
* `cfrob X = ∑_b |X e_b|²` (columns), `cfrob Xᴴ = cfrob X`, scaling by `z` multiplies by `|z|²`;
* Cauchy-Schwarz `|xᴴ y|² ≤ |x|² |y|²`;
* `|X x|² ≤ ‖X‖_F² |x|²`;
* `|X x|⁴ ≤ |x|² |XᴴX x|²` (the step used to iterate on Hermitian powers in `SpkHerm`).

Source: standard; SPIKE.md Thm 1 steps 1 and 5.

Proof plan.
1. `cfrob_nonneg`: `positivity` after `unfold cfrob`.
2. `cfrob_eq_sum_col`: `Matrix.mulVec_single_one` (`X *ᵥ Pi.single b 1 = fun a => X a b`), `Finset.sum_comm`.
3. `cfrob_conjTranspose`: `Matrix.conjTranspose_apply`, `norm_star`, `Finset.sum_comm`.
4. `cnsq_smul`, `cfrob_smul`: `Pi.smul_apply`, `smul_eq_mul`, `norm_mul`, `mul_pow`, `Finset.mul_sum`.
5. `norm_dot_sq_le`: `‖∑ₐ star xₐ yₐ‖ ≤ ∑ₐ ‖xₐ‖ ‖yₐ‖` (`norm_sum_le`, `norm_mul`, `norm_star`), then
   `Finset.sum_mul_sq_le_sq_mul_sq` on the real sequences `‖xₐ‖, ‖yₐ‖`; square with `pow_le_pow_left₀`.
6. `cnsq_mulVec_le_cfrob`: per row `a`, `(X *ᵥ x) a = ∑_b X a b * x b`, step 5 with `star (X a ·)`
   (or directly `norm_sum_le` + `Finset.sum_mul_sq_le_sq_mul_sq`), sum over `a`, `Finset.sum_mul`.
7. `cnsq_mulVec_sq_le`: `cnsq v = (star v ⬝ᵥ v).re` (`Complex.mul_conj`/`Complex.normSq_eq_norm_sq`,
   `Complex.re_sum`); `star (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)` (`Matrix.star_mulVec`,
   `Matrix.dotProduct_mulVec`, `Matrix.vecMul_vecMul`/`Matrix.mulVec_mulVec`); then
   `re z ≤ ‖z‖` (`Complex.re_le_norm`), `0 ≤ cnsq (X *ᵥ x)`, square, step 5.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Cauchy-Schwarz for the bilinear sum `∑ f b * g b`: `|∑ f b g b|² ≤ |f|² |g|²`. -/
private theorem norm_sum_mul_sq_le (f g : n → ℂ) : ‖∑ b, f b * g b‖ ^ 2 ≤ cnsq f * cnsq g := by
  have h1 : ‖∑ b, f b * g b‖ ≤ ∑ b, ‖f b‖ * ‖g b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun b => ‖f b‖) (fun b => ‖g b‖)
  calc ‖∑ b, f b * g b‖ ^ 2 ≤ (∑ b, ‖f b‖ * ‖g b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ b, ‖f b‖ ^ 2) * ∑ b, ‖g b‖ ^ 2 := h2
    _ = cnsq f * cnsq g := rfl

theorem cfrob_nonneg (X : Matrix m n ℂ) : 0 ≤ cfrob X := by
  unfold cfrob
  positivity

theorem cfrob_eq_sum_col [DecidableEq n] (X : Matrix m n ℂ) :
    cfrob X = ∑ b, cnsq (X *ᵥ Pi.single b 1) := by
  unfold cfrob cnsq
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  exact Finset.sum_comm

theorem cfrob_conjTranspose (X : Matrix m n ℂ) : cfrob Xᴴ = cfrob X := by
  unfold cfrob
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem cnsq_smul (z : ℂ) (x : n → ℂ) : cnsq (z • x) = ‖z‖ ^ 2 * cnsq x := by
  unfold cnsq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem cfrob_smul (z : ℂ) (X : Matrix m n ℂ) : cfrob (z • X) = ‖z‖ ^ 2 * cfrob X := by
  unfold cfrob
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem norm_dot_sq_le (x y : n → ℂ) : ‖star x ⬝ᵥ y‖ ^ 2 ≤ cnsq x * cnsq y := by
  have h := norm_sum_mul_sq_le (fun a => star (x a)) y
  simpa [cnsq, dotProduct, norm_star] using h

theorem cnsq_mulVec_le_cfrob (X : Matrix m n ℂ) (x : n → ℂ) :
    cnsq (X *ᵥ x) ≤ cfrob X * cnsq x := by
  calc cnsq (X *ᵥ x) = ∑ a, ‖∑ b, X a b * x b‖ ^ 2 := rfl
    _ ≤ ∑ a, cnsq (X a) * cnsq x := Finset.sum_le_sum fun a _ => norm_sum_mul_sq_le (X a) x
    _ = cfrob X * cnsq x := by
      unfold cfrob cnsq
      rw [Finset.sum_mul]

theorem cnsq_mulVec_sq_le (X : Matrix m n ℂ) (x : n → ℂ) :
    cnsq (X *ᵥ x) ^ 2 ≤ cnsq x * cnsq ((Xᴴ * X) *ᵥ x) := by
  -- the real number cnsq (X x) is the real part of the complex number z = xᴴ (XᴴX) x
  have hz : ((cnsq (X *ᵥ x) : ℝ) : ℂ) = star x ⬝ᵥ ((Xᴴ * X) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    unfold cnsq dotProduct
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hre : cnsq (X *ᵥ x) ≤ ‖star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)‖ := by
    have h1 := Complex.re_le_norm (star x ⬝ᵥ ((Xᴴ * X) *ᵥ x))
    have h2 : (star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)).re = cnsq (X *ᵥ x) := by
      have h3 := congrArg Complex.re hz
      simpa using h3.symm
    rw [h2] at h1
    exact h1
  have hsq : cnsq (X *ᵥ x) ^ 2 ≤ ‖star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)‖ ^ 2 :=
    pow_le_pow_left₀ (cnsq_nonneg _) hre 2
  exact hsq.trans (norm_dot_sq_le x ((Xᴴ * X) *ᵥ x))

end GwExponent.Algebra
