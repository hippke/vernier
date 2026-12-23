-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkHerm
import GwExponent.Algebra.SpkDilAlg
import GwExponent.Algebra.SpkDilNorm

/-!
# moment-8 step 1: `2 ‖X‖⁸ ≤ ‖dil X ^ 4‖_F²`

Statements.
* `specNorm_pow8_le`: `‖X‖⁸ ≤ ‖(XᴴX)²‖_F²`; `specNorm_pow8_le'`: `‖X‖⁸ ≤ ‖(XXᴴ)²‖_F²`.
* `dil_pow_four`: `dil X ^ 4 = fromBlocks ((XXᴴ)²) 0 0 ((XᴴX)²)`.
* `specNorm_pow8_le_dil`: `2 ‖X‖⁸ ≤ cfrob (dil X ^ 4)`.

Source: SHARED.md Lemma S_k proof (`‖M~^q‖_F² = 2 ∑ s_i^{2q} ≥ 2 ‖M‖^{2q}`) for `q = 4`; this is the step that makes
the sharp degree-2 version (`k = 2`, `q = 4`) possible. Template: `SpkHerm` (the `q = 8` case), one squaring step less.

Proof plan (about 80 lines).
* `specNorm_pow8_le`: copy the proof of `specNorm_pow16_le` (SpkHerm) and stop after `P²`: with the maximiser `x`
  (`exists_specNorm_attained`), `a = cnsq (X *ᵥ x) ≥ ‖X‖²`, `u = cnsq x ≤ 1`, `P = XᴴX`;
  `a² ≤ u p₁` and `p₁² ≤ u p₂` (`cnsq_mulVec_sq_le`, with `Pᴴ = P`, `PᴴP = P²`), `p₂ ≤ cfrob (P²) u`
  (`cnsq_mulVec_le_cfrob`); then `‖X‖⁸ ≤ a⁴ ≤ p₁² ≤ p₂ ≤ cfrob (P²)`. (`SpkHerm`'s helpers are private: restate the
  one-step lemma `|Ax|⁴ ≤ |x|² |A²x|²` locally, or use `cnsq_mulVec_sq_le` from `SpkFrob` directly as SpkHerm does.)
* `specNorm_pow8_le'`: apply to `Xᴴ`; `specNorm_conjTranspose`, `conjTranspose_conjTranspose`.
* `dil_pow_four`: `pow_succ`/`sq`, `dil_mul_self`, `Matrix.fromBlocks_multiply`, `zero_mul`, `mul_zero`, `add_zero`
  (as `dil_pow_eight` in SpkDilAlg).
* `specNorm_pow8_le_dil`: `dil_pow_four`, `cfrob_fromBlocks_diag` (SpkDilNorm), the two bounds, `linarith`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- One squaring step for a Hermitian matrix `A`: `|A x|⁴ ≤ |x|² |A² x|²`. -/
private lemma shd8_herm_sq_step {k : Type*} [Fintype k] (A : Matrix k k ℂ) (hA : Aᴴ = A) (x : k → ℂ) :
    cnsq (A *ᵥ x) ^ 2 ≤ cnsq x * cnsq ((A * A) *ᵥ x) := by
  have h := cnsq_mulVec_sq_le A x
  rw [hA] at h
  exact h

/-- Numeric core of the chain `s⁸ ≤ a⁴ ≤ p₁² ≤ F` with `u ≤ 1` absorbed at each step. -/
private lemma shd8_numeric_chain {s a u p1 p2 F : ℝ} (hu1 : u ≤ 1) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hF : 0 ≤ F) (ha : s ^ 2 ≤ a) (h1 : a ^ 2 ≤ u * p1) (h2 : p1 ^ 2 ≤ u * p2) (h3 : p2 ≤ F * u) :
    s ^ 8 ≤ F := by
  have hp1' : a ^ 2 ≤ p1 := le_trans h1 (by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hp1])
  have hF' : p1 ^ 2 ≤ F := by
    have e1 : u * p2 ≤ p2 := by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hp2]
    have e2 : F * u ≤ F := by nlinarith [mul_nonneg hF (sub_nonneg.2 hu1)]
    linarith
  calc s ^ 8 = (s ^ 2) ^ 4 := by ring
    _ ≤ a ^ 4 := pow_le_pow_left₀ (sq_nonneg s) ha 4
    _ = (a ^ 2) ^ 2 := by ring
    _ ≤ p1 ^ 2 := pow_le_pow_left₀ (sq_nonneg a) hp1' 2
    _ ≤ F := hF'

/-- `‖X‖⁸ ≤ ‖(XᴴX)²‖_F²`: the spectral norm of `X` against the Frobenius norm of the square of `XᴴX`. -/
theorem specNorm_pow8_le (X : Matrix m n ℂ) : specNorm X ^ 8 ≤ cfrob ((Xᴴ * X) ^ 2) := by
  obtain ⟨x, hu, ha⟩ := exists_specNorm_attained X
  have hP : (Xᴴ * X)ᴴ = Xᴴ * X := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 := shd8_herm_sq_step (Xᴴ * X) hP x
  have hsq : cnsq (((Xᴴ * X) * (Xᴴ * X)) *ᵥ x) = cnsq (((Xᴴ * X) ^ 2) *ᵥ x) := by
    rw [sq]
  rw [hsq] at h2
  exact shd8_numeric_chain hu (cnsq_nonneg _) (cnsq_nonneg _) (cfrob_nonneg _) ha
    (cnsq_mulVec_sq_le X x) h2 (cnsq_mulVec_le_cfrob ((Xᴴ * X) ^ 2) x)

/-- `‖X‖⁸ ≤ ‖(XXᴴ)²‖_F²`: the same bound for `XXᴴ`, by applying `specNorm_pow8_le` to `Xᴴ`. -/
theorem specNorm_pow8_le' (X : Matrix m n ℂ) : specNorm X ^ 8 ≤ cfrob ((X * Xᴴ) ^ 2) := by
  have h := specNorm_pow8_le Xᴴ
  rw [specNorm_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- The fourth power of the Hermitian dilation is block diagonal: `dil X ^ 4 = diag((XXᴴ)², (XᴴX)²)`. -/
theorem dil_pow_four (X : Matrix m n ℂ) :
    dil X ^ 4 = Matrix.fromBlocks ((X * Xᴴ) ^ 2) 0 0 ((Xᴴ * X) ^ 2) := by
  have h2 : dil X ^ 2 = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [sq, dil_mul_self]
  rw [show dil X ^ 4 = (dil X ^ 2) ^ 2 by rw [← pow_mul], h2, Matrix.fromBlocks_diagonal_pow]

/-- `2 ‖X‖⁸ ≤ ‖dil X ^ 4‖_F²`: both diagonal blocks of `dil X ^ 4` dominate `‖X‖⁸`. -/
theorem specNorm_pow8_le_dil (X : Matrix m n ℂ) : 2 * specNorm X ^ 8 ≤ cfrob (dil X ^ 4) := by
  have h1 := specNorm_pow8_le' X
  have h2 := specNorm_pow8_le X
  rw [dil_pow_four, cfrob_fromBlocks_diag]
  linarith

end GwExponent.Algebra
