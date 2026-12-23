-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkAttain
import GwExponent.Algebra.SpkFrob

/-!
# Spectral norm against Frobenius norms of Hermitian powers (package `SpkHerm`)

`‖X‖¹⁶ ≤ ‖(XᴴX)⁴‖_F²` and `‖X‖¹⁶ ≤ ‖(XXᴴ)⁴‖_F²` (here `‖·‖_F²` is `cfrob`). With these,
`‖dil X ^ 8‖_F² = ‖(XXᴴ)⁴‖_F² + ‖(XᴴX)⁴‖_F² ≥ 2 ‖X‖¹⁶` (SPIKE.md Thm 1 step 1, which uses singular values;
this proof avoids the spectral theorem).

Source: SPIKE.md sect. 2.1, proof of Theorem 1, step 1.

Proof plan (`specNorm_pow16_le`).
1. `exists_specNorm_attained X`: `x` with `u := cnsq x ≤ 1` and `‖X‖² ≤ a := cnsq (X *ᵥ x)`.
2. `P := Xᴴ * X`. `Pᴴ = P` (`Matrix.conjTranspose_mul`, `Matrix.conjTranspose_conjTranspose`), hence
   `Pᴴ * P = P ^ 2`, `(P ^ 2)ᴴ = P ^ 2` (`Matrix.conjTranspose_pow`), `(P^2)ᴴ * P^2 = P ^ 4` (`pow_add`/`ring_nf`
   on `Monoid` powers, or `sq`, `pow_succ`, `mul_assoc`).
3. `cnsq_mulVec_sq_le` three times: `a² ≤ u p₁`, `p₁² ≤ u p₂`, `p₂² ≤ u p₄` with `p₁ = cnsq (P *ᵥ x)`,
   `p₂ = cnsq (P^2 *ᵥ x)`, `p₄ = cnsq (P^4 *ᵥ x)`; and `p₄ ≤ cfrob (P ^ 4) * u` (`cnsq_mulVec_le_cfrob`).
   All of `a, u, p₁, p₂, p₄` are `≥ 0` (`cnsq_nonneg`), `u ≤ 1`, so `a² ≤ p₁`, `p₁² ≤ p₂`, `p₂² ≤ p₄ ≤ cfrob (P^4)`.
4. `‖X‖¹⁶ = (‖X‖²)⁸ ≤ a⁸ = (a²)⁴ ≤ p₁⁴ = (p₁²)² ≤ p₂² ≤ cfrob (P^4)` (`pow_le_pow_left₀` with
   `specNorm_nonneg`; `pow_mul`).
`specNorm_pow16_le'`: apply the first to `Xᴴ`, `specNorm_conjTranspose`, `Matrix.conjTranspose_conjTranspose`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- One squaring step for a Hermitian matrix `A`: `|A x|⁴ ≤ |x|² |A² x|²`. -/
private lemma herm_sq_step {k : Type*} [Fintype k] (A : Matrix k k ℂ) (hA : Aᴴ = A) (x : k → ℂ) :
    cnsq (A *ᵥ x) ^ 2 ≤ cnsq x * cnsq ((A * A) *ᵥ x) := by
  have h := cnsq_mulVec_sq_le A x
  rw [hA] at h
  exact h

/-- The square of a Hermitian matrix is Hermitian. -/
private lemma herm_mul_self_herm {k : Type*} [Fintype k] (A : Matrix k k ℂ) (hA : Aᴴ = A) :
    (A * A)ᴴ = A * A := by
  rw [Matrix.conjTranspose_mul, hA]

/-- Numeric core of the chain `s¹⁶ ≤ a⁸ ≤ p₁⁴ ≤ p₂² ≤ F` with `u ≤ 1` absorbed at each step.
The nonnegativity of `s` is not needed since `s¹⁶ = (s²)⁸`. -/
private lemma numeric_chain_pow16 {s a u p1 p2 p4 F : ℝ} (hu1 : u ≤ 1) (hp1 : 0 ≤ p1)
    (hp2 : 0 ≤ p2) (hp4 : 0 ≤ p4) (hF : 0 ≤ F) (ha : s ^ 2 ≤ a)
    (h1 : a ^ 2 ≤ u * p1) (h2 : p1 ^ 2 ≤ u * p2) (h3 : p2 ^ 2 ≤ u * p4) (h4 : p4 ≤ F * u) :
    s ^ 16 ≤ F := by
  have hp1' : a ^ 2 ≤ p1 := le_trans h1 (by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hp1])
  have hp2' : p1 ^ 2 ≤ p2 := le_trans h2 (by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hp2])
  have hF' : p2 ^ 2 ≤ F := by
    have e1 : u * p4 ≤ p4 := by nlinarith [mul_nonneg (sub_nonneg.2 hu1) hp4]
    have e2 : F * u ≤ F := by nlinarith [mul_nonneg hF (sub_nonneg.2 hu1)]
    linarith
  calc s ^ 16 = (s ^ 2) ^ 8 := by ring
    _ ≤ a ^ 8 := pow_le_pow_left₀ (sq_nonneg s) ha 8
    _ = (a ^ 2) ^ 4 := by ring
    _ ≤ p1 ^ 4 := pow_le_pow_left₀ (sq_nonneg a) hp1' 4
    _ = (p1 ^ 2) ^ 2 := by ring
    _ ≤ p2 ^ 2 := pow_le_pow_left₀ (sq_nonneg p1) hp2' 2
    _ ≤ F := hF'

theorem specNorm_pow16_le (X : Matrix m n ℂ) : specNorm X ^ 16 ≤ cfrob ((Xᴴ * X) ^ 4) := by
  obtain ⟨x, hu, ha⟩ := exists_specNorm_attained X
  have hP : (Xᴴ * X)ᴴ = Xᴴ * X := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hY : (Xᴴ * X) * (Xᴴ * X) * ((Xᴴ * X) * (Xᴴ * X)) = (Xᴴ * X) ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
  have h2 := herm_sq_step (Xᴴ * X) hP x
  have h3 := herm_sq_step ((Xᴴ * X) * (Xᴴ * X)) (herm_mul_self_herm _ hP) x
  rw [hY] at h3
  exact numeric_chain_pow16 hu (cnsq_nonneg _) (cnsq_nonneg _) (cnsq_nonneg _)
    (cfrob_nonneg _) ha (cnsq_mulVec_sq_le X x) h2 h3
    (cnsq_mulVec_le_cfrob ((Xᴴ * X) ^ 4) x)

theorem specNorm_pow16_le' (X : Matrix m n ℂ) : specNorm X ^ 16 ≤ cfrob ((X * Xᴴ) ^ 4) := by
  have h := specNorm_pow16_le Xᴴ
  rw [specNorm_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

end GwExponent.Algebra
