-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: Hadamard's inequality for 3×3 PSD matrices

## Proof plan
`A ⪰ 0` gives `A_ii ≥ 0` (`Matrix.PosSemidef.diag_nonneg`), the 2×2 principal minors `A_ii A_jj - A_ij² ≥ 0`
(test vectors `x = A_jj e_i - A_ij e_j`), `det A ≥ 0`. With `Matrix.det_fin_three` and symmetry (`A.IsHermitian`):
if `A₀₀ = 0` then row 0 vanishes (`A₀₁² ≤ A₀₀ A₁₁`), so `det = 0`; otherwise the Schur complement identity
`A₀₀ det A = A₀₀ · det(A') · … `: `A₀₀ · det A = det [[A₀₀A₁₁ - A₀₁², A₀₀A₁₂ - A₀₁A₀₂],[·, A₀₀A₂₂ - A₀₂²]]` (a polynomial
identity, `ring`) and the 2×2 bound `det ≤ product of diagonals` gives `A₀₀ det A ≤ (A₀₀A₁₁ - A₀₁²)(A₀₀A₂₂ - A₀₂²) ≤
A₀₀² A₁₁ A₂₂`; divide by `A₀₀ > 0` (`nlinarith` with these facts).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_hadamard3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosSemidef) : A.det ≤ A 0 0 * A 1 1 * A 2 2 := by
  have hq : ∀ x : Fin 3 → ℝ, 0 ≤ x 0 * (A 0 0 * x 0 + A 0 1 * x 1 + A 0 2 * x 2)
      + x 1 * (A 1 0 * x 0 + A 1 1 * x 1 + A 1 2 * x 2)
      + x 2 * (A 2 0 * x 0 + A 2 1 * x 1 + A 2 2 * x 2) := by
    intro x
    have h := hA.dotProduct_mulVec_nonneg x
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using h
  have s01 : A 1 0 = A 0 1 := by simpa using hA.1.apply 0 1
  have s02 : A 2 0 = A 0 2 := by simpa using hA.1.apply 0 2
  have s12 : A 2 1 = A 1 2 := by simpa using hA.1.apply 1 2
  have h0 : 0 ≤ A 0 0 := hA.diag_nonneg
  have h1 : 0 ≤ A 1 1 := hA.diag_nonneg
  have h2 : 0 ≤ A 2 2 := hA.diag_nonneg
  have two : ∀ a d b : ℝ, (∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + d * t ^ 2) → 0 ≤ a → 0 ≤ d →
      b ^ 2 ≤ a * d := by
    intro a d b h ha hd
    rcases hd.eq_or_lt with hd0 | hd0
    · have := h (-b) (a + 1)
      rw [← hd0] at this
      have hb : b ^ 2 * (a + 2) ≤ 0 := by nlinarith [this]
      have : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) ha]
      rw [← hd0]; nlinarith [sq_nonneg b]
    · have := h d (-b)
      have : 0 ≤ d * (a * d - b ^ 2) := by nlinarith [this]
      have := (mul_nonneg_iff_of_pos_left hd0).1 this
      linarith
  have m01 : A 0 1 ^ 2 ≤ A 0 0 * A 1 1 := by
    refine two _ _ _ (fun s t => ?_) h0 h1
    have := hq ![s, t, 0]
    simp only [s01, s02, s12] at this
    simp at this
    nlinarith [this]
  have m02 : A 0 2 ^ 2 ≤ A 0 0 * A 2 2 := by
    refine two _ _ _ (fun s t => ?_) h0 h2
    have := hq ![s, 0, t]
    simp only [s01, s02, s12] at this
    simp at this
    nlinarith [this]
  rw [Matrix.det_fin_three, s01, s02, s12]
  rcases h0.eq_or_lt with h | h
  · have hb : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 1)]
    have hc : A 0 2 = 0 := by nlinarith [sq_nonneg (A 0 2)]
    rw [← h, hb, hc]; simp
  · have hS : 0 ≤ A 0 0 * (A 0 0 * A 1 2 * A 1 2 + A 0 1 * A 0 1 * A 2 2
        - 2 * A 0 1 * A 0 2 * A 1 2 + A 0 2 * A 1 1 * A 0 2) := by
      nlinarith [sq_nonneg (A 0 0 * A 1 2 - A 0 1 * A 0 2),
        mul_nonneg (sq_nonneg (A 0 1)) (sub_nonneg.2 m02),
        mul_nonneg h0 (mul_nonneg (sq_nonneg (A 0 2)) h1)]
    have := (mul_nonneg_iff_of_pos_left h).1 hS
    nlinarith [this]

end GwPaper.Cr
