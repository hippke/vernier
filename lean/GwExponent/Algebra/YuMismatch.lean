-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuMismatch`: phase mismatch between a source and a nearby grid point

Source: THEOREM.md sect. 8 ("grid ... at widths 1/T, 1/T², 1/T³"), made explicit with spacings `1/(6 T^k)`.
For `|τ| ≤ T/2` and `|Δₖ| ≤ 1/(6 T^k)`:
`|Δ₁ τ + Δ₂ τ²/2 + Δ₃ τ³/6| ≤ 1/12 + 1/48 + 1/288 = 31/288`, and `2π · 31/288 ≤ 8 · 31/288 < 1`.

Statement.
* `yu_phase_mismatch`.

Proof plan.
* `unfold dot3 cubicp yuStep`. Bounds `|Δ₁ τ| ≤ (1/(6T))(T/2) = 1/12`, `|Δ₂ τ²/2| ≤ (1/(6T²))(T²/8) = 1/48`,
  `|Δ₃ τ³/6| ≤ (1/(6T³))(T³/48) = 1/288` (`abs_mul`, `abs_pow`, `pow_le_pow_left₀ (abs_nonneg τ) hτ`,
  `mul_le_mul`, `field_simp`); `abs_add_three` (or `abs_add` twice); `abs_mul`, `abs_of_pos Real.pi_pos`,
  `Real.pi_le_four`; `nlinarith`/`linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem yu_phase_mismatch {T τ : ℝ} (hT : 0 < T) (hτ : |τ| ≤ T / 2) (Δ : ℝ × ℝ × ℝ)
    (h1 : |Δ.1| ≤ yuStep T 1) (h2 : |Δ.2.1| ≤ yuStep T 2) (h3 : |Δ.2.2| ≤ yuStep T 3) :
    |2 * Real.pi * dot3 Δ (cubicp τ)| ≤ 1 := by
  obtain ⟨Δ₁, Δ₂, Δ₃⟩ := Δ
  have hs1 : |Δ₁| ≤ 1 / (6 * T) := by
    have h := h1; unfold yuStep at h; rwa [pow_one] at h
  have hs2 : |Δ₂| ≤ 1 / (6 * T ^ 2) := h2
  have hs3 : |Δ₃| ≤ 1 / (6 * T ^ 3) := h3
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  -- the three phase terms
  have hA : |Δ₁ * τ| ≤ 1 / 12 := by
    rw [abs_mul]
    calc |Δ₁| * |τ| ≤ (1 / (6 * T)) * (T / 2) :=
          mul_le_mul hs1 hτ hτ0 (by positivity)
      _ = 1 / 12 := by field_simp; ring
  have hτ2 : |τ ^ 2 / 2| ≤ T ^ 2 / 8 := by
    rw [abs_div, abs_pow, abs_two]
    have : |τ| ^ 2 ≤ (T / 2) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
    linarith
  have hB : |Δ₂ * (τ ^ 2 / 2)| ≤ 1 / 48 := by
    rw [abs_mul]
    calc |Δ₂| * |τ ^ 2 / 2| ≤ (1 / (6 * T ^ 2)) * (T ^ 2 / 8) :=
          mul_le_mul hs2 hτ2 (abs_nonneg _) (by positivity)
      _ = 1 / 48 := by field_simp; ring
  have hτ3 : |τ ^ 3 / 6| ≤ T ^ 3 / 48 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have : |τ| ^ 3 ≤ (T / 2) ^ 3 := pow_le_pow_left₀ hτ0 hτ 3
    have h6 : |τ| ^ 3 / 6 ≤ (T / 2) ^ 3 / 6 := by linarith
    calc |τ| ^ 3 / 6 ≤ (T / 2) ^ 3 / 6 := h6
      _ = T ^ 3 / 48 := by ring
  have hC : |Δ₃ * (τ ^ 3 / 6)| ≤ 1 / 288 := by
    rw [abs_mul]
    calc |Δ₃| * |τ ^ 3 / 6| ≤ (1 / (6 * T ^ 3)) * (T ^ 3 / 48) :=
          mul_le_mul hs3 hτ3 (abs_nonneg _) (by positivity)
      _ = 1 / 288 := by field_simp; ring
  -- sum of the three terms
  have hsum : |Δ₁ * τ + Δ₂ * (τ ^ 2 / 2) + Δ₃ * (τ ^ 3 / 6)| ≤ 31 / 288 := by
    have := abs_add_three (Δ₁ * τ) (Δ₂ * (τ ^ 2 / 2)) (Δ₃ * (τ ^ 3 / 6))
    linarith
  -- the factor 2π
  have hpi : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
  show |2 * Real.pi * (Δ₁ * τ + Δ₂ * (τ ^ 2 / 2) + Δ₃ * (τ ^ 3 / 6))| ≤ 1
  rw [abs_mul, hpi]
  have hx := abs_nonneg (Δ₁ * τ + Δ₂ * (τ ^ 2 / 2) + Δ₃ * (τ ^ 3 / 6))
  have h8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
  calc 2 * Real.pi * |Δ₁ * τ + Δ₂ * (τ ^ 2 / 2) + Δ₃ * (τ ^ 3 / 6)|
      ≤ 8 * (31 / 288) := mul_le_mul h8 hsum (abs_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

end GwExponent.Algebra
