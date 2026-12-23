-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtConst`: the pointwise error is bounded by the absolute constant `E₀`

Source: THEOREM.md sect. 2 ("O((T + B^{-1}) [(1+T) B^{-2} + B^{-3}]) ‖K‖_F ... uniformly bounded on the fixed box").

Statements (`0 ≤ L`, `0 ≤ T`, `1 ≤ B`, `4 L (1+T)² ≤ B`):
* `yt_delta_le`: `(1 + T) δ ≤ δ₀` where `δ = ytDelta L T B`, `δ₀ = π (m₂ + m₃)/2`;
* `yt_const`: if moreover `n ≤ B T + 1` then `B⁻¹ (2δ + δ²) n ≤ E₀ = 2δ₀ + δ₀²`.

Plan.
* `yt_delta_le`: unfold `ytDelta`, `ytDelta0`. With `x = L (1+T)²`, `0 ≤ x ≤ B/4`:
  `2π L (1+T)² m₂ / B² = 2π m₂ x / B² ≤ 2π m₂ / (4B) ≤ π m₂ / 2` and
  `2π L (1+T) m₃ / B³ ≤ 2π m₃ x / B³ ≤ 2π m₃ / (4 B²) ≤ π m₃ / 2` (`L(1+T) ≤ L(1+T)²` since `1 ≤ 1+T`).
  Use `ytMom_nonneg`, `div_le_div_iff₀`, `Real.pi_pos`, and `nlinarith`/`gcongr`; set `B ≥ 1` facts `1 ≤ B²`,
  `1 ≤ B³` (`one_le_pow₀`).
* `yt_const`: `0 ≤ δ` (`ytDelta_nonneg`), `δ ≤ (1+T) δ ≤ δ₀`. `B⁻¹ n ≤ T + B⁻¹ ≤ 1 + T`
  (`hn`, `inv_le_one_of_one_le₀`). Then `B⁻¹ (2δ + δ²) n ≤ (1+T)(2δ + δ²) = 2 (1+T)δ + ((1+T)δ) δ ≤ 2δ₀ + δ₀ δ₀`;
  `mul_le_mul`, `nlinarith`; unfold `ytE0`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Two elementary bounds used for `yt_delta_le`: with `x = L (1 + T)² ≤ B / 4` and `B ≥ 1`,
the quadratic and cubic parts of `(1 + T) δ` are each at most half of `π m_k`. -/
private theorem yt_delta_le_aux {L T B m₂ m₃ : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hB1 : 1 ≤ B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hm2 : 0 ≤ m₂) (hm3 : 0 ≤ m₃) :
    2 * Real.pi * m₂ * (L * (1 + T) ^ 2) / B ^ 2 + 2 * Real.pi * m₃ * (L * (1 + T)) / B ^ 3
      ≤ Real.pi * (m₂ + m₃) / 2 := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hT1 : (1 : ℝ) ≤ 1 + T := by linarith
  have hx4 : L * (1 + T) ^ 2 ≤ B / 4 := by linarith
  have hLT : L * (1 + T) ≤ L * (1 + T) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hL (by linarith : (0 : ℝ) ≤ 1 + T)) hT]
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hB3 : B ≤ B ^ 3 := by nlinarith
  have hpi := Real.pi_pos
  have t1 : 2 * Real.pi * m₂ * (L * (1 + T) ^ 2) / B ^ 2 ≤ Real.pi * m₂ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * Real.pi * m₂ * (L * (1 + T) ^ 2) ≤ 2 * Real.pi * m₂ * (B / 4) :=
      mul_le_mul_of_nonneg_left hx4 (by positivity)
    have h2 : 0 ≤ Real.pi * m₂ * (B ^ 2 - B) :=
      mul_nonneg (mul_nonneg hpi.le hm2) (by linarith)
    nlinarith
  have t2 : 2 * Real.pi * m₃ * (L * (1 + T)) / B ^ 3 ≤ Real.pi * m₃ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * Real.pi * m₃ * (L * (1 + T)) ≤ 2 * Real.pi * m₃ * (B / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 0 ≤ Real.pi * m₃ * (B ^ 3 - B) :=
      mul_nonneg (mul_nonneg hpi.le hm3) (by linarith)
    nlinarith
  linarith

theorem yt_delta_le {L T B : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hB1 : 1 ≤ B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) : (1 + T) * ytDelta L T B ≤ ytDelta0 := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hm2 : 0 ≤ ytMom 2 := ytMom_nonneg 2
  have hm3 : 0 ≤ ytMom 3 := ytMom_nonneg 3
  have e : (1 + T) * ytDelta L T B =
      2 * Real.pi * ytMom 2 * (L * (1 + T) ^ 2) / B ^ 2
        + 2 * Real.pi * ytMom 3 * (L * (1 + T)) / B ^ 3 := by
    unfold ytDelta
    field_simp
  rw [e]
  unfold ytDelta0
  exact yt_delta_le_aux hL hT hB1 hB4 hm2 hm3

theorem yt_const {n : ℕ} {L T B : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hB1 : 1 ≤ B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hn : (n : ℝ) ≤ B * T + 1) :
    B⁻¹ * (2 * ytDelta L T B + ytDelta L T B ^ 2) * n ≤ ytE0 := by
  have hB0 : (0 : ℝ) < B := by linarith
  have hδ0 : 0 ≤ ytDelta L T B := ytDelta_nonneg hL hT hB0.le
  have hdl : (1 + T) * ytDelta L T B ≤ ytDelta0 := yt_delta_le hL hT hB1 hB4
  have hδ_le : ytDelta L T B ≤ ytDelta0 := by nlinarith
  have hq : B⁻¹ * (n : ℝ) ≤ 1 + T := by
    have h1 : B⁻¹ * (n : ℝ) ≤ B⁻¹ * (B * T + 1) :=
      mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hB0.le)
    have h2 : B⁻¹ * (B * T + 1) = T + B⁻¹ := by
      field_simp
    have h3 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    linarith
  have h4 : B⁻¹ * (2 * ytDelta L T B + ytDelta L T B ^ 2) * n
      = (2 * ytDelta L T B + ytDelta L T B ^ 2) * (B⁻¹ * n) := by ring
  rw [h4]
  have h5 : (2 * ytDelta L T B + ytDelta L T B ^ 2) * (B⁻¹ * n)
      ≤ (2 * ytDelta L T B + ytDelta L T B ^ 2) * (1 + T) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have h7 : ytDelta L T B * ((1 + T) * ytDelta L T B) ≤ ytDelta0 * ytDelta0 :=
    mul_le_mul hδ_le hdl (by positivity) ytDelta0_nonneg
  have h6 : (2 * ytDelta L T B + ytDelta L T B ^ 2) * (1 + T)
      = 2 * ((1 + T) * ytDelta L T B) + ytDelta L T B * ((1 + T) * ytDelta L T B) := by
    ring
  have h8 : ytE0 = 2 * ytDelta0 + ytDelta0 * ytDelta0 := by
    unfold ytE0
    ring
  linarith

end GwExponent.Algebra
