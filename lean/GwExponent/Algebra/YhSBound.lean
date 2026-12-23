-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: explicit form of the four-time map and the bound on `s`

Source: EXTENSION.md sect. C: "`s` is unchanged and `|s| ≤ T^{O(1)}` on the original bounded time domain"; brief, trap 3.
Explicit: on `[-T, T]⁴` with `|H| ≥ δ`, `0 < δ ≤ 1 ≤ T`: `|Y| ≤ T²`, `|Z| ≤ T³`, `|s| ≤ 3 T⁴ / δ⁴`.

* `yh_F4_eq`: `unfold yeF yeEps4 yeSgn cubicp yeH4`; `simp [Fin.sum_univ_four]`; `ext <;> simp <;> ring`.
* `yh_cube_abs`: `x ∈ yeCube 4 T ↔ ∀ i, |x i| ≤ T` (`yeCube`, `Set.mem_univ_pi`, `abs_le`).
* `yh_H4_le`: `|x₀ - x₁ + (x₂ - x₃)| ≤ 4T` (`abs_le`, `linarith` from the coordinate bounds).
* `yh_s_bound`: with `H = yeH4 x`, `Y`, `Z` from `yh_F4_eq`: `|Y| ≤ T²` (`x_i² ≤ T²` by `sq_le_sq'`/`abs_le_abs`,
  `nlinarith`), `|Z| ≤ T³` (`|x_i|³ ≤ T³`, `pow_le_pow_left`); `yeS = (Z - Y²/(2H))/H³`;
  `|yeS| ≤ (|Z| + Y²/(2|H|))/|H|³` (`abs_div`, `abs_sub`, `abs_pow`); `|H|³ ≥ δ³`, `Y²/(2|H|) ≤ T⁴/(2δ)`, `T³ ≤ T⁴/δ`
  (`div_le_div`, `pow_le_pow_left`), hence `≤ (3/2) T⁴/δ⁴ ≤ 3 T⁴/δ⁴` (`div_le_div_iff`, `nlinarith`/`gcongr`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Explicit coordinates of the four-time map: `yeF yeEps4 x = (H, Y, Z)` with `H = x₀ - x₁ + (x₂ - x₃)`,
`Y = (x₀² - x₁² + x₂² - x₃²)/2` and `Z = (x₀³ - x₁³ + x₂³ - x₃³)/6`. -/
theorem yh_F4_eq (x : Fin 4 → ℝ) :
    yeF yeEps4 x = (yeH4 x, (x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2,
      (x 0 ^ 3 - x 1 ^ 3 + x 2 ^ 3 - x 3 ^ 3) / 6) := by
  unfold yeF yeEps4 yeSgn GwExponent.cubicp yeH4
  simp [Fin.sum_univ_four]
  refine ⟨by ring, by ring, by ring⟩

/-- Membership in the cube `[-T, T]⁴` is the coordinatewise bound `|x i| ≤ T`. -/
theorem yh_cube_abs (T : ℝ) (x : Fin 4 → ℝ) : x ∈ yeCube 4 T ↔ ∀ i, |x i| ≤ T := by
  simp only [yeCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]

/-- On the cube, the lag satisfies `|H| ≤ 4T`. -/
theorem yh_H4_le (T : ℝ) (x : Fin 4 → ℝ) (hx : x ∈ yeCube 4 T) : |yeH4 x| ≤ 4 * T := by
  have h := (yh_cube_abs T x).mp hx
  obtain ⟨h0, h0'⟩ := abs_le.mp (h 0)
  obtain ⟨h1, h1'⟩ := abs_le.mp (h 1)
  obtain ⟨h2, h2'⟩ := abs_le.mp (h 2)
  obtain ⟨h3, h3'⟩ := abs_le.mp (h 3)
  rw [abs_le]
  unfold yeH4
  constructor <;> linarith

/-- Pure real inequality behind `yh_s_bound`: with `|Y| ≤ T²`, `|Z| ≤ T³`, `δ ≤ |H|`, the quantity
`(Z - Y²/(2H))/H³` is at most `3 T⁴/δ⁴` in absolute value. -/
theorem yh_real_bound (H Y Z T δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hH : δ ≤ |H|)
    (hY : |Y| ≤ T ^ 2) (hZ : |Z| ≤ T ^ 3) :
    |(Z - Y ^ 2 / (2 * H)) / H ^ 3| ≤ 3 * T ^ 4 / δ ^ 4 := by
  have hT0 : 0 < T := by linarith
  have hHpos : 0 < |H| := lt_of_lt_of_le hδ0 hH
  have hHne : H ≠ 0 := abs_pos.mp hHpos
  -- Y² ≤ T⁴
  have hY2 : Y ^ 2 ≤ T ^ 4 := by
    have h := mul_le_mul hY hY (abs_nonneg Y) (sq_nonneg T)
    nlinarith [abs_mul_abs_self Y]
  -- |Y²/(2H)| = Y²/(2|H|) ≤ T⁴/(2δ)
  have hYH : |Y ^ 2 / (2 * H)| ≤ T ^ 4 / (2 * δ) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg Y), abs_mul, abs_two]
    apply div_le_div₀ (by positivity) hY2 (by positivity) (by linarith)
  -- |Z - Y²/(2H)| ≤ T³ + T⁴/(2δ) ≤ 3 T⁴/(2δ)
  have hT4δ : T ^ 4 ≤ T ^ 4 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith [pow_pos hT0 4]
  have hT3 : T ^ 3 ≤ T ^ 4 := by nlinarith [pow_pos hT0 3]
  have hsplit : T ^ 4 / (2 * δ) = (T ^ 4 / δ) / 2 := by
    field_simp
  have hnum : |Z - Y ^ 2 / (2 * H)| ≤ 3 * (T ^ 4 / δ) / 2 := by
    have h1 := abs_sub Z (Y ^ 2 / (2 * H))
    have h2 := abs_le.mp (hZ)
    have h3 : |Z| ≤ T ^ 4 / δ := le_trans hZ (le_trans hT3 hT4δ)
    rw [hsplit] at hYH
    linarith
  -- |S| ≤ (3 T⁴/(2δ)) / |H|³ ≤ (3 T⁴/(2δ)) / δ³ = 3T⁴/(2δ⁴) ≤ 3T⁴/δ⁴
  have hden : δ ^ 3 ≤ |H| ^ 3 := by gcongr
  have hB : 0 ≤ 3 * (T ^ 4 / δ) / 2 := by
    have : 0 ≤ T ^ 4 / δ := div_nonneg (by positivity) hδ0.le
    linarith
  rw [abs_div, abs_pow]
  calc |Z - Y ^ 2 / (2 * H)| / |H| ^ 3
      ≤ (3 * (T ^ 4 / δ) / 2) / |H| ^ 3 := by
        apply div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (3 * (T ^ 4 / δ) / 2) / δ ^ 3 :=
        div_le_div_of_nonneg_left hB (pow_pos hδ0 3) hden
    _ = 3 * T ^ 4 / (2 * δ ^ 4) := by
        field_simp
    _ ≤ 3 * T ^ 4 / δ ^ 4 := by
        apply div_le_div_of_nonneg_left (by positivity) (pow_pos hδ0 4)
        linarith [pow_pos hδ0 4]

/-- On the cube with `|H| ≥ δ`, the scale-free variable `s` of the image satisfies `|s| ≤ 3 T⁴/δ⁴`. -/
theorem yh_s_bound (T δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (x : Fin 4 → ℝ) (hx : x ∈ yeCube 4 T)
    (hH : δ ≤ |yeH4 x|) : |yeS (yeF yeEps4 x)| ≤ 3 * T ^ 4 / δ ^ 4 := by
  have h := (yh_cube_abs T x).mp hx
  have hT0 : 0 < T := by linarith
  -- squares: 0 ≤ x i ^ 2 ≤ T²
  have hsq : ∀ i, x i ^ 2 ≤ T ^ 2 := fun i => sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  have hsq0 : ∀ i, 0 ≤ x i ^ 2 := fun i => sq_nonneg _
  -- cubes: |x i ^ 3| ≤ T³
  have hcub : ∀ i, |x i ^ 3| ≤ T ^ 3 := by
    intro i
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 3
  have hY : |(x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2| ≤ T ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq0 0, hsq0 1, hsq0 2, hsq0 3]
  have hZ : |(x 0 ^ 3 - x 1 ^ 3 + x 2 ^ 3 - x 3 ^ 3) / 6| ≤ T ^ 3 := by
    have hT3 : 0 ≤ T ^ 3 := pow_nonneg hT0.le 3
    have c0 := abs_le.mp (hcub 0)
    have c1 := abs_le.mp (hcub 1)
    have c2 := abs_le.mp (hcub 2)
    have c3 := abs_le.mp (hcub 3)
    rw [abs_le]
    constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  rw [yh_F4_eq]
  unfold yeS
  exact yh_real_bound (yeH4 x) _ _ T δ hδ0 hδ1 hT hH hY hZ

end GwExponent.Algebra
