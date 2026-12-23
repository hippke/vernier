-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtMeasure`: measure-level helper inequalities

Source: none (bookkeeping for `YtTransfer`).

Statements.
* `yt_pow6_le`: `(x + y)⁶ ≤ 32 (x⁶ + y⁶)` in `ℝ≥0∞`.
* `yt_lintegral_le_box`: if `μ ≤ M · Lebesgue|box` then `∫⁻ f dμ ≤ M ∫⁻_box f`.
* `yt_arith`: the final constant: `M · 32 (I + (E₀ √F)⁶ · 8L³) ≤ ytCT M L · F³` when `I ≤ 32π² F³`.

Plan.
* `yt_pow6_le`: `ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 6) (by norm_num)` gives
  `(x + y) ^ (6:ℝ) ≤ 2 ^ (6 - 1 : ℝ) * (x ^ (6:ℝ) + y ^ (6:ℝ))`; convert with `ENNReal.rpow_natCast`
  (`(6:ℝ) = ((6:ℕ):ℝ)`) and `2 ^ (5:ℝ) = 32` (`norm_num`, `ENNReal.rpow_natCast`).
* `yt_lintegral_le_box`: `lintegral_mono' hμ le_rfl`, `lintegral_smul_measure`, `smul_eq_mul`.
* `yt_arith`: `ENNReal.ofReal_pow`, `(E₀ √F)⁶ = E₀⁶ F³` (`mul_pow`, `Real.sq_sqrt hF`, `pow_mul`),
  `← ENNReal.ofReal_mul`, `← ENNReal.ofReal_add` (all factors nonneg: `ytE0_nonneg`, `hL`, `hF`, `Real.pi_pos`),
  bound `I` with `hI` via `gcongr`, then compare `ofReal`s: `ENNReal.ofReal_le_ofReal` and `ring_nf` (equality
  `M * (32 * (32π² F³ + E₀⁶ F³ · 8 L³)) = ytCT M L * F³`, unfold `ytCT`). Remember `(32 : ℝ≥0∞) = ofReal 32`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Sixth-power convexity bound in `ℝ≥0∞`: `(x + y)⁶ ≤ 32 (x⁶ + y⁶)`, from the
real-exponent mean inequality with `p = 6`, where the constant is `2^(6-1) = 32`. -/
theorem yt_pow6_le (x y : ℝ≥0∞) : (x + y) ^ 6 ≤ 32 * (x ^ 6 + y ^ 6) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 6) (by norm_num)
  have e : ∀ z : ℝ≥0∞, z ^ (6 : ℝ) = z ^ (6 : ℕ) := fun z => by
    rw [← ENNReal.rpow_natCast]; norm_num
  have h2 : (2 : ℝ≥0∞) ^ ((6 : ℝ) - 1) = 32 := by
    rw [show ((6 : ℝ) - 1) = ((5 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
  simp only [e] at h
  rw [h2] at h
  exact h

/-- Restricting a measure dominated by `M · Lebesgue|box` to the box: the integral is at most
`M` times the integral over the box. -/
theorem yt_lintegral_le_box {M L : ℝ} (μ : Measure (ℝ × ℝ × ℝ))
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) (f : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal M * ∫⁻ x in ytBox L, f x := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂(ENNReal.ofReal M • volume.restrict (ytBox L)) :=
        lintegral_mono' hμ le_rfl
    _ = ENNReal.ofReal M * ∫⁻ x in ytBox L, f x := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- The final constant: `M · 32 (I + (E₀ √F)⁶ · 8 L³) ≤ CT(M, L) · F³` once `I ≤ 32 π² F³`. -/
theorem yt_arith {M L F : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hF : 0 ≤ F) (I : ℝ≥0∞)
    (hI : I ≤ ENNReal.ofReal (32 * Real.pi ^ 2) * ENNReal.ofReal F ^ 3) :
    ENNReal.ofReal M *
        (32 * (I + ENNReal.ofReal (ytE0 * Real.sqrt F) ^ 6 * ENNReal.ofReal (8 * L ^ 3))) ≤
      ENNReal.ofReal (ytCT M L) * ENNReal.ofReal (F ^ 3) := by
  have hE0 : 0 ≤ ytE0 := ytE0_nonneg
  have hpow : ENNReal.ofReal (ytE0 * Real.sqrt F) ^ 6 = ENNReal.ofReal (ytE0 ^ 6 * F ^ 3) := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, show Real.sqrt F ^ 6 = F ^ 3 by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hF]]
  have h32 : (32 : ℝ≥0∞) = ENNReal.ofReal 32 := by norm_num
  have e3 : ENNReal.ofReal (32 * Real.pi ^ 2) * ENNReal.ofReal F ^ 3 =
      ENNReal.ofReal (32 * Real.pi ^ 2 * F ^ 3) := by
    rw [← ENNReal.ofReal_pow hF, ← ENNReal.ofReal_mul (by positivity)]
  have e4 : ENNReal.ofReal (ytE0 ^ 6 * F ^ 3) * ENNReal.ofReal (8 * L ^ 3) =
      ENNReal.ofReal (ytE0 ^ 6 * F ^ 3 * (8 * L ^ 3)) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  have e5 : ENNReal.ofReal (32 * Real.pi ^ 2 * F ^ 3) + ENNReal.ofReal (ytE0 ^ 6 * F ^ 3 * (8 * L ^ 3)) =
      ENNReal.ofReal (32 * Real.pi ^ 2 * F ^ 3 + ytE0 ^ 6 * F ^ 3 * (8 * L ^ 3)) :=
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  calc ENNReal.ofReal M *
        (32 * (I + ENNReal.ofReal (ytE0 * Real.sqrt F) ^ 6 * ENNReal.ofReal (8 * L ^ 3)))
      ≤ ENNReal.ofReal M *
        (32 * (ENNReal.ofReal (32 * Real.pi ^ 2) * ENNReal.ofReal F ^ 3 +
          ENNReal.ofReal (ytE0 * Real.sqrt F) ^ 6 * ENNReal.ofReal (8 * L ^ 3))) := by
        gcongr
    _ = ENNReal.ofReal M * (ENNReal.ofReal 32 *
          ENNReal.ofReal (32 * Real.pi ^ 2 * F ^ 3 + ytE0 ^ 6 * F ^ 3 * (8 * L ^ 3))) := by
        rw [hpow, e3, e4, e5, ← h32]
    _ = ENNReal.ofReal (M * (32 * (32 * Real.pi ^ 2 * F ^ 3 + ytE0 ^ 6 * F ^ 3 * (8 * L ^ 3)))) := by
        rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal (ytCT M L) * ENNReal.ofReal (F ^ 3) := by
        rw [← ENNReal.ofReal_mul (ytCT_nonneg hM hL)]
        congr 1
        unfold ytCT
        ring

end GwExponent.Algebra
