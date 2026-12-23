-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdWbasic

/-!
# Part Yd, package YdWlocInt: `∫_{-2}^{2} ydLoc² ≤ 2·10⁶`

Statements:
* `yd_loc_sq_le`: `ydLoc c ² ≤ 85296 + 82944/√|c| + 82944/√|c - 1/32|` (all `c`);
* `yd_loc_int`: `∫_{[-2,2]} ofReal (ydLoc c)² dc ≤ 2·10⁶`.
Source: none (the local part of `‖W‖_{L²}` via the pointwise log bound; the true value of `∫_{-1}^{1} W²` is about
`858`, architect numerics; the constant here is generous).

Proof plan (`L₁ = log(1 + 8/|c|)`, `L₂ = log(1 + 8/|c - 1/32|)`).
* `yd_loc_sq_le`: `(100 + 24 L₁ + 24 L₂)² ≤ 3 (100² + 24² L₁² + 24² L₂²)` (`nlinarith [sq_nonneg (L₁ - L₂), ...]`
  or `add_sq_le_sq_add_sq`-type); `yd_log_sq_le (8/|c|)`: `L₁² ≤ 16 (1 + √(8/|c|))` and
  `√(8/|c|) = √8 · (1/√|c|) ≤ 3/√|c|` (`Real.sqrt_div'`, `Real.sqrt_le_sqrt`, `√8 ≤ 3`; for `c = 0` both sides of
  `√(8/|c|) = √8 / √|c|` are `0`), likewise `L₂`. Constants: `3·10⁴ + 2·3·576·16 = 85296`, `3·576·16·3 = 82944`.
* `yd_loc_int`: `ofReal x ^ 2 = ofReal (x ^ 2)` (`ENNReal.ofReal_pow`, `ydLoc c ≥ 0`); `lintegral_mono` with
  `yd_loc_sq_le`, `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`; `lintegral_add_left`, `lintegral_const_mul'`;
  `∫_{[-2,2]} 1 = 4` (`Real.volume_Icc`), `∫_{[-2,2]} 1/√|c| ≤ 4√2 ≤ 6` (`yd_inv_sqrt_sym 0 2`, `|c - 0| = |c|`),
  `∫_{[-2,2]} 1/√|c - 1/32| ≤ 4√3 ≤ 7` (`Icc (-2) 2 ⊆ Icc (1/32 - 3) (1/32 + 3)`, `yd_inv_sqrt_sym (1/32) 3`).
  Total `≤ 4·85296 + 6·82944 + 7·82944 = 1419456 ≤ 2·10⁶`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- `log(1 + 8/|x|)² ≤ 16 (1 + 3/√|x|)` (also at `x = 0`, where both logs vanish). -/
private lemma yd_log_term_sq_le (x : ℝ) :
    Real.log (1 + 8 / |x|) ^ 2 ≤ 16 * (1 + 3 * (1 / Real.sqrt |x|)) := by
  have h := yd_log_sq_le (8 / |x|) (by positivity)
  have hs : Real.sqrt (8 / |x|) ≤ 3 * (1 / Real.sqrt |x|) := by
    rw [Real.sqrt_div' _ (abs_nonneg x)]
    have h8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have : (0 : ℝ) ≤ 1 / Real.sqrt |x| := by positivity
    calc Real.sqrt 8 / Real.sqrt |x| = Real.sqrt 8 * (1 / Real.sqrt |x|) := by ring
      _ ≤ 3 * (1 / Real.sqrt |x|) := by gcongr
  linarith

/-- Pointwise: `ydLoc c ² ≤ 85296 + 82944/√|c| + 82944/√|c - 1/32|`. -/
theorem yd_loc_sq_le (c : ℝ) :
    ydLoc c ^ 2 ≤ 85296 + 82944 * (1 / Real.sqrt |c|) + 82944 * (1 / Real.sqrt |c - 1 / 32|) := by
  have h1 := yd_log_term_sq_le c
  have h2 := yd_log_term_sq_le (c - 1 / 32)
  unfold ydLoc
  set a := Real.log (1 + 8 / |c|)
  set b := Real.log (1 + 8 / |c - 1 / 32|)
  set p := 1 / Real.sqrt |c|
  set q := 1 / Real.sqrt |c - 1 / 32|
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 100 / 24), sq_nonneg (b - 100 / 24)]

/-- `ydLoc c ≥ 0`. -/
private lemma yd_loc_nonneg (c : ℝ) : 0 ≤ ydLoc c := by
  unfold ydLoc
  have h1 : 0 ≤ Real.log (1 + 8 / |c|) := Real.log_nonneg (by have : 0 ≤ 8 / |c| := by positivity
                                                              linarith)
  have h2 : 0 ≤ Real.log (1 + 8 / |c - 1 / 32|) :=
    Real.log_nonneg (by have : 0 ≤ 8 / |c - 1 / 32| := by positivity
                        linarith)
  linarith

/-- `∫_{[-2,2]} ydLoc² ≤ 2·10⁶`. -/
theorem yd_loc_int :
    ∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (ydLoc c) ^ 2 ≤ ENNReal.ofReal (2 * 10 ^ 6) := by
  have hp : Measurable fun c : ℝ => ENNReal.ofReal (1 / Real.sqrt |c|) := by fun_prop
  have hq : Measurable fun c : ℝ => ENNReal.ofReal (1 / Real.sqrt |c - 1 / 32|) := by fun_prop
  have hpt : ∀ c : ℝ, ENNReal.ofReal (ydLoc c) ^ 2 ≤
      ENNReal.ofReal 85296 + ENNReal.ofReal 82944 * ENNReal.ofReal (1 / Real.sqrt |c|) +
        ENNReal.ofReal 82944 * ENNReal.ofReal (1 / Real.sqrt |c - 1 / 32|) := by
    intro c
    rw [← ENNReal.ofReal_pow (yd_loc_nonneg c), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (yd_loc_sq_le c)
  have hA : ∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (1 / Real.sqrt |c|) ≤ ENNReal.ofReal 6 := by
    have h := yd_inv_sqrt_sym 0 2 (by norm_num)
    simp only [sub_zero, zero_sub, zero_add] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hB : ∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (1 / Real.sqrt |c - 1 / 32|) ≤
      ENNReal.ofReal 7 := by
    have h := yd_inv_sqrt_sym (1 / 32) 3 (by norm_num)
    have hsub : Icc (-2 : ℝ) 2 ⊆ Icc (1 / 32 - 3) (1 / 32 + 3) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine (lintegral_mono_set hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  calc ∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (ydLoc c) ^ 2
      ≤ ∫⁻ c in Icc (-2 : ℝ) 2, (ENNReal.ofReal 85296 +
          ENNReal.ofReal 82944 * ENNReal.ofReal (1 / Real.sqrt |c|) +
          ENNReal.ofReal 82944 * ENNReal.ofReal (1 / Real.sqrt |c - 1 / 32|)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal 85296 * 4 + ENNReal.ofReal 82944 *
          (∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (1 / Real.sqrt |c|)) +
        ENNReal.ofReal 82944 * (∫⁻ c in Icc (-2 : ℝ) 2, ENNReal.ofReal (1 / Real.sqrt |c - 1 / 32|)) := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_const_mul _ hp, lintegral_const_mul _ hq, lintegral_const]
        simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
        norm_num
    _ ≤ ENNReal.ofReal 85296 * 4 + ENNReal.ofReal 82944 * ENNReal.ofReal 6 +
        ENNReal.ofReal 82944 * ENNReal.ofReal 7 := by gcongr
    _ = ENNReal.ofReal (85296 * 4 + 82944 * 6 + 82944 * 7) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal (2 * 10 ^ 6) := ENNReal.ofReal_le_ofReal (by norm_num)

end GwExponent.Algebra
