-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs
import GwExponent.Algebra.YoSignMeanInt

/-!
# Yw: the half-normal distribution function `F = gSignMean` (package)

`F(z) = 2Φ(z) - 1 = gSignMean z = P(|Y| ≤ z)` for `Y ~ N(0,1)`, `z ≥ 0`: `F(0) = 0`, `F < 1`, continuous,
monotone, `F → 1`, and the density lower bound `F(b) - F(a) ≥ 2φ(L)(b - a)` for `0 ≤ a ≤ b ≤ L`,
`φ(L) = e^{-L²/2}/√(2π)`.

Proof plan. Use `yo_gSignMean_eq_integral` (`F c = ∫_{-c}^{c} φ` for `c ≥ 0`) and `yo_gSignMean_neg` (odd).
* `yw_F_zero`: integral over `[0,0]`. `yw_F_nonneg`: integrand `gaussianPDFReal_nonneg`.
* `yw_F_lt_one`: `F z = 2 (gaussianReal z 1)(Ioi 0) - 1` and `(gaussianReal z 1)(Iic 0) > 0`
  (Gaussian measure has positive density: `gaussianReal_apply_eq_integral` on `Iic 0` or
  `measure_pos_of_nonempty_interior` with `gaussianReal` absolutely continuous both ways), so
  `(Ioi 0) < 1` (`prob_compl_eq_one_sub`).
* `yw_F_continuous`: `F c = 2 (1 - cdf (gaussianReal c 1) 0) - 1 = 2 Φ(c) - 1` where
  `(gaussianReal c 1)(Ioi 0) = (gaussianReal 0 1)(Ioi (-c))` (`gaussianReal_map_add_const`); `cdf` of a measure
  without atoms is continuous (`ProbabilityTheory.cdf`, `StieltjesFunction`, `measure_singleton` = 0 for
  `gaussianReal 0 1` with `v ≠ 0`); or directly from the interval integral (`intervalIntegral.continuous_primitive`
  / `continuous_parametric`), using oddness for `c < 0`.
* `yw_F_mono`: `F c = 2 P(N(0,1) > -c) - 1`, `measure_mono` on `Ioi (-c) ⊆ Ioi (-c')`.
* `yw_F_tendsto`: `P(N(0,1) > -c) → 1` (`tendsto_measure_iUnion_atTop` over `Ioi (-n)`), or
  `cdf` tends to 1 (`ProbabilityTheory.tendsto_cdf_atTop`).
* `yw_F_lower`: `F b - F a = 2 ∫_a^b φ` (split `∫_{-b}^{b}` at `-a, a` and evenness of `φ`:
  `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_neg`), then
  `intervalIntegral.integral_mono_on` with `φ(t) ≥ φ(L)` for `0 ≤ t ≤ L` (`Real.exp_le_exp`, `t² ≤ L²`),
  `intervalIntegral.integral_const`.
* `yw_F_abs_prob`: `{y | |y| ≤ z} = Icc (-z) z`, `gaussianReal_apply_eq_integral`/`integral_Icc_eq_integral_Ioc`,
  `intervalIntegral.integral_of_le`, `yo_gSignMean_eq_integral`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- `P_c(Ioi 0) = P_0(Ioi (-c))`. -/
private lemma yw_F_shift (c : ℝ) :
    ((gaussianReal c 1) (Set.Ioi 0)).toReal = ((gaussianReal 0 1) (Set.Ioi (-c))).toReal := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 1) c
  rw [zero_add] at h
  rw [← h, Measure.map_apply (measurable_add_const c) measurableSet_Ioi]
  congr 3
  ext t; simp [neg_lt_iff_pos_add]

/-- `F c = 1 - 2 cdf(-c)`. -/
private lemma yw_F_cdf (c : ℝ) : gSignMean c = 1 - 2 * cdf (gaussianReal 0 1) (-c) := by
  unfold gSignMean
  rw [yw_F_shift, cdf_eq_real]
  have h := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := -c))
  rw [Set.compl_Iic] at h
  simp only [measureReal_def] at h ⊢
  rw [h]
  ring

private lemma yw_F_pdf (x : ℝ) : gaussianPDFReal 0 1 x = Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
  simp only [gaussianPDFReal]
  rw [NNReal.coe_one, mul_one, sub_zero, mul_one]
  exact (div_eq_inv_mul _ _).symm

private lemma yw_F_int (a b : ℝ) : IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
  (integrable_gaussianPDFReal 0 1).intervalIntegrable

private lemma yw_F_all (c : ℝ) : gSignMean c = ∫ t in (-c)..c, gaussianPDFReal 0 1 t := by
  rcases le_total 0 c with h | h
  · exact yo_gSignMean_eq_integral h
  · have := yo_gSignMean_eq_integral (c := -c) (by linarith)
    rw [yo_gSignMean_neg] at this
    rw [neg_neg] at this
    rw [intervalIntegral.integral_symm]
    linarith

theorem yw_F_zero : gSignMean 0 = 0 := by
  rw [yo_gSignMean_eq_integral le_rfl]
  simp

theorem yw_F_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gSignMean z := by
  rw [yo_gSignMean_eq_integral hz]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ => gaussianPDFReal_nonneg _ _ _

theorem yw_F_lt_one (z : ℝ) : gSignMean z < 1 := by
  rw [yw_F_cdf, cdf_eq_real]
  have hpos : 0 < (gaussianReal 0 1).real (Set.Iic (-z)) := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h0
    have := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h0
    simp at this
  linarith

theorem yw_F_continuous : Continuous gSignMean := by
  have hG : Continuous fun b => ∫ x in (0:ℝ)..b, gaussianPDFReal 0 1 x :=
    intervalIntegral.continuous_primitive yw_F_int 0
  have : gSignMean = fun c => (∫ x in (0:ℝ)..c, gaussianPDFReal 0 1 x)
      - ∫ x in (0:ℝ)..(-c), gaussianPDFReal 0 1 x := by
    funext c
    rw [yw_F_all, ← intervalIntegral.integral_add_adjacent_intervals (yw_F_int (-c) 0) (yw_F_int 0 c),
      intervalIntegral.integral_symm 0 (-c)]
    ring
  rw [this]
  exact hG.sub (hG.comp continuous_neg)

theorem yw_F_mono : Monotone gSignMean := by
  intro a b hab
  rw [yw_F_cdf, yw_F_cdf]
  have := monotone_cdf (gaussianReal 0 1) (neg_le_neg hab)
  linarith

theorem yw_F_tendsto : Tendsto gSignMean atTop (nhds 1) := by
  have h : Tendsto (fun c : ℝ => 1 - 2 * cdf (gaussianReal 0 1) (-c)) atTop (nhds (1 - 2 * 0)) :=
    tendsto_const_nhds.sub ((((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot)).const_mul 2)
  simp only [mul_zero, sub_zero] at h
  convert h using 1
  funext c
  exact yw_F_cdf c

theorem yw_F_lower {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbL : b ≤ L) :
    2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * (b - a) ≤ gSignMean b - gSignMean a := by
  have hb : 0 ≤ b := ha.trans hab
  have e1 : gSignMean b - gSignMean a = (∫ t in (-b)..(-a), gaussianPDFReal 0 1 t)
      + ∫ t in a..b, gaussianPDFReal 0 1 t := by
    rw [yo_gSignMean_eq_integral hb, yo_gSignMean_eq_integral ha,
      ← intervalIntegral.integral_add_adjacent_intervals (yw_F_int (-b) (-a)) (yw_F_int (-a) b),
      ← intervalIntegral.integral_add_adjacent_intervals (yw_F_int (-a) a) (yw_F_int a b)]
    ring
  have hlow : ∀ t, |t| ≤ L → Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [yw_F_pdf]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.2
    have : t ^ 2 ≤ L ^ 2 := by
      have := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
      exact this
    linarith
  set c := Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi) with hc
  have i1 : c * (b - a) ≤ ∫ t in (-b)..(-a), gaussianPDFReal 0 1 t := by
    have := intervalIntegral.integral_mono_on (a := -b) (b := -a) (by linarith)
      (intervalIntegrable_const (c := c)) (yw_F_int _ _)
      (fun t ht => hlow t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : -a - -b = b - a := by ring
    rw [e, mul_comm] at this
    exact this
  have i2 : c * (b - a) ≤ ∫ t in a..b, gaussianPDFReal 0 1 t := by
    have := intervalIntegral.integral_mono_on (a := a) (b := b) hab
      (intervalIntegrable_const (c := c)) (yw_F_int _ _)
      (fun t ht => hlow t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [mul_comm] at this
    exact this
  rw [e1]
  linarith

theorem yw_F_abs_prob {z : ℝ} (hz : 0 ≤ z) : ((gaussianReal 0 1) {y | |y| ≤ z}).toReal = gSignMean z := by
  have hs : {y : ℝ | |y| ≤ z} = Set.Icc (-z) z := by
    ext y; simp [abs_le]
  rw [hs, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun t _ => gaussianPDFReal_nonneg _ _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    yo_gSignMean_eq_integral hz]

end GwPaper.Yw
