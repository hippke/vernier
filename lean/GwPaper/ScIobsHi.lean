-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScObsInt

/-!
# Sc package `ScIobsHi`: `scIobs t ≤ e^{-t/2} scIobsHiR t` (`t > 0`)

`F(y) = e^{-y/2} R(y)`, `R = scIobsHiR = 1/2 + 1/y + (y²+10y+8)/(y(y²+12y+24))`. Then
`-F'(y) = e^{-y/2}(R/2 - R')` and (sympy)
`R/2 - R' - (y+2)²/(4y²) = 192/(y²(y²+12y+24)²) ≥ 0`, so `g ≤ -F'` on `(t,∞)`, `F → 0`, and
`scIobs t = ∫_t^∞ g ≤ ∫_t^∞ (-F') = F(t)`. (`R` is the Padé-type upper bound
`e^x E₁(x) ≤ (x²+5x+2)/(x(x²+6x+6))`, `x = y/2`, of the closed form `Iobs = e^{-x}(1/2+1/t) + E₁(x)/2`.)

Source: the S2 certificate verifier (`Iobs` with `gamma_upper(0)`), replaced by this rational enclosure (relative
gap `1.2e-5` at `t = 14`, `7e-7` at `t = 25.7`).

## Proof plan
* `sc_iobsHi_deriv` (helper): `HasDerivAt F (-(e^{-y/2}(R y/2 - R' y))) y` for `y > 0`
  (`Real.hasDerivAt_exp`, quotient rule: `HasDerivAt.div`, polynomials nonvanishing for `y > 0`).
* key inequality for `y > 0`: `g y ≤ e^{-y/2} (R y/2 - R' y)`: multiply out (`rw [div_add_div _ _ ...,
  div_le_div_iff]`, `nlinarith`/`positivity` on the explicit numerator `192 · ...`); simplest: prove
  the polynomial identity `R/2 - R' - g = 192/(y²(y²+12y+24)²)` by `field_simp; ring` and conclude.
* `integral_Ioi_of_hasDerivAt_of_tendsto` (with `f = -F`, limit `0`: `F → 0` since `R` is bounded on
  `[t,∞)` and `e^{-y/2} → 0`) gives `∫_t^∞ (-F') = F(t)`; integrability of `-F'` on `Ioi t`
  (`≤ C e^{-y/2}`); `setIntegral_mono_on` with `sc_integrableOn_iobs`.
-/

open Real MeasureTheory Set

namespace GwPaper.Sg

/-- Derivative of the rational factor. -/
private noncomputable def sciRd (y : ℝ) : ℝ :=
  -(1 / y ^ 2) + ((2 * y + 10) * (y * (y ^ 2 + 12 * y + 24))
      - (y ^ 2 + 10 * y + 8) * ((y ^ 2 + 12 * y + 24) + y * (2 * y + 12)))
      / (y * (y ^ 2 + 12 * y + 24)) ^ 2

private lemma sci_hasDerivAt_R {y : ℝ} (hy : 0 < y) : HasDerivAt scIobsHiR (sciRd y) y := by
  have hq : y ^ 2 + 12 * y + 24 ≠ 0 := by positivity
  have hD : y * (y ^ 2 + 12 * y + 24) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / y ^ 2)) y := by
    simpa [one_div] using hasDerivAt_inv hy.ne'
  have hN : HasDerivAt (fun y : ℝ => y ^ 2 + 10 * y + 8) (2 * y + 10) y := by
    have := (((hasDerivAt_pow 2 y).add ((hasDerivAt_id' y).const_mul 10))).add_const 8
    convert this using 1
    norm_num
  have hQ : HasDerivAt (fun y : ℝ => y ^ 2 + 12 * y + 24) (2 * y + 12) y := by
    have := (((hasDerivAt_pow 2 y).add ((hasDerivAt_id' y).const_mul 12))).add_const 24
    convert this using 1
    norm_num
  have hDD : HasDerivAt (fun y : ℝ => y * (y ^ 2 + 12 * y + 24))
      ((y ^ 2 + 12 * y + 24) + y * (2 * y + 12)) y := by
    have := (hasDerivAt_id' y).mul hQ
    convert this using 1
    ring
  have h2 := hN.div hDD hD
  have h3 := ((h1.const_add (1 / 2 : ℝ))).add h2
  unfold scIobsHiR sciRd
  convert h3 using 1

private lemma sciRd_cont {y : ℝ} (hy : 0 < y) : ContinuousAt sciRd y := by
  have hq : y ^ 2 + 12 * y + 24 ≠ 0 := by positivity
  have hD : y * (y ^ 2 + 12 * y + 24) ≠ 0 := by positivity
  have hy' : y ≠ 0 := hy.ne'
  unfold sciRd
  fun_prop (disch := first | assumption | positivity)

private lemma sci_key {y : ℝ} (hy : 0 < y) :
    (y + 2) ^ 2 / (4 * y ^ 2) ≤ scIobsHiR y / 2 - sciRd y := by
  have hq : y ^ 2 + 12 * y + 24 ≠ 0 := by positivity
  have hy' : y ≠ 0 := hy.ne'
  have h : scIobsHiR y / 2 - sciRd y - (y + 2) ^ 2 / (4 * y ^ 2)
      = 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) := by
    unfold scIobsHiR sciRd
    field_simp
    ring
  have : 0 ≤ 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) := by positivity
  linarith

private noncomputable def sciF (y : ℝ) : ℝ := -(Real.exp (-y / 2) * scIobsHiR y)

private lemma sci_hasDerivAt_F {y : ℝ} (hy : 0 < y) :
    HasDerivAt sciF (Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y)) y := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
    have h1 : HasDerivAt (fun y : ℝ => -y / 2) (-1 / 2) y := by
      simpa using ((hasDerivAt_id y).neg).div_const 2
    exact h1.exp
  have := (he.mul (sci_hasDerivAt_R hy)).neg
  unfold sciF
  convert this using 1
  ring

private lemma sci_R_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ scIobsHiR y := by
  unfold scIobsHiR; positivity

private lemma sci_R_le {y : ℝ} (hy : 1 ≤ y) : scIobsHiR y ≤ 4 := by
  have hy0 : 0 < y := by linarith
  unfold scIobsHiR
  have h1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact hy
  have h2 : (y ^ 2 + 10 * y + 8) / (y * (y ^ 2 + 12 * y + 24)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg y, mul_pos hy0 hy0]
  linarith

private lemma sci_tendsto : Filter.Tendsto sciF Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun y : ℝ => Real.exp (-y / 2)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    refine this.congr (fun y => ?_)
    simp [neg_div]
  have hb : Filter.Tendsto (fun y : ℝ => Real.exp (-y / 2) * scIobsHiR y) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using h0.mul_const (4:ℝ))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_nonneg (Real.exp_pos _).le (sci_R_nonneg (by linarith))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_le_mul_of_nonneg_left (sci_R_le hy) (Real.exp_pos _).le
  have := hb.neg
  rw [neg_zero] at this
  exact this

private lemma sci_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y)) (Ioi t) := by
  -- bound by the integrable function  g + 192/(t^2 (t²)^2...) e^{-y/2}
  have hg := sc_integrableOn_iobs ht
  have hI : IntegrableOn (fun y : ℝ => 192 / (t ^ 2 * (t ^ 2) ^ 2) * Real.exp (-(1 / 2) * y)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
  have hI2 := hg.add hI
  refine Integrable.mono' hI2 ?_ ?_
  · have hc : ContinuousOn (fun y : ℝ => Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y)) (Ioi t) := by
      refine ContinuousOn.mul (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn ?_
      intro y hy
      have hy0 : 0 < y := lt_trans ht hy
      exact ((sci_hasDerivAt_R hy0).continuousAt.continuousWithinAt.div_const 2).sub
        (sciRd_cont hy0).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : t < y := hy
    have hy0 : 0 < y := lt_trans ht hy'
    have hk := sci_key hy0
    have hd : scIobsHiR y / 2 - sciRd y - (y + 2) ^ 2 / (4 * y ^ 2)
        = 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) := by
      have hq : y ^ 2 + 12 * y + 24 ≠ 0 := by positivity
      have hy'' : y ≠ 0 := hy0.ne'
      unfold scIobsHiR sciRd
      field_simp
      ring
    have hle : 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) ≤ 192 / (t ^ 2 * (t ^ 2) ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : t ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ht.le hy'.le 2
      have h2 : (t ^ 2) ^ 2 ≤ (y ^ 2 + 12 * y + 24) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith
      exact mul_le_mul this h2 (by positivity) (by positivity)
    have h0 : 0 ≤ Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y) :=
      mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) hk)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg h0, show -(1 / 2) * y = -y / 2 by ring]
    have e1 : Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y)
        = (y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2)
          + 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) * Real.exp (-y / 2) := by
      have : scIobsHiR y / 2 - sciRd y = (y + 2) ^ 2 / (4 * y ^ 2)
          + 192 / (y ^ 2 * (y ^ 2 + 12 * y + 24) ^ 2) := by linarith
      rw [this]; ring
    rw [e1]
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-y / 2)).le
    linarith

theorem sc_iobs_le {t : ℝ} (ht : 0 < t) : scIobs t ≤ Real.exp (-t / 2) * scIobsHiR t := by
  have hint := sci_integrable ht
  have hI : ∫ y in Ioi t, Real.exp (-y / 2) * (scIobsHiR y / 2 - sciRd y) = Real.exp (-t / 2) * scIobsHiR t := by
    have hc : ContinuousWithinAt sciF (Ici t) t :=
      (sci_hasDerivAt_F ht).continuousAt.continuousWithinAt
    have := integral_Ioi_of_hasDerivAt_of_tendsto hc
      (fun x hx => sci_hasDerivAt_F (lt_trans ht hx)) hint sci_tendsto
    rw [this]
    simp [sciF]
  rw [← hI]
  unfold scIobs
  refine setIntegral_mono_on (sc_integrableOn_iobs ht) hint measurableSet_Ioi (fun y hy => ?_)
  have hy0 : 0 < y := lt_trans ht hy
  exact mul_le_mul_of_nonneg_right (sci_key hy0) (Real.exp_pos _).le |>.trans_eq (by ring)

end GwPaper.Sg
