-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScObsInt

/-!
# Sc package `ScIobsLo`: `e^{-t/2} scIobsLoR t ≤ scIobs t` (`t > 0`)

`F(y) = e^{-y/2} R(y)`, `R = scIobsLoR = (y+6)(y³+16y²+44y+16)/(2y(y³+18y²+72y+48))`. Then
(sympy)
`R/2 - R' - (y+2)²/(4y²) = -1152/(y(y³+18y²+72y+48)²) ≤ 0`, so `-F' ≤ g` on `(t,∞)`, `F → 0`, and
`F(t) = ∫_t^∞ (-F') ≤ scIobs t`. (`R` is the Padé-type lower bound
`e^x E₁(x) ≥ (x²+8x+11)/(x³+9x²+18x+6)`, `x = y/2`.)

Source: as `ScIobsHi`. Relative gap `2.8e-6` at `t = 14`.

## Proof plan
Same as `ScIobsHi` with the inequality reversed: derivative of `F` (quotient rule, denominators
`2y(y³+18y²+72y+48) > 0` for `y > 0`), identity `R/2 - R' - g = -1152/(y(y³+18y²+72y+48)²)` by
`field_simp; ring`, `integral_Ioi_of_hasDerivAt_of_tendsto` for `-F`, `setIntegral_mono_on`.
-/

open Real MeasureTheory Set

namespace GwPaper.Sg

/-- Derivative of the rational factor. -/
private noncomputable def sclRd (y : ℝ) : ℝ :=
  (((y ^ 3 + 16 * y ^ 2 + 44 * y + 16) + (y + 6) * (3 * y ^ 2 + 32 * y + 44))
      * (2 * y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48))
    - ((y + 6) * (y ^ 3 + 16 * y ^ 2 + 44 * y + 16))
      * (2 * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) + 2 * y * (3 * y ^ 2 + 36 * y + 72)))
    / (2 * y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48)) ^ 2

private lemma scl_Q_pos {y : ℝ} (hy : 0 < y) : 0 < y ^ 3 + 18 * y ^ 2 + 72 * y + 48 := by positivity

private lemma scl_hasDerivAt_R {y : ℝ} (hy : 0 < y) : HasDerivAt scIobsLoR (sclRd y) y := by
  have hQ := scl_Q_pos hy
  have hD : 2 * y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ≠ 0 := by positivity
  have hP : HasDerivAt (fun y : ℝ => y ^ 3 + 16 * y ^ 2 + 44 * y + 16) (3 * y ^ 2 + 32 * y + 44) y := by
    have := ((((hasDerivAt_pow 3 y).add ((hasDerivAt_pow 2 y).const_mul 16))).add
      ((hasDerivAt_id' y).const_mul 44)).add_const 16
    convert this using 1
    simp; ring
  have hQd : HasDerivAt (fun y : ℝ => y ^ 3 + 18 * y ^ 2 + 72 * y + 48) (3 * y ^ 2 + 36 * y + 72) y := by
    have := ((((hasDerivAt_pow 3 y).add ((hasDerivAt_pow 2 y).const_mul 18))).add
      ((hasDerivAt_id' y).const_mul 72)).add_const 48
    convert this using 1
    simp; ring
  have hN : HasDerivAt (fun y : ℝ => (y + 6) * (y ^ 3 + 16 * y ^ 2 + 44 * y + 16))
      ((y ^ 3 + 16 * y ^ 2 + 44 * y + 16) + (y + 6) * (3 * y ^ 2 + 32 * y + 44)) y := by
    have := ((hasDerivAt_id' y).add_const 6).mul hP
    convert this using 1
    simp
  have hDD : HasDerivAt (fun y : ℝ => 2 * y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48))
      (2 * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) + 2 * y * (3 * y ^ 2 + 36 * y + 72)) y := by
    have := ((hasDerivAt_id' y).const_mul 2).mul hQd
    convert this using 1
    simp
  have h2 := hN.div hDD hD
  unfold scIobsLoR sclRd
  exact h2

private lemma scl_Rd_cont {y : ℝ} (hy : 0 < y) : ContinuousAt sclRd y := by
  have hQ := scl_Q_pos hy
  have hD : 2 * y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ≠ 0 := by positivity
  unfold sclRd
  fun_prop (disch := first | assumption | positivity)

private lemma scl_key {y : ℝ} (hy : 0 < y) :
    scIobsLoR y / 2 - sclRd y - (y + 2) ^ 2 / (4 * y ^ 2)
      = -(1152 / (y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ^ 2)) := by
  have hQ := scl_Q_pos hy
  have hy' : y ≠ 0 := hy.ne'
  unfold scIobsLoR sclRd
  field_simp
  ring

private noncomputable def sclF (y : ℝ) : ℝ := -(Real.exp (-y / 2) * scIobsLoR y)

private lemma scl_hasDerivAt_F {y : ℝ} (hy : 0 < y) :
    HasDerivAt sclF (Real.exp (-y / 2) * (scIobsLoR y / 2 - sclRd y)) y := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
    have h1 : HasDerivAt (fun y : ℝ => -y / 2) (-1 / 2) y := by
      simpa using ((hasDerivAt_id y).neg).div_const 2
    exact h1.exp
  have := (he.mul (scl_hasDerivAt_R hy)).neg
  unfold sclF
  convert this using 1
  ring

private lemma scl_R_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ scIobsLoR y := by
  unfold scIobsLoR; positivity

private lemma scl_R_le {y : ℝ} (hy : 1 ≤ y) : scIobsLoR y ≤ 4 := by
  have hy0 : 0 < y := by linarith
  unfold scIobsLoR
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hy0 hy0, pow_pos hy0 3, pow_pos hy0 4, pow_pos hy0 2]

private lemma scl_tendsto : Filter.Tendsto sclF Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun y : ℝ => Real.exp (-y / 2)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    refine this.congr (fun y => ?_)
    simp [neg_div]
  have hb : Filter.Tendsto (fun y : ℝ => Real.exp (-y / 2) * scIobsLoR y) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using h0.mul_const (4:ℝ))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_nonneg (Real.exp_pos _).le (scl_R_nonneg (by linarith))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_le_mul_of_nonneg_left (scl_R_le hy) (Real.exp_pos _).le
  have := hb.neg
  rw [neg_zero] at this
  exact this

private lemma scl_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => Real.exp (-y / 2) * (scIobsLoR y / 2 - sclRd y)) (Ioi t) := by
  have hg := sc_integrableOn_iobs ht
  have hI : IntegrableOn (fun y : ℝ => 1152 / (t * 48 ^ 2) * Real.exp (-(1 / 2) * y)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
  have hI2 := hg.add hI
  refine Integrable.mono' hI2 ?_ ?_
  · have hc : ContinuousOn (fun y : ℝ => Real.exp (-y / 2) * (scIobsLoR y / 2 - sclRd y)) (Ioi t) := by
      refine ContinuousOn.mul (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousOn ?_
      intro y hy
      have hy0 : 0 < y := lt_trans ht hy
      exact ((scl_hasDerivAt_R hy0).continuousAt.continuousWithinAt.div_const 2).sub
        (scl_Rd_cont hy0).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : t < y := hy
    have hy0 : 0 < y := lt_trans ht hy'
    have hk := scl_key hy0
    have hQ := scl_Q_pos hy0
    have hQ48 : 48 ≤ y ^ 3 + 18 * y ^ 2 + 72 * y + 48 := by have := pow_pos hy0 3; have := pow_pos hy0 2; linarith
    have hle : 1152 / (y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ^ 2) ≤ 1152 / (t * 48 ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact mul_le_mul hy'.le (pow_le_pow_left₀ (by norm_num) hQ48 2) (by positivity) hy0.le
    have hp : 0 ≤ 1152 / (y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ^ 2) := by positivity
    have hg0 : 0 ≤ (y + 2) ^ 2 / (4 * y ^ 2) := by positivity
    have e1 : scIobsLoR y / 2 - sclRd y = (y + 2) ^ 2 / (4 * y ^ 2)
        - 1152 / (y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ^ 2) := by linarith
    have hab : |scIobsLoR y / 2 - sclRd y| ≤ (y + 2) ^ 2 / (4 * y ^ 2) + 1152 / (t * 48 ^ 2) := by
      rw [e1, abs_le]
      constructor <;> linarith
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(1 / 2) * y = -y / 2 by ring]
    calc Real.exp (-y / 2) * |scIobsLoR y / 2 - sclRd y|
        ≤ Real.exp (-y / 2) * ((y + 2) ^ 2 / (4 * y ^ 2) + 1152 / (t * 48 ^ 2)) :=
          mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
      _ = _ := by ring

theorem sc_le_iobs {t : ℝ} (ht : 0 < t) : Real.exp (-t / 2) * scIobsLoR t ≤ scIobs t := by
  have hint := scl_integrable ht
  have hI : ∫ y in Ioi t, Real.exp (-y / 2) * (scIobsLoR y / 2 - sclRd y) = Real.exp (-t / 2) * scIobsLoR t := by
    have hc : ContinuousWithinAt sclF (Ici t) t :=
      (scl_hasDerivAt_F ht).continuousAt.continuousWithinAt
    have := integral_Ioi_of_hasDerivAt_of_tendsto hc
      (fun x hx => scl_hasDerivAt_F (lt_trans ht hx)) hint scl_tendsto
    rw [this]
    simp [sclF]
  rw [← hI]
  unfold scIobs
  refine setIntegral_mono_on hint (sc_integrableOn_iobs ht) measurableSet_Ioi (fun y hy => ?_)
  have hy0 : 0 < y := lt_trans ht hy
  have hk := scl_key hy0
  have hp : 0 ≤ 1152 / (y * (y ^ 3 + 18 * y ^ 2 + 72 * y + 48) ^ 2) := by
    have := scl_Q_pos hy0; positivity
  have : scIobsLoR y / 2 - sclRd y ≤ (y + 2) ^ 2 / (4 * y ^ 2) := by linarith
  exact (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans_eq (by ring)

end GwPaper.Sg
