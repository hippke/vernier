-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScObsInt

/-!
# Sc package `ScObsParts`: `∫_t^∞ obsF(t,y) ρ₄(y) dy = scIobs t` (`t > 0`)

Integration by parts with `u = obsF t` (`u(t) = log 1/2 + 1/t - 1/t = 0`,
`u'(y) = 1/(2y) + 1/y² = (y+2)/(2y²)`) and `v(y) = -e^{-y/2}(1 + y/2)` (`v' = (y/4) e^{-y/2} = ρ₄`,
`v → 0`): `∫ u v' = [u v]_t^∞ - ∫ u' v = 0 - 0 + ∫ (y+2)/(2y²) e^{-y/2}(1+y/2) dy`, and
`(y+2)(1+y/2)/(2y²) = (y+2)²/(4y²)`. (This is why the verifier's single `Iobs` serves both the mass and
the energy of the obstacle part: the two integrals coincide.)

Source: the S2 certificate verifier (`Iobs = (1/2 + 1/t) e^{-t/2} + E₁(t/2)/2`), design-notes item "CHECK I₁ = I₂": TRUE.

## Proof plan
`MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul` (Mathlib, `IntegralEqImproper.lean`):
hypotheses `HasDerivAt u u' y`, `HasDerivAt v v' y` for `y ∈ Ici t` (here on `Ioi`-neighbourhoods; `y > 0`:
`Real.hasDerivAt_log`, `hasDerivAt_inv`, `Real.hasDerivAt_exp`), integrability of `u v'`
(`sc_integrableOn_obsF_rho4`) and of `u' v` (`= -g`, `sc_integrableOn_iobs`), limits
`u v → 0` at `+∞` (`|u v| ≤ (y/t + 2/t) e^{-y/2}(1+y/2)`, `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero`
after `y/2` substitution), and `u(t) v(t) = 0`. Then `setIntegral_congr_fun` for `-u'v = g` on `Ioi t`.
(Check the exact form of the Mathlib lemma: it is stated on `Ioi a` with `ContinuousWithinAt` at `a`
or with `HasDerivAt` on `Ioi a` and limits `atTop`; adapt.)
-/

open Real MeasureTheory Set

namespace GwPaper.Sg

theorem sc_integral_obsF_rho4 {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi t, obsF t y * rho4 y = scIobs t := by
  have hu : ∀ y ∈ Ioi t, HasDerivAt (obsF t) ((y + 2) / (2 * y ^ 2)) y := by
    intro y hy
    have hy0 : 0 < y := lt_trans ht hy
    have h1 : HasDerivAt (fun y : ℝ => y / t) (1 / t) y := (hasDerivAt_id y).div_const t
    have h2 : HasDerivAt (fun y : ℝ => Real.log (y / t)) ((1 / t) / (y / t)) y :=
      h1.log (by positivity)
    have h3 : HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy0.ne'
    have h4 := ((h2.div_const 2).add_const (1 / t)).sub h3
    unfold obsF
    convert h4 using 1
    · funext z; simp [div_eq_mul_inv]
    · field_simp
      ring
  have hv : ∀ y ∈ Ioi t, HasDerivAt (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2))) (rho4 y) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -y / 2) (-1 / 2) y := by
      simpa using ((hasDerivAt_id y).neg.div_const 2)
    have h2 := h1.exp
    have h3 : HasDerivAt (fun y : ℝ => 1 + y / 2) (1 / 2) y := by
      simpa using (((hasDerivAt_id y).div_const 2).const_add 1)
    have h4 := (h2.mul h3).neg
    convert h4 using 1
    unfold rho4
    ring
  have huv : IntegrableOn ((obsF t) * rho4) (Ioi t) := sc_integrableOn_obsF_rho4 ht
  have hu'v : IntegrableOn ((fun y : ℝ => (y + 2) / (2 * y ^ 2)) *
      (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2)))) (Ioi t) := by
    refine (sc_integrableOn_iobs ht).neg.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := lt_trans ht hy
    simp only [Pi.mul_apply, Pi.neg_apply]
    field_simp
    ring
  have hobs0 : obsF t t = 0 := by
    unfold obsF
    rw [div_self ht.ne', Real.log_one]
    ring
  have hzero : Filter.Tendsto ((obsF t) * (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2))))
      (nhdsWithin t (Ioi t)) (nhds 0) := by
    have hd : ContinuousAt (obsF t) t := by
      unfold obsF
      have e1 : ContinuousAt (fun y : ℝ => y / t) t := (continuous_id.div_const t).continuousAt
      have e2 : ContinuousAt (fun y : ℝ => Real.log (y / t)) t :=
        e1.log (by simp [ht.ne'])
      have e3 : ContinuousAt (fun y : ℝ => 1 / y) t := continuousAt_const.div continuousAt_id ht.ne'
      exact ((e2.div_const 2).add continuousAt_const).sub e3
    have hc : ContinuousAt ((obsF t) * (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2)))) t := by
      refine hd.mul ?_
      fun_prop
    have := hc.tendsto
    rw [Pi.mul_apply, hobs0, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinfty : Filter.Tendsto ((obsF t) * (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2))))
      Filter.atTop (nhds 0) := by
    have hw : ∀ n : ℕ, Filter.Tendsto (fun y : ℝ => (y / 2) ^ n * Real.exp (-(y / 2))) Filter.atTop (nhds 0) :=
      fun n => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    have hB : Filter.Tendsto (fun y : ℝ => (1 / t) * ((y / 2) ^ 2 * Real.exp (-(y / 2))
        + 2 * ((y / 2) ^ 1 * Real.exp (-(y / 2))) + (y / 2) ^ 0 * Real.exp (-(y / 2))))
        Filter.atTop (nhds 0) := by
      have := ((((hw 2).add ((hw 1).const_mul 2)).add (hw 0)).const_mul (1 / t))
      simpa using this
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [Filter.eventually_ge_atTop t] with y hy
    have hy0 : 0 < y := lt_of_lt_of_le ht hy
    have hl0 : 0 ≤ Real.log (y / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    have hl1 : Real.log (y / t) ≤ y / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hi1 : 1 / y ≤ 1 / t := one_div_le_one_div_of_le ht hy
    have hi2 : 0 ≤ 1 / y := by positivity
    have hu0 : 0 ≤ obsF t y := by unfold obsF; linarith
    have hu1 : obsF t y ≤ y / (2 * t) + 1 / t := by
      unfold obsF
      have : y / t / 2 = y / (2 * t) := by field_simp
      have h2 : Real.log (y / t) / 2 ≤ y / (2 * t) := by
        rw [← this]
        have : y / t - 1 ≤ y / t := by linarith
        linarith
      linarith
    have hE : 0 ≤ Real.exp (-y / 2) * (1 + y / 2) := by positivity
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu0,
      abs_of_nonneg hE]
    have heq : (1 / t) * ((y / 2) ^ 2 * Real.exp (-(y / 2)) + 2 * ((y / 2) ^ 1 * Real.exp (-(y / 2)))
        + (y / 2) ^ 0 * Real.exp (-(y / 2))) = (y / (2 * t) + 1 / t) * (Real.exp (-y / 2) * (1 + y / 2)) := by
      rw [show -y / 2 = -(y / 2) by ring]
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hu1 hE
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hu'v hzero hinfty
  rw [key]
  rw [show (∫ x in Ioi t, (fun y : ℝ => (y + 2) / (2 * y ^ 2)) x *
      (fun y : ℝ => -(Real.exp (-y / 2) * (1 + y / 2))) x) = -scIobs t from ?_]
  · ring
  unfold scIobs
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : 0 < y := lt_trans ht hy
  simp only
  field_simp
  ring

end GwPaper.Sg
