-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDensInt

/-!
# Sc package `ScObsInt`: integrability of the obstacle integrands on `(t, ∞)`, `t > 0`

* `g y = (y+2)²/(4y²) e^{-y/2}` (the integrand of `scIobs`), `obsF t y · ρ₄(y)`, and the energy integrand
  `4y (s(y+2)/(2y²))² ρ₄(y)` are integrable on `Ioi t`;
* `4y (s(y+2)/(2y²))² ρ₄(y) = s² g(y)` for `y > 0`, hence `∫_{(t,∞)} = s² scIobs t`;
* `0 ≤ scIobs t`.

Source: `ScDefs.lean` header (obstacle bullet); SgDefs `capProfD` (outside part `s(y+2)/(2y²)`).

## Proof plan
* `sc_integrableOn_iobs`: on `Ioi t`: `0 ≤ g y ≤ (1 + 2/t)²/4 · e^{-y/2}` (`(y+2)/y = 1 + 2/y ≤ 1 + 2/t`),
  `exp_neg_integrableOn_Ioi t (by norm_num : (0:ℝ) < 1/2)` times a constant, `Integrable.mono'` with
  measurability from continuity on `Ioi t` (`ContinuousOn.aestronglyMeasurable measurableSet_Ioi`).
* `sc_integrableOn_obsF_rho4`: `|obsF t y| ≤ y/(2t) + 1/t + 1/t` on `Ioi t` (`Real.log_le_sub_one_of_pos`
  gives `log(y/t) ≤ y/t`, and `log(y/t) ≥ 0`), so `|obsF ρ₄| ≤ C₁ y² e^{-y/2} + C₂ y e^{-y/2}`; both are
  multiples of `densF 2`, `densF 1` (integrable on `Ioi t`: `GwQ1.integrableOn_densF`).
* `sc_obs_energy_eq`: `field_simp; ring` for `y ≠ 0` (unfold `rho4`).
* `sc_integral_obs_energy`: `setIntegral_congr_fun measurableSet_Ioi` (pointwise, `y > t > 0`), then
  `integral_mul_left`, `unfold scIobs`.
* `sc_integrableOn_obs_energy`: the congruence and `(sc_integrableOn_iobs ht).const_mul (s^2)`.
* `sc_iobs_nonneg`: `setIntegral_nonneg measurableSet_Ioi` (`positivity`).
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

theorem sc_integrableOn_iobs {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => (y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2)) (Ioi t) := by
  have hI : IntegrableOn (fun y : ℝ => (1 + 2 / t) ^ 2 / 4 * Real.exp (-(1 / 2) * y)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
  refine Integrable.mono' hI ?_ ?_
  · have hc : ContinuousOn (fun y : ℝ => (y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2)) (Ioi t) := by
      have e1 : ContinuousOn (fun y : ℝ => (y + 2) ^ 2) (Ioi t) := (continuous_id.add continuous_const).pow 2 |>.continuousOn
      have e2 : ContinuousOn (fun y : ℝ => 4 * y ^ 2) (Ioi t) := (continuous_const.mul (continuous_id.pow 2)).continuousOn
      have e3 : ContinuousOn (fun y : ℝ => Real.exp (-y / 2)) (Ioi t) :=
        (Real.continuous_exp.comp ((continuous_neg.div_const 2))).continuousOn
      refine ContinuousOn.mul (ContinuousOn.div e1 e2 ?_) e3
      intro y hy
      have : 0 < y := lt_trans ht hy
      show 4 * y ^ 2 ≠ 0
      positivity
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : t < y := hy
    have hy0 : 0 < y := lt_trans ht hy'
    have h1 : 0 ≤ (y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h1, show -(1 / 2) * y = -y / 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : (y + 2) ^ 2 / (4 * y ^ 2) = (1 + 2 / y) ^ 2 / 4 := by field_simp
    rw [this]
    have h2 : 2 / y ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht hy'.le
    have h3 : 0 ≤ 2 / y := by positivity
    gcongr

theorem sc_integrableOn_obsF_rho4 {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y => obsF t y * rho4 y) (Ioi t) := by
  have hI : IntegrableOn (fun y : ℝ => (1 / (2 * t)) * (4 * densF 2 y) + (1 / t) * densF 1 y
      ) (Ioi t) :=
    (((GwQ1.integrableOn_densF 2 ht.le).const_mul 4).const_mul _).add
      ((GwQ1.integrableOn_densF 1 ht.le).const_mul _)
  refine Integrable.mono' hI ?_ ?_
  · have hc : ContinuousOn (fun y : ℝ => obsF t y * rho4 y) (Ioi t) := by
      unfold obsF rho4
      have e0 : ContinuousOn (fun y : ℝ => y / t) (Ioi t) := (continuous_id.div_const t).continuousOn
      have e1 : ContinuousOn (fun y : ℝ => Real.log (y / t) / 2) (Ioi t) :=
        ContinuousOn.div_const (ContinuousOn.log e0 (fun y hy => by
          have : 0 < y := lt_trans ht hy
          positivity)) _
      have e2 : ContinuousOn (fun y : ℝ => 1 / y) (Ioi t) :=
        ContinuousOn.div continuousOn_const continuousOn_id (fun y hy => (lt_trans ht hy).ne')
      have e3 : ContinuousOn (fun y : ℝ => y / 4 * Real.exp (-y / 2)) (Ioi t) :=
        ((continuous_id.div_const 4).mul
          (Real.continuous_exp.comp ((continuous_neg.div_const 2)))).continuousOn
      exact ContinuousOn.mul ((e1.add continuousOn_const).sub e2) e3
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' : t < y := hy
    have hy0 : 0 < y := lt_trans ht hy'
    have hq : 1 < y / t := (one_lt_div ht).2 hy'
    have hlog0 : 0 ≤ Real.log (y / t) := Real.log_nonneg hq.le
    have hlog1 : Real.log (y / t) ≤ y / t := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < y / t)
      linarith
    have hb0 : 0 ≤ obsF t y := by
      unfold obsF
      have : 1 / y ≤ 1 / t := one_div_le_one_div_of_le ht hy'.le
      linarith
    have hb1 : obsF t y ≤ y / (2 * t) + 1 / t := by
      unfold obsF
      have : 0 ≤ 1 / y := by positivity
      have h5 : y / t / 2 = y / (2 * t) := by field_simp
      linarith
    have hr : 0 ≤ rho4 y := by unfold rho4; positivity
    have h1 : 0 ≤ obsF t y * rho4 y := mul_nonneg hb0 hr
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    calc obsF t y * rho4 y ≤ (y / (2 * t) + 1 / t) * rho4 y := mul_le_mul_of_nonneg_right hb1 hr
      _ = (1 / (2 * t)) * (4 * densF 2 y) + (1 / t) * densF 1 y := by
        rw [← sc_rho4_eq_densF]
        unfold rho4 GwQ1.densF
        rw [show -y / 2 = -(y / 2) by ring]
        simp only [Nat.factorial, Nat.cast_succ]
        field_simp
        ring

theorem sc_obs_energy_eq (s : ℝ) {y : ℝ} (hy : 0 < y) :
    4 * y * (s * (y + 2) / (2 * y ^ 2)) ^ 2 * rho4 y = s ^ 2 * ((y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2)) := by
  unfold rho4
  field_simp
  ring

theorem sc_integrableOn_obs_energy {t : ℝ} (ht : 0 < t) (s : ℝ) :
    IntegrableOn (fun y => 4 * y * (s * (y + 2) / (2 * y ^ 2)) ^ 2 * rho4 y) (Ioi t) := by
  have h : IntegrableOn (fun y : ℝ => s ^ 2 * ((y + 2) ^ 2 / (4 * y ^ 2) * Real.exp (-y / 2))) (Ioi t) :=
    (sc_integrableOn_iobs ht).const_mul (s ^ 2)
  exact h.congr_fun (fun y hy => (sc_obs_energy_eq s (lt_trans ht hy)).symm) measurableSet_Ioi

theorem sc_integral_obs_energy {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ∫ y in Ioi t, 4 * y * (s * (y + 2) / (2 * y ^ 2)) ^ 2 * rho4 y = s ^ 2 * scIobs t := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => sc_obs_energy_eq s (lt_trans ht hy))]
  rw [integral_const_mul]
  rfl

theorem sc_iobs_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ scIobs t := by
  have _ := ht
  unfold scIobs
  exact setIntegral_nonneg measurableSet_Ioi (fun y _ => by positivity)

end GwPaper.Sg
