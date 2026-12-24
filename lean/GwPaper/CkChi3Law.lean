-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkChi3Law: radial law of a standard Gaussian vector in `ℝ³`

`P(ρ₁ ≤ |g| < ρ₂) = √(2/π) ∫_{ρ₁}^{ρ₂} ρ² e^{-ρ²/2} dρ` for `g ~ N(0, I₃)`.

## Plan
* Transfer to `EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.volume_preserving_measurableEquiv`, `ckNorm3 = ‖·‖`
  by `EuclideanSpace.norm_eq`); density of `Measure.pi gaussianReal` is `(2π)^{-3/2} e^{-|x|²/2}`
  (`gaussianReal = volume.withDensity gaussianPDF`, `Measure.pi` of `withDensity` via `MeasureTheory.Measure.pi_withDensity`-type
  lemma or product of densities with `lintegral` over boxes + `Measure.pi_eq`).
* Polar integration: `MeasureTheory.integral_fun_norm_addHaar` (`∫ f(‖x‖) dx = dim · vol(B₁) ∫_0^∞ y^{dim-1} f(y) dy`) with
  `f = 1_{[ρ₁, ρ₂)} · e^{-y²/2}`, `vol(B₁) = 4π/3` (`EuclideanSpace.volume_ball`, `InnerProductSpace.volume_ball`), so the
  constant is `3 · 4π/3 · (2π)^{-3/2} = √(2/π)`.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckc3_pi_eq : chStd (Fin 3) =
    volume.withDensity (fun x : Fin 3 → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold chStd
  refine Measure.pi_eq ?_
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h1 : (volume : Measure (Fin 3 → ℝ)).restrict (Set.pi Set.univ s) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (s i)) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  have hint : Integrable (fun x : Fin 3 → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) :=
    Integrable.fintype_prod (fun _ => (integrable_gaussianPDFReal 0 1).restrict)
  have hnn : 0 ≤ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (Set.pi Set.univ s)]
      (fun x : Fin 3 → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
    ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal (h1 ▸ hint) hnn, h1,
    integral_fintype_prod_eq_prod (fun _ x => gaussianPDFReal 0 1 x), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => setIntegral_nonneg (hs i) (fun x _ => gaussianPDFReal_nonneg _ _ _))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]


private lemma ckc3_ball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = 4 * π / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal]
  · have h1 : Real.Gamma (3 / 2 + 1) = 3 / 4 * √π := by
      have e : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [Real.Gamma_add_one (by norm_num), e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have hsq : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have e3 : (((3 : ℕ) : ℝ) / 2 + 1) = 3 / 2 + 1 := by norm_num
    rw [e3, h1]
    field_simp
    nlinarith [hsq]
  · have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have : 0 < Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity

private lemma ckc3_const : 3 * (4 * π / 3) * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹) ^ 3 = √(2 / π) := by
  have hp := Real.pi_pos
  simp only [NNReal.coe_one, mul_one]
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have : √(2 / π) = 2 / √(2 * π) := by
    rw [eq_div_iff h2.ne', ← Real.sqrt_mul (by positivity)]
    rw [show 2 / π * (2 * π) = 2 ^ 2 by field_simp]
    exact Real.sqrt_sq (by norm_num)
  rw [this]
  generalize √(2 * π) = s at h2 hsq ⊢
  field_simp
  nlinarith [hsq]


private lemma ckc3_norm (x : Fin 3 → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ = ckNorm3 x := by
  rw [EuclideanSpace.norm_eq]; simp [ckNorm3]

private lemma ckc3_dens (x : Fin 3 → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (x i) =
      ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹) ^ 3 * Real.exp (-(ckNorm3 x ^ 2) / 2) := by
  have h : ckNorm3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    unfold ckNorm3
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Fin.sum_univ_three]
  rw [h, Fin.prod_univ_three]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2 = -x 0 ^ 2 / 2 + -x 1 ^ 2 / 2 + -x 2 ^ 2 / 2 by ring,
    Real.exp_add, Real.exp_add]
  ring


private def ckc3F (ρ1 ρ2 c : ℝ) : ℝ → ℝ :=
  (Set.Ico ρ1 ρ2).indicator (fun r => c * Real.exp (-(r ^ 2) / 2))

private lemma ckc3F_nonneg {ρ1 ρ2 c : ℝ} (hc : 0 ≤ c) (r : ℝ) : 0 ≤ ckc3F ρ1 ρ2 c r := by
  unfold ckc3F
  exact Set.indicator_nonneg (fun r _ => by positivity) r

private lemma ckc3F_meas (ρ1 ρ2 c : ℝ) : Measurable (ckc3F ρ1 ρ2 c) := by
  unfold ckc3F
  exact (by fun_prop : Measurable fun r : ℝ => c * Real.exp (-(r ^ 2) / 2)).indicator measurableSet_Ico

private lemma ckc3_smul_eq (ρ1 ρ2 c : ℝ) (y : ℝ) :
    y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) • ckc3F ρ1 ρ2 c y =
      (Set.Ico ρ1 ρ2).indicator (fun r => c * (r ^ 2 * Real.exp (-(r ^ 2) / 2))) y := by
  rw [finrank_euclideanSpace_fin]
  unfold ckc3F
  by_cases hy : y ∈ Set.Ico ρ1 ρ2
  · simp only [Set.indicator_of_mem hy, smul_eq_mul]; ring
  · simp [Set.indicator_of_notMem hy]

private lemma ckc3_polar {ρ1 ρ2 : ℝ} (h0 : 0 ≤ ρ1) (h : ρ1 ≤ ρ2) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (ckc3F ρ1 ρ2 c (ckNorm3 x)) =
      ENNReal.ofReal (3 * (4 * π / 3) *
        (c * ∫ ρ in ρ1..ρ2, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2))) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hφ : Measurable fun y : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (ckc3F ρ1 ρ2 c ‖y‖) :=
    ENNReal.measurable_ofReal.comp ((ckc3F_meas ρ1 ρ2 c).comp measurable_norm)
  have e1 : ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (ckc3F ρ1 ρ2 c (ckNorm3 x)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (ckc3F ρ1 ρ2 c ‖y‖) := by
    rw [← hmp.lintegral_comp hφ]
    simp_rw [ckc3_norm]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => ckc3F ρ1 ρ2 c ‖y‖) volume := by
    rw [integrable_fun_norm_addHaar volume]
    simp_rw [ckc3_smul_eq]
    have hc' : IntegrableOn (fun r : ℝ => c * (r ^ 2 * Real.exp (-(r ^ 2) / 2))) (Set.Ico ρ1 ρ2) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ico).2 hc').integrableOn
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun y => ckc3F_nonneg hc _))]
  congr 1
  rw [integral_fun_norm_addHaar volume, ckc3_ball]
  simp_rw [ckc3_smul_eq]
  rw [finrank_euclideanSpace_fin, setIntegral_indicator measurableSet_Ico]
  have hae : (Set.Ioi (0 : ℝ) ∩ Set.Ico ρ1 ρ2 : Set ℝ) =ᵐ[volume] Set.Ioc ρ1 ρ2 := by
    have a1 : (Set.Ioi (0 : ℝ) ∩ Set.Ico ρ1 ρ2 : Set ℝ) =ᵐ[volume] Set.Ioi 0 ∩ Set.Ioo ρ1 ρ2 :=
      (Filter.EventuallyEqSet.rfl).inter Ioo_ae_eq_Ico.symm
    have a2 : (Set.Ioi (0 : ℝ) ∩ Set.Ioo ρ1 ρ2 : Set ℝ) = Set.Ioo ρ1 ρ2 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun h => h.2, fun hy => ⟨lt_of_le_of_lt h0 hy.1, hy⟩⟩
    rw [a2] at a1
    exact a1.trans Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le h, intervalIntegral.integral_const_mul]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring


private lemma ckc3_norm3_meas : Measurable ckNorm3 := by
  unfold ckNorm3; fun_prop

theorem ck_chi3_cell {ρ1 ρ2 : ℝ} (h0 : 0 ≤ ρ1) (h : ρ1 ≤ ρ2) :
    chStd (Fin 3) {g | ρ1 ≤ ckNorm3 g ∧ ckNorm3 g < ρ2} =
      ENNReal.ofReal (Real.sqrt (2 / π) * ∫ ρ in ρ1..ρ2, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)) := by
  set c : ℝ := ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹) ^ 3 with hcdef
  have hc : 0 ≤ c := by positivity
  have hS : MeasurableSet {g : Fin 3 → ℝ | ρ1 ≤ ckNorm3 g ∧ ckNorm3 g < ρ2} :=
    (measurableSet_le measurable_const ckc3_norm3_meas).inter (measurableSet_lt ckc3_norm3_meas measurable_const)
  rw [ckc3_pi_eq, withDensity_apply _ hS, ← lintegral_indicator hS]
  have : (Set.indicator {g : Fin 3 → ℝ | ρ1 ≤ ckNorm3 g ∧ ckNorm3 g < ρ2}
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)))) =
      fun x => ENNReal.ofReal (ckc3F ρ1 ρ2 c (ckNorm3 x)) := by
    funext x
    unfold ckc3F
    by_cases hx : ρ1 ≤ ckNorm3 x ∧ ckNorm3 x < ρ2
    · rw [Set.indicator_of_mem (show x ∈ {g : Fin 3 → ℝ | ρ1 ≤ ckNorm3 g ∧ ckNorm3 g < ρ2} from hx),
        Set.indicator_of_mem (show ckNorm3 x ∈ Set.Ico ρ1 ρ2 from hx), ckc3_dens]
    · rw [Set.indicator_of_notMem (show x ∉ {g : Fin 3 → ℝ | ρ1 ≤ ckNorm3 g ∧ ckNorm3 g < ρ2} from hx),
        Set.indicator_of_notMem (show ckNorm3 x ∉ Set.Ico ρ1 ρ2 from hx)]
      simp
  rw [this, ckc3_polar h0 h hc, hcdef, ← mul_assoc, ckc3_const]

end GwPaper.Cr
