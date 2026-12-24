-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdWhiten: radial integrals in whitened coordinates (package)

Statement: for continuous `f ≥ 0` and `r ≥ 0`,
`∫⁻_{cdV y ≤ r²} f(cdV y) dy = ofReal (4π · cdD0 · ∫_0^r ρ² f(ρ²) dρ)`.

Mathematics: the linear map `W y = ((y₀ + 3y₂/5)/√3, 2y₁/√45, 2y₂/√175)` satisfies `‖W y‖₂² = cdV y` and
`det W = 4/√23625 = 1/cdD0` (`23625 = 225·105`, `√23625 = 15√105`). Change of variables (`dy = cdD0 dx`) and the
polar formula `∫_{‖x‖≤r} g(‖x‖) dx = 3 · vol(B₁) · ∫_0^r ρ² g(ρ) dρ` with `vol(B₁) = 4π/3` in `ℝ³`.

Plan.
1. Transport to `EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.volume_preserving_measurableEquiv` /
   `PiLp.volume_preserving_equiv`), so the Euclidean norm is available.
2. Linear change of variables: `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar` with
   `LinearMap.det W = 1/cdD0` (`Matrix.det_fin_three`, upper-triangular), `lintegral_map`.
3. Polar formula: `MeasureTheory.integral_fun_norm_addHaar` (`∫ f ‖x‖ = dim • μ(ball 0 1).toReal • ∫_{Ioi 0} y^{dim-1} • f y`)
   applied to `g ρ = indicator (ρ ≤ r) · f(ρ²)` (or its lintegral analogue `lintegral_fun_norm…` if present);
   `EuclideanSpace.volume_ball` / `InnerProductSpace.volume_ball` with `Real.Gamma` values
   (`Real.Gamma_one_half_eq`, `Real.Gamma_add_one`) giving `4π/3`; `finrank = 3`.
4. `ofReal_integral_eq_lintegral_ofReal` for the nonnegative continuous integrand on `[0, r]`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Whitening matrix. -/
private def cdwM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 3, 0, 3 / (5 * Real.sqrt 3); 0, 2 / Real.sqrt 45, 0; 0, 0, 2 / Real.sqrt 175]

private def cdwW : Θ →ₗ[ℝ] Θ := Matrix.toLin' cdwM

private lemma cdwW_apply (y : Θ) :
    cdwW y = ![y 0 / Real.sqrt 3 + 3 * y 2 / (5 * Real.sqrt 3), 2 * y 1 / Real.sqrt 45,
      2 * y 2 / Real.sqrt 175] := by
  ext i
  fin_cases i <;> simp [cdwW, cdwM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] <;> ring

private lemma cdw_det : LinearMap.det cdwW = 1 / cdD0 := by
  have h1 : LinearMap.det cdwW = cdwM.det := by
    simp [cdwW, LinearMap.det_toLin']
  rw [h1]
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have h45 : (0:ℝ) < Real.sqrt 45 := by positivity
  have h175 : (0:ℝ) < Real.sqrt 175 := by positivity
  have h105 : (0:ℝ) < Real.sqrt 105 := by positivity
  have e : Real.sqrt 3 * Real.sqrt 45 * Real.sqrt 175 = 15 * Real.sqrt 105 := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
    rw [show (3:ℝ) * 45 * 175 = 15 ^ 2 * 105 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [cdD0, Matrix.det_fin_three]
  simp only [cdwM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.tail_cons, Matrix.head_fin_const]
  field_simp
  nlinarith [e]

private lemma cdw_V (y : Θ) : cdV y = ∑ i, (cdwW y i) ^ 2 := by
  rw [cdwW_apply, Fin.sum_univ_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h45 : Real.sqrt 45 ^ 2 = 45 := Real.sq_sqrt (by norm_num)
  have h175 : Real.sqrt 175 ^ 2 = 175 := Real.sq_sqrt (by norm_num)
  have p3 : Real.sqrt 3 ≠ 0 := by positivity
  simp only [cdV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp
  rw [h3, h45, h175]
  ring


private lemma cdw_radial (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v) (r : ℝ)
    (hr : 0 ≤ r) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal ((Iic r).indicator (fun ρ => f (ρ ^ 2)) ‖z‖) =
      ENNReal.ofReal (4 * π * ∫ ρ in (0 : ℝ)..r, ρ ^ 2 * f (ρ ^ 2)) := by
  set k : ℝ → ℝ := (Iic r).indicator (fun ρ => f (ρ ^ 2)) with hk
  have hk0 : ∀ ρ, 0 ≤ k ρ := fun ρ => by
    simp only [hk, Set.indicator]; split_ifs
    · exact hf0 _
    · exact le_rfl
  set g : ℝ → ℝ := fun y => y ^ 2 * f (y ^ 2) with hg
  have hgc : Continuous g := by fun_prop
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hint : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) • k y)
      (Ioi 0) := by
    rw [hfin]
    have : IntegrableOn ((Ioc 0 r).indicator g) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioc).2
        (hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).integrableOn
    refine this.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := hy
    simp only [hk, hg, Set.indicator, mem_Ioc, mem_Iic, smul_eq_mul]
    by_cases h : y ≤ r
    · simp [h, hy']
    · simp [h]
  have hI : Integrable (fun z : EuclideanSpace ℝ (Fin 3) => k ‖z‖) volume :=
    (integrable_fun_norm_addHaar volume).2 hint
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun z => hk0 _)]
  congr 1
  rw [integral_fun_norm_addHaar volume k, hfin]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = 4 * π / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal]
    · have h32 : Real.Gamma ((3:ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
        have : ((3:ℕ):ℝ) / 2 + 1 = (1/2 + 1) + 1 := by norm_num
        rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        ring
      rw [h32]
      have hs : (0:ℝ) < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
      have hs2 : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
      field_simp
      nlinarith [hs2]
    · positivity
  rw [hvol]
  have hset : ∫ y in Ioi (0:ℝ), y ^ (3 - 1) • k y = ∫ ρ in (0 : ℝ)..r, g ρ := by
    rw [intervalIntegral.integral_of_le hr]
    have : ∀ y ∈ Ioi (0:ℝ), y ^ (3 - 1) • k y = (Ioc 0 r).indicator g y := by
      intro y hy
      have hy' : 0 < y := hy
      simp only [hk, hg, Set.indicator, mem_Ioc, mem_Iic, smul_eq_mul]
      by_cases h : y ≤ r
      · simp [h, hy']
      · simp [h]
    have hs : Ioi (0:ℝ) ∩ Ioc 0 r = Ioc 0 r := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [setIntegral_congr_fun measurableSet_Ioi this, setIntegral_indicator measurableSet_Ioc, hs]
  rw [hset]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem cd_whiten (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ v, 0 ≤ f v) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ y in {y : Θ | cdV y ≤ r ^ 2}, ENNReal.ofReal (f (cdV y)) =
      ENNReal.ofReal (4 * π * cdD0 * ∫ ρ in (0 : ℝ)..r, ρ ^ 2 * f (ρ ^ 2)) := by
  set k : ℝ → ℝ := (Iic r).indicator (fun ρ => f (ρ ^ 2)) with hk
  set ψ : Θ → ℝ≥0∞ := fun x => ENNReal.ofReal (k ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖)
    with hψ
  have hkm : Measurable k :=
    Measurable.indicator (by fun_prop) measurableSet_Iic
  have hψm : Measurable ψ := by
    refine ENNReal.measurable_ofReal.comp (hkm.comp ?_)
    exact measurable_norm.comp (PiLp.volume_preserving_toLp (Fin 3)).measurable
  have hpt : ∀ y : Θ, ({y : Θ | cdV y ≤ r ^ 2}).indicator
      (fun y => ENNReal.ofReal (f (cdV y))) y = ψ (cdwW y) := by
    intro y
    have hn : ‖(WithLp.toLp 2 (cdwW y) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = cdV y := by
      rw [EuclideanSpace.norm_sq_eq, cdw_V]
      simp
    have hiff : ‖(WithLp.toLp 2 (cdwW y) : EuclideanSpace ℝ (Fin 3))‖ ≤ r ↔ cdV y ≤ r ^ 2 := by
      rw [← hn]; exact (sq_le_sq₀ (norm_nonneg _) hr).symm
    simp only [hψ, hk, Set.indicator, mem_setOf_eq, mem_Iic]
    by_cases h : cdV y ≤ r ^ 2
    · rw [if_pos h, if_pos (hiff.2 h), hn]
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]; simp
  rw [← lintegral_indicator (by exact measurableSet_le (by unfold cdV; fun_prop) (by fun_prop))]
  simp_rw [hpt]
  have hdet : LinearMap.det cdwW ≠ 0 := by
    rw [cdw_det]
    have : (0:ℝ) < cdD0 := by unfold cdD0; positivity
    positivity
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Θ) hdet
  have hcd : (0:ℝ) < cdD0 := by unfold cdD0; positivity
  have h1 : ∫⁻ y : Θ, ψ (cdwW y) = ENNReal.ofReal cdD0 * ∫⁻ x : Θ, ψ x := by
    rw [← lintegral_map hψm (LinearMap.continuous_of_finiteDimensional cdwW).measurable, hmap,
      lintegral_smul_measure, smul_eq_mul, cdw_det]
    congr 2
    rw [one_div, inv_inv, abs_of_pos hcd]
  have h2 : ∫⁻ x : Θ, ψ x = ∫⁻ z : EuclideanSpace ℝ (Fin 3),
      ENNReal.ofReal (k ‖z‖) := by
    exact (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp
      (ENNReal.measurable_ofReal.comp (hkm.comp measurable_norm))
  rw [h1, h2, cdw_radial f hf hf0 r hr, ← ENNReal.ofReal_mul hcd.le]
  congr 1
  ring

end GwPaper.Cr
