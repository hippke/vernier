-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaPopMix
import GwPaper.CaIsoLam
import GwPaper.CaLrMeas
import GwPaper.CbLam4Basic

/-!
# Ca: likelihood ratio of the population law

**Statements.**
* `ca_inner_avg`: for every `ω`, the source average of the Cameron-Martin density is `lrPop D (obs0 X ω)`.
* `ca_density_fix`: there is a measurable `f ≥ 0` with `f (obs0 X ω) = lrPop D (obs0 X ω)` for EVERY `ω` and
  `popLaw = nullLaw.withDensity (ofReal ∘ f)`.

ERROR IN THE FROZEN INTERFACE (CaMain `ca_density`): the clause `∀ᵐ y ∂(nullLaw P X), f y = lrPop D y` is false
for every measurable `f` when `D > 0` (see the design notes of part Ca, item E-Ca1): a measurable `f` on the product
σ-algebra depends on countably many coordinates `S_f`; every measurable `B` containing the bad set
`{y | f y ≠ lrPop D y}` contains every continuous `y` (modify `y` by `+1` off a countable set containing `S_f` and
the coordinates of `B`: `f` is unchanged, `lrPop` strictly increases because `popWeight D 1 > 0`), so the outer
`nullLaw`-measure of the bad set is `1`. `ca_density_fix` is the correct (and stronger, pathwise) form.

**Plan.**
* `ca_inner_avg`: `lintegral_prod` twice; `unifC`, `unifK` unfold to set integrals; for `z ≠ 0`
  (`eta4 {0} = 0`), `ampOf D c z = √λ • unitDir z`, `twoF (ampOf) = λ`, so the `z`-integral is
  `ofReal (Lam4 λ (twoF (X θ₀ ω)))` (`ofReal_integral_eq_lintegral_ofReal`, `ca_iso_integrable`, `ca_iso_avg`);
  the `c`-integral is `ofReal (LamPop D (twoF (X θ₀ ω)))` (`ca_LamPop_avg`, nonnegativity, `lintegral` vs interval
  integral on `Icc 0 1`: `intervalIntegral.integral_of_le`, `integral_Icc_eq_integral_Ioc`); the `θ₀`-integral over
  `Kbox` with weight `(vol K)⁻¹` is `ofReal (lrPop D (obs0 X ω))` (`obs0 X ω θ₀ = twoF (X θ₀ ω)` on `Kbox`,
  continuity of `θ₀ ↦ LamPop D (twoF (X θ₀ ω))` on compact `Kbox`: `ContinuousOn.integrableOn_compact`).
* `ca_density_fix`: `f` from `ca_lr_measurable`; `obs0 X ω` is continuous on `Kbox` (`hX.smooth`, `continuousOn` of an
  indicator on its set: `ContinuousOn.congr`) and `≥ 0`; `Measure.ext`; `ca_popLaw_apply`, `ca_inner_avg`,
  `withDensity_apply`, `setLIntegral_map` (`ca_obs0_meas`). About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cad_eta4_zero : eta4 {(0 : V4)} = 0 := by
  have : ({(0 : V4)} : Set V4) = Set.univ.pi (fun _ : Fin 4 => ({0} : Set ℝ)) := by
    ext z; simp [funext_iff]
  rw [this]
  unfold eta4
  rw [Measure.pi_pi]
  have h : gaussianReal 0 1 {(0:ℝ)} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  simp [h]

private lemma cad_twoF_eq_zero {z : V4} (h : twoF z = 0) : z = 0 := by
  unfold twoF at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).1 h i (Finset.mem_univ i)
  simpa using this

private lemma cad_z (D c : ℝ) (x : V4) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, ampOf D c z i * x i - twoF (ampOf D c z) / 2)) ∂eta4 =
      ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) (twoF x)) := by
  have hl := GwQ1.lamOf_nonneg D c
  rw [← ca_iso_avg _ hl x, ofReal_integral_eq_lintegral_ofReal (ca_iso_integrable _ x)
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ z ∂eta4, z ≠ 0 := by
    rw [ae_iff]; simpa using cad_eta4_zero
  filter_upwards [h0] with z hz
  have hz2 : twoF z ≠ 0 := fun h => hz (cad_twoF_eq_zero h)
  have hpos : 0 < twoF z := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) (Ne.symm hz2)
  have h1 : twoF (unitDir z) = 1 := by
    unfold unitDir twoF at *
    have : ∑ i, ((Real.sqrt (∑ i, z i ^ 2))⁻¹ • z) i ^ 2 =
        (Real.sqrt (∑ i, z i ^ 2))⁻¹ ^ 2 * ∑ i, z i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_pow]
    rw [this, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hz2
  have h2 : twoF (ampOf D c z) = GwQ1.lamOf D c := by
    unfold ampOf
    have : twoF (Real.sqrt (GwQ1.lamOf D c) • unitDir z) =
        Real.sqrt (GwQ1.lamOf D c) ^ 2 * twoF (unitDir z) := by
      unfold twoF; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_pow]
    rw [this, h1, Real.sq_sqrt hl, mul_one]
  have h3 : ∑ i, ampOf D c z i * x i = Real.sqrt (GwQ1.lamOf D c) * ∑ i, unitDir z i * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [ampOf, mul_assoc]
  rw [h2, h3]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma cad_twoF_meas : Measurable (fun z : V4 => twoF z) := by
  unfold twoF
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)

private lemma cad_twoF_nonneg (z : V4) : 0 ≤ twoF z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)

private lemma cad_cont_path (hX : IsMIQField P X) (ω : Ω) : Continuous (fun θ => X θ ω) :=
  (hX.smooth ω).continuous

private lemma cad_G_cont (hX : IsMIQField P X) (D : ℝ) (ω : Ω) :
    Continuous (fun p : ℝ × Θ => Lam4 (GwQ1.lamOf D p.1) (twoF (X p.2 ω))) := by
  have hl : Continuous fun c : ℝ => GwQ1.lamOf D c := by
    unfold GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have htw : Continuous fun z : V4 => twoF z := by
    unfold twoF; fun_prop
  have hp : Continuous fun p : ℝ × Θ => ((GwQ1.lamOf D p.1, twoF (X p.2 ω)) : ℝ × ℝ) :=
    (hl.comp continuous_fst).prodMk (htw.comp ((cad_cont_path hX ω).comp continuous_snd))
  have h := cbLam4_continuous.comp hp
  rw [Function.comp_def] at h
  exact h

private lemma cad_int_c (D : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ c, ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) y) ∂unifC = ENNReal.ofReal (LamPop D y) := by
  have hl : Continuous fun c : ℝ => GwQ1.lamOf D c := by
    unfold GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have hc : Continuous fun c : ℝ => Lam4 (GwQ1.lamOf D c) y := by
    have hp : Continuous fun c : ℝ => ((GwQ1.lamOf D c, y) : ℝ × ℝ) := hl.prodMk continuous_const
    have h := cbLam4_continuous.comp hp
    rw [Function.comp_def] at h
    exact h
  unfold unifC
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc)
    (Filter.Eventually.of_forall fun c => cbLam4_nonneg (GwQ1.lamOf_nonneg D c) hy)]
  congr 1
  rw [← ca_LamPop_avg D hy, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]


private lemma cad_int_K (φ : Θ → ℝ) (hφ : Continuous φ) (hnn : ∀ θ, 0 ≤ φ θ) :
    ∫⁻ θ, ENNReal.ofReal (φ θ) ∂unifK =
      ENNReal.ofReal (((volume Kbox).toReal)⁻¹ * ∫ θ in Kbox, φ θ) := by
  have hV : 0 < (volume Kbox).toReal := ENNReal.toReal_pos ca_volK_pos.ne' ca_volK_lt_top.ne
  unfold unifK
  rw [lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal
    (hφ.continuousOn.integrableOn_compact ca_Kbox_compact) (Filter.Eventually.of_forall hnn),
    ENNReal.ofReal_mul (inv_nonneg.2 hV.le), ENNReal.ofReal_inv_of_pos hV,
    ENNReal.ofReal_toReal ca_volK_lt_top.ne]
  rfl

theorem ca_inner_avg (hX : IsMIQField P X) (D : ℝ) (ω : Ω) :
    ∫⁻ q : ℝ × Θ × V4, ENNReal.ofReal (Real.exp (∑ i, ampOf D q.1 q.2.2 i * X q.2.1 ω i -
        twoF (ampOf D q.1 q.2.2) / 2)) ∂(unifC.prod (unifK.prod eta4)) =
      ENNReal.ofReal (lrPop D (obs0 X ω)) := by
  have h1 := ca_unifC_prob
  have h2 := ca_unifK_prob
  have h3 := ca_eta4_prob
  set E : ℝ × Θ × V4 → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp (∑ i, ampOf D q.1 q.2.2 i *
      X q.2.1 ω i - twoF (ampOf D q.1 q.2.2) / 2)) with hE
  have hEm : Measurable E := by
    have hq : Measurable (fun q : ℝ × Θ × V4 => ((q.1, q.2.2) : ℝ × V4)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hA : Measurable (fun q : ℝ × Θ × V4 => ampOf D q.1 q.2.2) :=
      by
        have h := (ca_ampOf_meas D).comp hq
        exact h
    have hXm : Measurable (fun q : ℝ × Θ × V4 => X q.2.1 ω) :=
      (cad_cont_path hX ω).measurable.comp (measurable_fst.comp measurable_snd)
    have hsum : Measurable (fun q : ℝ × Θ × V4 => ∑ i, ampOf D q.1 q.2.2 i * X q.2.1 ω i) := by
      apply Finset.measurable_fun_sum
      intro i _
      exact ((measurable_pi_apply i).comp hA).mul ((measurable_pi_apply i).comp hXm)
    have hdiv : Measurable (fun q : ℝ × Θ × V4 => twoF (ampOf D q.1 q.2.2) / 2) :=
      (cad_twoF_meas.comp hA).div_const 2
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hsum.sub hdiv))
  have hsplit : ∫⁻ q, E q ∂(unifC.prod (unifK.prod eta4)) =
      ∫⁻ c, ∫⁻ θ, ∫⁻ z, E (c, θ, z) ∂eta4 ∂unifK ∂unifC := by
    rw [lintegral_prod _ hEm.aemeasurable]
    refine lintegral_congr (fun c => ?_)
    have : Measurable (fun r : Θ × V4 => E (c, r)) := hEm.comp measurable_prodMk_left
    rw [lintegral_prod _ this.aemeasurable]
  rw [hsplit]
  have hz : ∀ c θ, ∫⁻ z, E (c, θ, z) ∂eta4 =
      ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) (twoF (X θ ω))) := fun c θ => cad_z D c (X θ ω)
  simp_rw [hz]
  have hGm : Measurable (fun p : ℝ × Θ => ENNReal.ofReal (Lam4 (GwQ1.lamOf D p.1) (twoF (X p.2 ω)))) :=
    ENNReal.measurable_ofReal.comp (cad_G_cont hX D ω).measurable
  rw [lintegral_lintegral_swap hGm.aemeasurable]
  have hc : ∀ θ, ∫⁻ c, ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) (twoF (X θ ω))) ∂unifC =
      ENNReal.ofReal (LamPop D (twoF (X θ ω))) := fun θ => cad_int_c D (cad_twoF_nonneg _)
  simp_rw [hc]
  have hcont : Continuous fun θ => LamPop D (twoF (X θ ω)) := by
    have htw : Continuous fun z : V4 => twoF z := by
      unfold twoF; fun_prop
    exact (ca_LamPop_cont D).comp (htw.comp (cad_cont_path hX ω))
  rw [cad_int_K _ hcont (fun θ => ca_LamPop_nonneg D (cad_twoF_nonneg _))]
  congr 2
  refine setIntegral_congr_fun ca_Kbox_measurable fun θ hθ => ?_
  simp [obs0, Set.indicator_of_mem hθ]


theorem ca_density_fix (hX : IsMIQField P X) (D : ℝ) :
    ∃ f : Obs → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧ (∀ ω, f (obs0 X ω) = lrPop D (obs0 X ω)) ∧
      popLaw P X D = (nullLaw P X).withDensity (fun y => ENNReal.ofReal (f y)) := by
  obtain ⟨f, hfm, hf0, hfeq⟩ := ca_lr_measurable D
  have htw : Continuous fun z : V4 => twoF z := by
    unfold twoF; fun_prop
  have hcont : ∀ ω, ContinuousOn (obs0 X ω) Kbox := by
    intro ω
    have : Continuous fun θ => twoF (X θ ω) := htw.comp (cad_cont_path hX ω)
    exact this.continuousOn.congr (fun θ hθ => by simp [obs0, Set.indicator_of_mem hθ])
  have hnn : ∀ ω, ∀ θ ∈ Kbox, 0 ≤ obs0 X ω θ := by
    intro ω θ hθ
    simp [obs0, Set.indicator_of_mem hθ, cad_twoF_nonneg]
  have hpt : ∀ ω, f (obs0 X ω) = lrPop D (obs0 X ω) := fun ω => hfeq _ (hcont ω) (hnn ω)
  refine ⟨f, hfm, hf0, hpt, ?_⟩
  refine Measure.ext fun S hS => ?_
  rw [ca_popLaw_apply hX D S hS, withDensity_apply _ hS]
  unfold nullLaw
  have hm : Measurable (fun y : Obs => ENNReal.ofReal (f y)) := ENNReal.measurable_ofReal.comp hfm
  rw [setLIntegral_map (f := fun y : Obs => ENNReal.ofReal (f y)) hS hm (ca_obs0_meas hX)]
  refine setLIntegral_congr_fun (ca_obs0_meas hX hS) fun ω _ => ?_
  rw [ca_inner_avg hX D ω, hpt ω]

end GwPaper.Cr
