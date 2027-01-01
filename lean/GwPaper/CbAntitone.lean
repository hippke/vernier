-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbInnerLR
import GwPaper.CbPathLaw
import GwPaper.CbCondExp
import GwPaper.CaMain
import GwPaper.CaObsMeas

/-!
# Cb: assembly of `cb_power_antitone` (garbling + conditional expectation on the 2F field)

Statement identical to the frozen `cb_power_antitone` (CbMain closes it by `exact`).
Source: the U5 correlated-field notes, Lemma I5 (garbling), here carried out on the 2F-field observation.

## Mathematics
For `D = D'` take `ψ' = ψ`. For `D < D'`, `a = D/D'`, `b = √(1-a²)`: on `(Ω × Ω, P ⊗ P)` put `Z(ω,ω') = X(ω)`
and `X̃ = a X(ω) + b X(ω')` (`cbGarb`), an M_IQ field (`cbGarb_isMIQ`). Define `ψ'` as the conditional
expectation of `ψ(obs0 Z)` given `obs0 X̃` (`cb_condExp_obs` with `S = obs0 X̃`, `T = ψ ∘ obs0 X ∘ Prod.fst`,
`B = 1`): a test. Then (with `f_D`, `f_{D'}` the densities of `ca_density`):
* size: `∫ ψ' d nullLaw P X = ∫ ψ' d nullLaw (P⊗P) X̃` (`cb_nullLaw_eq`) `= ∫ ψ(obs0 X(ω)) d(P⊗P)` (`χ = 1`)
  `= size P X ψ` (marginal of the product);
* power: `power P X D ψ' = ∫⁻ ofReal ψ' · ofReal f_D d nullLaw (P⊗P) X̃` (`ca_density`, `cb_nullLaw_eq`)
  `= ∫⁻ ofReal ψ(obs0 X(ω)) · ofReal f_D(obs0 X̃(ω,ω')) d(P⊗P)` (`χ = ofReal ∘ f_D`)
  `= ∫⁻ ofReal ψ(obs0 X(ω)) · ofReal lrPop_D(obs0 X̃(ω,ω'))` (`f_D = lrPop_D` a.e. under `nullLaw (P⊗P) X̃`,
  transported by `ae_of_ae_map`) `= ∫⁻_ω ofReal ψ(obs0 X ω) ∫⁻_ω' ofReal lrPop_D(..) dP dP` (`lintegral_prod`,
  `lintegral_const_mul`) `= ∫⁻ ofReal ψ(obs0 X ω) ofReal lrPop_{D'}(obs0 X ω) dP` (`cbInnerLR`)
  `= ∫⁻ ofReal ψ · ofReal f_{D'} d nullLaw P X = power P X D' ψ`. So in fact equality holds.

## Proof plan (Lean)
1. `rcases hDD.eq_or_lt with rfl | hlt`; equality case `⟨ψ, hψ, le_rfl, le_rfl⟩`.
2. `haveI := hX.isProb`; `hX₂ := cbGarb_isMIQ hX hab`; `S := obs0 X̃` measurable (`cbObs0_measurable hX₂.meas`);
   `T q := ψ (obs0 X q.1)`, measurable (`hψ.1.comp ((cbObs0_measurable hX.meas).comp measurable_fst)`), in `[0,1]`.
3. `obtain ⟨ψ', hψ'm, hψ'B, hψ'⟩ := cb_condExp_obs (P.prod P) hS hT zero_le_one ..`; `IsStatisticalTest ψ'`
   is `⟨hψ'm, fun y => ⟨(hψ'B y).1, (hψ'B y).2⟩⟩`.
4. Real integrals ↔ lintegrals: for a test `φ` and a probability measure, `∫ φ = (∫⁻ ofReal φ).toReal`
   (`integral_eq_lintegral_of_nonneg_ae`); for the power use `power = ∫ ψ d(μ.withDensity ofReal f)`
   and `lintegral_withDensity_eq_lintegral_mul` (all functions non-negative, so no integrability side goals
   except finiteness, which follows from `popLaw` being a probability measure, `ca_popLaw_isProb`).
5. `nullLaw (P.prod P) X̃ = nullLaw P X` by `cb_nullLaw_eq hX₂ hX`; note `nullLaw (P.prod P) X̃ = (P.prod P).map S`
   by definition.
6. Size and power chains as in "Mathematics"; the `lrPop` a.e. replacement uses
   `ae_of_ae_map hS.aemeasurable (hfae transported by the nullLaw equality)`; measurability of
   `q ↦ lrPop D (obs0 X̃ q)` by `cbLrPop_obs0` + `cbAvg_measurable (cbGarb_meas_uncurry hX hab)
   (cbLamPop_continuous D).measurable`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

/-- The map `(c, θ₀, z, x) ↦` observation of the path `x` plus the signal (on the path space). -/
private def cbAntH (D : ℝ) (q : ℝ × Θ × V4 × (Θ → V4)) : Obs :=
  Kbox.indicator fun θ => twoF (q.2.2.2 θ + sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ)

private lemma cbAntH_measurable (D : ℝ) : Measurable (cbAntH D) := by
  refine Measurable.of_eval (fun θ => ?_)
  by_cases hθ : θ ∈ Kbox
  · have : (fun q : ℝ × Θ × V4 × (Θ → V4) => (cbAntH D q : Obs) θ)
        = fun q => twoF (q.2.2.2 θ + sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) := by
      funext q; unfold cbAntH; rw [Set.indicator_of_mem hθ]
    rw [this]
    have hA : Measurable (fun q : ℝ × Θ × V4 × (Θ → V4) => ampOf D q.1 q.2.2.1) := by
      have h1 : Measurable (fun q : ℝ × Θ × V4 × (Θ → V4) => (q.1, q.2.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have h2 : Measurable ((fun p : ℝ × V4 => ampOf D p.1 p.2) ∘
          (fun q : ℝ × Θ × V4 × (Θ → V4) => (q.1, q.2.2.1))) := (ca_ampOf_meas D).comp h1
      exact h2
    have hθ0 : Measurable (fun q : ℝ × Θ × V4 × (Θ → V4) => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hSig : Measurable
        (fun q : ℝ × Θ × V4 × (Θ → V4) => sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) := by
      refine Measurable.of_eval (fun i => ?_)
      unfold sigMean Matrix.mulVec dotProduct
      refine Finset.measurable_sum _ (fun j _ => ?_)
      have hc : Continuous (fun θ₀ : Θ => Rcov (gam (θ₀ - θ)) i j) :=
        (ca_Rcov_contDiff 0 i j).continuous.comp (continuous_id.sub continuous_const)
      exact (hc.measurable.comp hθ0).mul ((measurable_pi_apply j).comp hA)
    have hXθ : Measurable (fun q : ℝ × Θ × V4 × (Θ → V4) => q.2.2.2 θ) :=
      (measurable_pi_apply θ).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hsum := hXθ.add hSig
    unfold twoF
    exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hsum).pow_const 2)
  · have : (fun q : ℝ × Θ × V4 × (Θ → V4) => (cbAntH D q : Obs) θ) = fun _ => 0 := by
      funext q; unfold cbAntH; rw [Set.indicator_of_notMem hθ]
    rw [this]
    exact measurable_const

/-- The population law through the path law. -/
private lemma cbAnt_popLaw_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) (D : ℝ) :
    popLaw P X D = (unifC.prod (unifK.prod (eta4.prod (P.map (cbPath X))))).map (cbAntH D) := by
  have := hX.isProb
  have : IsProbabilityMeasure eta4 := by unfold eta4; infer_instance
  have : SFinite unifK := by unfold unifK; infer_instance
  have hp : Measurable (cbPath X) := cbPath_measurable hX.meas
  have e1 : eta4.prod (P.map (cbPath X)) = (eta4.prod P).map (Prod.map id (cbPath X)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hp, Measure.map_id]
  have e2 : unifK.prod ((eta4.prod P).map (Prod.map id (cbPath X))) =
      (unifK.prod (eta4.prod P)).map (Prod.map id (Prod.map id (cbPath X))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hp), Measure.map_id]
  have e3 : unifC.prod ((unifK.prod (eta4.prod P)).map (Prod.map id (Prod.map id (cbPath X)))) =
      (unifC.prod (unifK.prod (eta4.prod P))).map
        (Prod.map id (Prod.map id (Prod.map id (cbPath X)))) := by
    rw [← Measure.map_prod_map _ _ measurable_id
      (measurable_id.prodMap (measurable_id.prodMap hp)), Measure.map_id]
  rw [e1, e2, e3, Measure.map_map (cbAntH_measurable D)
    (measurable_id.prodMap (measurable_id.prodMap (measurable_id.prodMap hp)))]
  rfl

/-- The population law depends only on the law of the field. -/
private lemma cbAnt_popLaw_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Θ → Ω₁ → V4} {X₂ : Θ → Ω₂ → V4}
    (h₁ : IsMIQField P₁ X₁) (h₂ : IsMIQField P₂ X₂) (D : ℝ) :
    popLaw P₁ X₁ D = popLaw P₂ X₂ D := by
  rw [cbAnt_popLaw_path h₁, cbAnt_popLaw_path h₂, cb_pathLaw_eq h₁ h₂]

/-- Real integral of a test as a lintegral. -/
private lemma cbAnt_int_test {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {φ : Y → ℝ}
    (hφ : TauCeti.IsStatisticalTest φ) :
    ∫ y, φ y ∂μ = (∫⁻ y, ENNReal.ofReal (φ y) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => (hφ.2 y).1)
    hφ.1.aestronglyMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cbAntitone_main (hX : IsMIQField P X) {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    {ψ : Obs → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    ∃ ψ' : Obs → ℝ, TauCeti.IsStatisticalTest ψ' ∧ size P X ψ' ≤ size P X ψ ∧
      power P X D' ψ ≤ power P X D ψ' := by
  rcases hDD.eq_or_lt with rfl | hlt
  · exact ⟨ψ, hψ, le_rfl, le_rfl⟩
  have := hX.isProb
  have hD' : 0 < D' := hD.trans hlt
  have ha0 : 0 < D / D' := div_pos hD hD'
  have ha1 : D / D' < 1 := (div_lt_one hD').2 hlt
  have h1a : 0 < 1 - (D / D') ^ 2 := by nlinarith
  have hab : (D / D') ^ 2 + Real.sqrt (1 - (D / D') ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1a.le]; ring
  set Xt := cbGarb (D / D') (Real.sqrt (1 - (D / D') ^ 2)) X with hXt
  have hX₂ : IsMIQField (P.prod P) Xt := cbGarb_isMIQ hX hab
  have hS : Measurable (obs0 Xt) := cbObs0_measurable hX₂.meas
  have hO : Measurable (obs0 X) := cbObs0_measurable hX.meas
  have hT : Measurable fun q : Ω × Ω => ψ (obs0 X q.1) := hψ.1.comp (hO.comp measurable_fst)
  obtain ⟨ψ', hψ'm, hψ'B, hψ'⟩ := cb_condExp_obs (P.prod P) hS hT zero_le_one
    (fun q => (hψ.2 _).1) (fun q => (hψ.2 _).2)
  have hψ't : TauCeti.IsStatisticalTest ψ' := ⟨hψ'm, fun y => ⟨(hψ'B y).1, (hψ'B y).2⟩⟩
  have hnull : (P.prod P).map (obs0 Xt) = nullLaw P X := cb_nullLaw_eq hX₂ hX
  have hψE : Measurable fun y => ENNReal.ofReal (ψ y) := hψ.1.ennreal_ofReal
  refine ⟨ψ', hψ't, le_of_eq ?_, le_of_eq ?_⟩
  · -- size
    unfold size
    rw [cbAnt_int_test _ hψ't, cbAnt_int_test _ hψ]
    congr 1
    calc ∫⁻ y, ENNReal.ofReal (ψ' y) ∂nullLaw P X
        = ∫⁻ y, ENNReal.ofReal (ψ' y) * (fun _ => (1 : ℝ≥0∞)) y ∂((P.prod P).map (obs0 Xt)) := by
          rw [hnull]; simp only [mul_one]
      _ = ∫⁻ q, ENNReal.ofReal (ψ (obs0 X q.1)) * (fun _ => (1 : ℝ≥0∞)) (obs0 Xt q) ∂(P.prod P) :=
          hψ' _ measurable_const
      _ = ∫⁻ q, ENNReal.ofReal (ψ (obs0 X q.1)) ∂(P.prod P) := by simp only [mul_one]
      _ = ∫⁻ ω, ENNReal.ofReal (ψ (obs0 X ω)) ∂P := by
          rw [lintegral_prod (fun q : Ω × Ω => ENNReal.ofReal (ψ (obs0 X q.1)))
            (hψE.comp (hO.comp measurable_fst)).aemeasurable]
          simp only [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ y, ENNReal.ofReal (ψ y) ∂nullLaw P X := (lintegral_map hψE hO).symm
  · -- power
    obtain ⟨f₃, hf₃m, -, hf₃eq, hpop3⟩ := ca_density hX hD'
    obtain ⟨f₂, hf₂m, -, hf₂eq, hpop2⟩ := ca_density hX₂ hD
    have hf₂E : Measurable fun y => ENNReal.ofReal (f₂ y) := hf₂m.ennreal_ofReal
    have hf₃E : Measurable fun y => ENNReal.ofReal (f₃ y) := hf₃m.ennreal_ofReal
    unfold power
    rw [cbAnt_int_test _ hψ't, cbAnt_int_test _ hψ, cbAnt_popLaw_eq hX hX₂ D, hpop2, hpop3,
      lintegral_withDensity_eq_lintegral_mul _ hf₂E hψ'm.ennreal_ofReal,
      lintegral_withDensity_eq_lintegral_mul _ hf₃E hψE]
    congr 1
    have hinner : ∀ ω, ∫⁻ ω', ENNReal.ofReal (f₂ (obs0 Xt (ω, ω'))) ∂P =
        ENNReal.ofReal (f₃ (obs0 X ω)) := by
      intro ω
      rw [hf₃eq ω]
      simp_rw [hf₂eq]
      exact cbInnerLR hX hD hlt ω
    symm
    calc ∫⁻ y, ((fun y => ENNReal.ofReal (f₂ y)) * fun y => ENNReal.ofReal (ψ' y)) y
          ∂nullLaw (P.prod P) Xt
        = ∫⁻ y, ENNReal.ofReal (ψ' y) * (fun y => ENNReal.ofReal (f₂ y)) y
            ∂((P.prod P).map (obs0 Xt)) := by
          refine lintegral_congr fun y => ?_
          simp only [Pi.mul_apply]; rw [mul_comm]
      _ = ∫⁻ q, ENNReal.ofReal (ψ (obs0 X q.1)) * (fun y => ENNReal.ofReal (f₂ y)) (obs0 Xt q)
            ∂(P.prod P) := hψ' _ hf₂E
      _ = ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (ψ (obs0 X ω)) * ENNReal.ofReal (f₂ (obs0 Xt (ω, ω'))) ∂P ∂P :=
          lintegral_prod _ ((hψE.comp (hO.comp measurable_fst)).mul (hf₂E.comp hS)).aemeasurable
      _ = ∫⁻ ω, ENNReal.ofReal (ψ (obs0 X ω)) * ENNReal.ofReal (f₃ (obs0 X ω)) ∂P := by
          refine lintegral_congr fun ω => ?_
          have hm : Measurable fun ω' => ENNReal.ofReal (f₂ (obs0 Xt (ω, ω'))) :=
            hf₂E.comp (hS.comp measurable_prodMk_left)
          rw [lintegral_const_mul _ hm, hinner ω]
      _ = ∫⁻ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (f₃ y) ∂nullLaw P X :=
          (lintegral_map (hψE.mul hf₃E) hO).symm
      _ = ∫⁻ y, ((fun y => ENNReal.ofReal (f₃ y)) * fun y => ENNReal.ofReal (ψ y)) y
            ∂nullLaw P X := by
          refine lintegral_congr fun y => ?_
          simp only [Pi.mul_apply]; rw [mul_comm]

end GwPaper.Cr
