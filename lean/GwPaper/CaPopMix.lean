-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaPopCond
import GwPaper.CaNullPop

/-!
# Ca: the population law as a mixture of the conditional laws, exchanged with the null expectation

**Plan.** `popLaw P X D S = (unifC.prod (unifK.prod (eta4.prod P))) (F ⁻¹' S)` (`Measure.map_apply`,
`ca_obs1_meas`) `= ∫⁻ c ∫⁻ θ₀ ∫⁻ z P{obs1 X θ₀ (ampOf D c z) ∈ S}` (`Measure.prod_apply` three times, or
`lintegral_prod` with indicator functions) `= ∫⁻ c ∫⁻ θ₀ ∫⁻ z ∫⁻_{obs0 ∈ S} e(c,θ₀,z,ω) dP` (`ca_obs1_law`);
regroup `(c, θ₀, z)` as one product variable (`lintegral_prod` backwards) and exchange with `ω`
(`lintegral_lintegral_swap`; joint measurability of `e` from `ca_X_jointMeas`, `ca_ampOf_meas`). About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private theorem capm_E_meas (hX : IsMIQField P X) (D : ℝ) :
    Measurable (fun p : (ℝ × Θ × V4) × Ω => ENNReal.ofReal (Real.exp (∑ i, ampOf D p.1.1 p.1.2.2 i *
      X p.1.2.1 p.2 i - twoF (ampOf D p.1.1 p.1.2.2) / 2))) := by
  have hA : Measurable (fun p : (ℝ × Θ × V4) × Ω => ampOf D p.1.1 p.1.2.2) :=
  by
    have h1 : Measurable (fun p : (ℝ × Θ × V4) × Ω => (p.1.1, p.1.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have h2 : Measurable ((fun p : ℝ × V4 => ampOf D p.1 p.2) ∘
        (fun p : (ℝ × Θ × V4) × Ω => (p.1.1, p.1.2.2))) := (ca_ampOf_meas D).comp h1
    exact h2
  have hXm : Measurable (fun p : (ℝ × Θ × V4) × Ω => X p.1.2.1 p.2) :=
    (ca_X_jointMeas hX).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have htwoF : Measurable (fun z : V4 => twoF z) := by
    unfold twoF
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)
  have hs1 : Measurable (fun p : (ℝ × Θ × V4) × Ω => ∑ i, ampOf D p.1.1 p.1.2.2 i * X p.1.2.1 p.2 i) := by
    refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
    exact ((measurable_pi_apply i).comp hA).mul ((measurable_pi_apply i).comp hXm)
  have hs2 : Measurable (fun p : (ℝ × Θ × V4) × Ω => twoF (ampOf D p.1.1 p.1.2.2) / 2) :=
    (htwoF.comp hA).div_const 2
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hs1.sub hs2))

theorem ca_popLaw_apply (hX : IsMIQField P X) (D : ℝ) (S : Set Obs) (hS : MeasurableSet S) :
    popLaw P X D S =
      ∫⁻ ω in {ω | obs0 X ω ∈ S},
        ∫⁻ q : ℝ × Θ × V4, ENNReal.ofReal (Real.exp (∑ i, ampOf D q.1 q.2.2 i * X q.2.1 ω i -
          twoF (ampOf D q.1 q.2.2) / 2)) ∂(unifC.prod (unifK.prod eta4)) ∂P := by
  have hP := hX.isProb
  have h1 := ca_unifC_prob
  have h2 := ca_unifK_prob
  have h3 := ca_eta4_prob
  set E : (ℝ × Θ × V4) × Ω → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (∑ i, ampOf D p.1.1 p.1.2.2 i *
      X p.1.2.1 p.2 i - twoF (ampOf D p.1.1 p.1.2.2) / 2)) with hE
  have hEm : Measurable E := capm_E_meas hX D
  have hF := ca_obs1_meas hX D
  have hT : MeasurableSet ((fun q : ℝ × Θ × V4 × Ω =>
      obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2) ⁻¹' S) := hF hS
  have hobs : MeasurableSet {ω | obs0 X ω ∈ S} := ca_obs0_meas hX hS
  unfold popLaw
  rw [Measure.map_apply hF hS]
  set T := ((fun q : ℝ × Θ × V4 × Ω =>
      obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2) ⁻¹' S) with hTdef
  have hmu : (unifC.prod (unifK.prod (eta4.prod P))) T =
      ∫⁻ c, ∫⁻ θ, ∫⁻ z, P {ω | (c, θ, z, ω) ∈ T} ∂eta4 ∂unifK ∂unifC := by
    rw [Measure.prod_apply hT]
    refine lintegral_congr (fun c => ?_)
    have hTc : MeasurableSet (Prod.mk c ⁻¹' T) := measurable_prodMk_left hT
    rw [Measure.prod_apply hTc]
    refine lintegral_congr (fun θ => ?_)
    have hTθ : MeasurableSet (Prod.mk θ ⁻¹' (Prod.mk c ⁻¹' T)) := measurable_prodMk_left hTc
    rw [Measure.prod_apply hTθ]
    rfl
  rw [hmu]
  have hlaw : ∀ c θ z, P {ω | (c, θ, z, ω) ∈ T} =
      ∫⁻ ω in {ω | obs0 X ω ∈ S}, E ((c, θ, z), ω) ∂P := by
    intro c θ z
    exact ca_obs1_law hX θ (ampOf D c z) S hS
  simp_rw [hlaw]
  -- now swap
  have hsplit : ∀ g : ℝ × Θ × V4 → ℝ≥0∞, Measurable g →
      ∫⁻ q, g q ∂(unifC.prod (unifK.prod eta4)) =
        ∫⁻ c, ∫⁻ θ, ∫⁻ z, g (c, θ, z) ∂eta4 ∂unifK ∂unifC := by
    intro g hg
    rw [lintegral_prod _ hg.aemeasurable]
    refine lintegral_congr (fun c => ?_)
    have : Measurable (fun r : Θ × V4 => g (c, r)) := hg.comp measurable_prodMk_left
    rw [lintegral_prod _ this.aemeasurable]
  have hg1 : Measurable (fun q : ℝ × Θ × V4 => ∫⁻ ω in {ω | obs0 X ω ∈ S}, E (q, ω) ∂P) :=
    Measurable.lintegral_prod_right' (f := E) hEm
  rw [← hsplit _ hg1]
  rw [lintegral_lintegral_swap (hEm.aemeasurable)]

end GwPaper.Cr
