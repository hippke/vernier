-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpCrInv
import GwPaper.OpCrMeas
import GwPaper.OpPrior
import GwPaper.CaKvol

/-!
# OpCrTransfer: the physical and the isotropic population give the same law of the 2F field

## Proof plan
`ext S hS`. Both sides are `Measure.map` of a product measure by a measurable map (`op_physPop_measurable`,
`op_isoPop_measurable`); `Measure.map_apply`, then `Measure.prod_apply` three times (Tonelli,
`MeasureTheory.Measure.prod_apply` / `lintegral_prod`) to reach
`∫⁻ c ∂unifC, ∫⁻ θ₀ ∂unifK, ∫⁻ q ∂(physDir | eta4), P {ω | obs1 X θ₀ (amp c q) ω ∈ S}`.
The innermost value is `P.map (obs1 X θ₀ A) S` (`Measure.map_apply` with `op_obs1_measurable` sliced), and by
`op_obs1_law_radial` it equals `F c θ₀ := P.map (obs1 X θ₀ (√(lamOf D c) • e₀)) S` whenever `∑ A i² = lamOf D c`:
* physical: `∑ (√R • physAmp c q)² = R g(c) = lamOf D c` for every `q` (`op_physAmp_normSq`, `Real.sq_sqrt (Rdepth_nonneg)`);
* isotropic: `∑ (ampOf D c z)² = lamOf D c` for `z ≠ 0` (`Cr.unitDir` has norm 1), and `{0}` is `eta4`-null (as in
  `OpIsoSphere`), so the integrand is a.e. `F c θ₀` (`lintegral_congr_ae`).
Integrating a constant over the probability measures `physDir` and `eta4` (`lintegral_const`, `measure_univ`) gives
`∫⁻ c ∫⁻ θ₀ F c θ₀` on both sides.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma opt_eta4_zero : Cr.eta4 {(0 : Cr.V4)} = 0 := by
  have : ({(0 : Cr.V4)} : Set Cr.V4) = Set.univ.pi (fun _ : Fin 4 => ({0} : Set ℝ)) := by
    ext z; simp [funext_iff]
  rw [this]
  unfold Cr.eta4
  rw [Measure.pi_pi]
  have h : gaussianReal 0 1 {(0:ℝ)} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  simp [h]

private lemma opt_twoF_eq_zero {z : Cr.V4} (h : Cr.twoF z = 0) : z = 0 := by
  unfold Cr.twoF at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).1 h i (Finset.mem_univ i)
  simpa using this

/-- Triple Tonelli for a product `μ₁ × (μ₂ × (ν × P))`. -/
private lemma opt_prod_apply {Ω Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Q) [IsProbabilityMeasure ν]
    (T : Set (ℝ × Cr.Θ × Q × Ω)) (hT : MeasurableSet T) :
    (Cr.unifC.prod (Cr.unifK.prod (ν.prod P))) T =
      ∫⁻ c, ∫⁻ θ, ∫⁻ q, P {ω | (c, θ, q, ω) ∈ T} ∂ν ∂Cr.unifK ∂Cr.unifC := by
  have := Cr.ca_unifC_prob
  have := Cr.ca_unifK_prob
  rw [Measure.prod_apply hT]
  refine lintegral_congr (fun c => ?_)
  have hTc : MeasurableSet (Prod.mk c ⁻¹' T) := measurable_prodMk_left hT
  rw [Measure.prod_apply hTc]
  refine lintegral_congr (fun θ => ?_)
  have hTθ : MeasurableSet (Prod.mk θ ⁻¹' (Prod.mk c ⁻¹' T)) := measurable_prodMk_left hTc
  rw [Measure.prod_apply hTθ]
  rfl

theorem op_physPopLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (D : ℝ) : physPopLaw P X D = Cr.popLaw P X D := by
  have := hX.isProb
  have := Cr.ca_unifC_prob
  have := Cr.ca_unifK_prob
  have := Cr.ca_eta4_prob
  refine Measure.ext fun S hS => ?_
  -- the common inner value
  set F : ℝ → Cr.Θ → ℝ≥0∞ := fun c θ₀ =>
    P.map (Cr.obs1 X θ₀ (Real.sqrt (GwQ1.lamOf D c) • (Pi.single (0 : Fin 4) (1 : ℝ) : V4))) S with hF
  have hobs : ∀ (θ : Cr.Θ) (A : V4), Measurable (Cr.obs1 X θ A) := by
    intro θ A
    have : Cr.obs1 X θ A = (fun q : Cr.Θ × V4 × Ω => Cr.obs1 X q.1 q.2.1 q.2.2) ∘
        (fun ω => (θ, A, ω)) := rfl
    rw [this]
    exact (op_obs1_measurable hX).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have key : ∀ (c : ℝ) (θ : Cr.Θ) (A : V4), ∑ i, A i ^ 2 = GwQ1.lamOf D c →
      P {ω | Cr.obs1 X θ A ω ∈ S} = F c θ := by
    intro c θ A hA
    have h1 : P {ω | Cr.obs1 X θ A ω ∈ S} = P.map (Cr.obs1 X θ A) S := by
      rw [Measure.map_apply (hobs θ A) hS]; rfl
    rw [h1, op_obs1_law_radial hX θ A, hA]
  -- left side
  have hL : physPopLaw P X D S = ∫⁻ c, ∫⁻ θ, F c θ ∂Cr.unifK ∂Cr.unifC := by
    unfold physPopLaw
    rw [Measure.map_apply (op_physPop_measurable hX D) hS]
    rw [opt_prod_apply P physDir _ ((op_physPop_measurable hX D) hS)]
    refine lintegral_congr fun c => lintegral_congr fun θ => ?_
    have : ∀ q : Bool × ℝ × ℝ,
        P {ω | (c, θ, q, ω) ∈ (fun q : ℝ × Cr.Θ × (Bool × ℝ × ℝ) × Ω =>
          Cr.obs1 X q.2.1 (Real.sqrt (GwQ1.Rdepth D) • physAmp q.1 q.2.2.1) q.2.2.2) ⁻¹' S} = F c θ := by
      intro q
      have hR := GwQ1.Rdepth_nonneg D
      have hs : ∑ i, (Real.sqrt (GwQ1.Rdepth D) • physAmp c q) i ^ 2 = GwQ1.lamOf D c := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, Real.sq_sqrt hR, op_physAmp_normSq]
        unfold GwQ1.lamOf
        rfl
      have hk := key c θ (Real.sqrt (GwQ1.Rdepth D) • physAmp c q) hs
      refine Eq.trans ?_ hk
      congr 1
    simp_rw [this]
    simp
  have hR : Cr.popLaw P X D S = ∫⁻ c, ∫⁻ θ, F c θ ∂Cr.unifK ∂Cr.unifC := by
    unfold Cr.popLaw
    rw [Measure.map_apply (op_isoPop_measurable hX D) hS]
    rw [opt_prod_apply P Cr.eta4 _ ((op_isoPop_measurable hX D) hS)]
    refine lintegral_congr fun c => lintegral_congr fun θ => ?_
    have h0 : ∀ᵐ z ∂Cr.eta4, z ≠ 0 := by
      rw [ae_iff]; simpa using opt_eta4_zero
    have : ∀ᵐ z ∂Cr.eta4,
        P {ω | (c, θ, z, ω) ∈ (fun q : ℝ × Cr.Θ × V4 × Ω =>
          Cr.obs1 X q.2.1 (Cr.ampOf D q.1 q.2.2.1) q.2.2.2) ⁻¹' S} = F c θ := by
      filter_upwards [h0] with z hz
      have hz2 : Cr.twoF z ≠ 0 := fun h => hz (opt_twoF_eq_zero h)
      have hpos : 0 < Cr.twoF z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (z i)) (Ne.symm hz2)
      have hl := GwQ1.lamOf_nonneg D c
      have h1 : ∑ i, Cr.unitDir z i ^ 2 = 1 := by
        change Cr.twoF (Cr.unitDir z) = 1
        unfold Cr.unitDir Cr.twoF at *
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le]
        field_simp
      have hs : ∑ i, (Cr.ampOf D c z) i ^ 2 = GwQ1.lamOf D c := by
        simp only [Cr.ampOf, Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, Real.sq_sqrt hl, h1, mul_one]
      have hk := key c θ (Cr.ampOf D c z) hs
      refine Eq.trans ?_ hk
      congr 1
    rw [lintegral_congr_ae this]
    simp
  rw [hL, hR]

end GwPaper.Op
