-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpRot4
import GwPaper.OpChi2Two

/-!
# OpChi2Pair: under `N(0, I₄)` the circular powers are independent χ²₂

`∫ F (circR z) (circL z) dμn 4 = ∫_{u>0} ∫_{v>0} F u v ρ₂(u) ρ₂(v)` for measurable `F` bounded on the quadrant.

## Proof plan
`op_rot4_gauss` and `op_rot4_circ`: the integral equals `∫ F (w0² + w1²) (w2² + w3²) dμn 4`. Split `μn 4` as the product of
the laws of `(w0, w1)` and `(w2, w3)` (`MeasureTheory.measurePreserving_piFinTwo`/`Fin.consEquiv`-type splitting, or
`Measure.pi` over `Fin 4 ≃ Fin 2 × Fin 2`: `MeasureTheory.measurePreserving_piCongrLeft`, `measurePreserving_pi_prod`);
apply `op_chi2_two` to each pair (`integral_map`, `integral_withDensity_eq_integral_smul` /
`integral_withDensity_eq_integral_toReal_smul`), Fubini (`integral_prod`; integrable since `F` is bounded on the quadrant and
the measures are finite).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma split4 (H : V4 → ℝ) :
    ∫ w, H w ∂GWCeiling.Q10.μn 4 =
      ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), H ![p.1 0, p.1 1, p.2 0, p.2 1]
        ∂(GWCeiling.Q10.μn 2).prod (GWCeiling.Q10.μn 2) := by
  have hmp := (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin 2 ⊕ Fin 2 => ℝ) (fun _ => gaussianReal 0 1)).trans
    (MeasureTheory.measurePreserving_piCongrLeft (α := fun _ : Fin (2+2) => ℝ)
      (fun _ => gaussianReal 0 1) finSumFinEquiv)
  have h := hmp.integral_comp' (g := H)
  rw [← h]
  congr 1
  funext p
  congr 1
  funext i
  have key : ∀ (x : Fin 2 ⊕ Fin 2 → ℝ) (j : Fin 2 ⊕ Fin 2),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (2+2) => ℝ) finSumFinEquiv) x (finSumFinEquiv j) = x j := by
    intro x j
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  have e0 : ∀ x : Fin 2 ⊕ Fin 2 → ℝ, ∀ i : Fin 2, (MeasurableEquiv.piCongrLeft (fun _ : Fin (2+2) => ℝ) finSumFinEquiv) x (Fin.castAdd 2 i) = x (Sum.inl i) := fun x i => key x (Sum.inl i)
  have e1 : ∀ x : Fin 2 ⊕ Fin 2 → ℝ, ∀ i : Fin 2, (MeasurableEquiv.piCongrLeft (fun _ : Fin (2+2) => ℝ) finSumFinEquiv) x (Fin.natAdd 2 i) = x (Sum.inr i) := fun x i => key x (Sum.inr i)
  rw [MeasurableEquiv.trans_apply]
  fin_cases i
  · exact e0 ((MeasurableEquiv.sumPiEquivProdPi fun x => ℝ).symm p) 0
  · exact e0 ((MeasurableEquiv.sumPiEquivProdPi fun x => ℝ).symm p) 1
  · exact e1 ((MeasurableEquiv.sumPiEquivProdPi fun x => ℝ).symm p) 0
  · exact e1 ((MeasurableEquiv.sumPiEquivProdPi fun x => ℝ).symm p) 1


private def S2 (a : Fin 2 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2

private lemma S2_meas : Measurable S2 := by unfold S2; fun_prop

private lemma rho2_nonneg (u : ℝ) : 0 ≤ rho2 u := by unfold rho2; positivity

private lemma rho2_meas : Measurable rho2 := by unfold rho2; fun_prop

private lemma law_S2 : (GWCeiling.Q10.μn 2).map S2 =
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (rho2 u)) := by
  rw [← op_chi2_two]
  have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have h1 : S2 = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ∘ (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ) := by
    funext x
    simp [S2, MeasurableEquiv.piFinTwo_apply]
  rw [h1, ← Measure.map_map hmeas (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ).measurable]
  congr 1
  exact hmp.map_eq

theorem op_chi2_pair (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F)) (B : ℝ)
    (hB : ∀ u v, 0 ≤ u → 0 ≤ v → |F u v| ≤ B) :
    ∫ z, F (circR z) (circL z) ∂GWCeiling.Q10.μn 4 =
      ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F u v * rho2 u * rho2 v := by
  set ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (rho2 u)) with hν
  have : IsProbabilityMeasure ν := by
    rw [hν, ← law_S2]; exact (Measure.isProbabilityMeasure_map_iff S2_meas.aemeasurable).2 inferInstance
  have hFm : Measurable (fun q : ℝ × ℝ => F q.1 q.2) := hF
  -- step A
  set H : V4 → ℝ := fun w => F (w 0 ^ 2 + w 1 ^ 2) (w 2 ^ 2 + w 3 ^ 2) with hH
  have hHm : Measurable H := by
    have : Measurable (fun w : V4 => (w 0 ^ 2 + w 1 ^ 2, w 2 ^ 2 + w 3 ^ 2)) := by fun_prop
    exact hFm.comp this
  have stepA : ∫ z, F (circR z) (circL z) ∂GWCeiling.Q10.μn 4 = ∫ w, H w ∂GWCeiling.Q10.μn 4 := by
    have : ∀ z, F (circR z) (circL z) = H (rot4 z) := by
      intro z
      obtain ⟨h1, h2⟩ := op_rot4_circ z
      simp only [hH, ← h1, ← h2]
    simp_rw [this]
    conv_rhs => rw [← op_rot4_gauss]
    rw [integral_map op_rot4_measurable.aemeasurable hHm.aestronglyMeasurable]
  -- step B
  have stepB : ∫ w, H w ∂GWCeiling.Q10.μn 4 =
      ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), F (S2 p.1) (S2 p.2)
        ∂(GWCeiling.Q10.μn 2).prod (GWCeiling.Q10.μn 2) := by
    rw [split4]
    rfl
  -- step C
  have stepC : ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), F (S2 p.1) (S2 p.2)
        ∂(GWCeiling.Q10.μn 2).prod (GWCeiling.Q10.μn 2) = ∫ q : ℝ × ℝ, F q.1 q.2 ∂ν.prod ν := by
    have hm : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (S2 p.1, S2 p.2)) := by
      have := S2_meas
      fun_prop
    have : ν.prod ν = ((GWCeiling.Q10.μn 2).prod (GWCeiling.Q10.μn 2)).map
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (S2 p.1, S2 p.2)) := by
      rw [hν, ← law_S2]
      exact Measure.map_prod_map _ _ S2_meas S2_meas
    rw [this, integral_map hm.aemeasurable hFm.aestronglyMeasurable]
  -- step D
  have hae1 : ∀ᵐ u ∂ν, 0 < u := by
    have : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 < u := ae_restrict_mem measurableSet_Ioi
    exact (withDensity_absolutelyContinuous _ _) this
  have hint : Integrable (fun q : ℝ × ℝ => F q.1 q.2) (ν.prod ν) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable B ?_
    have h1 : ∀ᵐ q ∂ν.prod ν, 0 < q.1 := Measure.quasiMeasurePreserving_fst.ae hae1
    have h2 : ∀ᵐ q ∂ν.prod ν, 0 < q.2 := Measure.quasiMeasurePreserving_snd.ae hae1
    filter_upwards [h1, h2] with q a b
    exact hB q.1 q.2 a.le b.le
  have hνint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = ∫ x in Ioi (0 : ℝ), rho2 x * g x := by
    intro g
    rw [hν, integral_withDensity_eq_integral_toReal_smul (show Measurable (fun u => ENNReal.ofReal (rho2 u)) from ENNReal.measurable_ofReal.comp rho2_meas)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (rho2_nonneg x)]
  rw [stepA, stepB, stepC, integral_prod _ hint, hνint]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only
  rw [hνint, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  ring

end GwPaper.Op
