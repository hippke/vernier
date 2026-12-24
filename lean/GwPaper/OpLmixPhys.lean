-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpLmixTorus

/-!
# OpLmixPhys: mixture likelihood ratio of the physical prior

`Lmix ((physPrior c).map (s • ·)) y = [ell2(s²aR2 c, circR y) ell2(s²aL2 c, circL y) + ell2(s²aL2 c, circR y) ell2(s²aR2 c, circL y)]/2`.
It is a function of the two circular powers, NOT of `|y|²` alone (contrast: `Sg.ell`, the isotropic ratio): this is
where the physical prior carries information that the isotropic certificates do not use.

## Proof plan
`op_physPrior_eq`; `Measure.map_smul`, `Measure.map_add` (measurable `s • ·`); `Lmix` of `(2)⁻¹ • (π₁ + π₂)` is
`(Lmix π₁ + Lmix π₂)/2` (`integral_smul_measure`, `integral_add_measure`; integrability of `oracleLik · y` on each torus image:
continuous and bounded on the compact image — or bounded by `exp (|s| √g |y|)` pointwise, `Integrable.mono'` with a constant on a
probability measure); then `op_lmix_torus` for `μ = c` and `μ = −c`, with `op_aR2_neg` (and `aL2 (−c) = aR2 c`, same lemma at `−c`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma opp_unif_integrable (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Integrable f (unifAng.prod unifAng) := by
  unfold unifAng
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict]
  refine Integrable.smul_measure (Integrable.smul_measure ?_ ?_) ?_
  · have : IntegrableOn f (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  · simp [Real.pi_pos]
  · simp [Real.pi_pos]

private lemma opp_ampPhys_cont (μ : ℝ) : Continuous (fun p : ℝ × ℝ => ampPhys μ p.1 p.2) := by
  unfold ampPhys aPlus aCross
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma opp_integrable (μ s : ℝ) (y : V4) :
    Integrable (fun m : V4 => GwQ7.oracleLik m y) ((torus μ).map (fun A => s • A)) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => ampPhys μ p.1 p.2) := op_measurable_ampPhys μ
  have hcont : Continuous (fun m : V4 => GwQ7.oracleLik m y) := by
    unfold GwQ7.oracleLik; fun_prop
  unfold torus
  rw [Measure.map_map (measurable_const_smul s) hmeas,
    integrable_map_measure hcont.aestronglyMeasurable
      ((measurable_const_smul s).comp hmeas).aemeasurable]
  exact opp_unif_integrable _ (hcont.comp ((continuous_const_smul s).comp (opp_ampPhys_cont μ)))

private lemma opp_Lmix_smul (a : ℝ≥0∞) (P : Measure V4) (y : V4) :
    GWCeiling.Q11.Lmix (a • P) y = a.toReal * GWCeiling.Q11.Lmix P y := by
  unfold GWCeiling.Q11.Lmix
  exact integral_smul_measure _ _

private lemma opp_Lmix_add (P₁ P₂ : Measure V4) (y : V4)
    (h₁ : Integrable (fun m : V4 => GwQ7.oracleLik m y) P₁)
    (h₂ : Integrable (fun m : V4 => GwQ7.oracleLik m y) P₂) :
    GWCeiling.Q11.Lmix (P₁ + P₂) y = GWCeiling.Q11.Lmix P₁ y + GWCeiling.Q11.Lmix P₂ y := by
  unfold GWCeiling.Q11.Lmix
  exact integral_add_measure h₁ h₂

private lemma opp_aL2_neg (μ : ℝ) : aL2 (-μ) = aR2 μ := by
  unfold aL2 aR2
  ring

theorem op_lmix_phys (c s : ℝ) (y : V4) :
    GWCeiling.Q11.Lmix ((physPrior c).map (fun A => s • A)) y =
      (ell2 (s ^ 2 * aR2 c) (circR y) * ell2 (s ^ 2 * aL2 c) (circL y) +
        ell2 (s ^ 2 * aL2 c) (circR y) * ell2 (s ^ 2 * aR2 c) (circL y)) / 2 := by
  have hs : Measurable (fun A : V4 => s • A) := measurable_const_smul s
  rw [op_physPrior_eq c, Measure.map_smul _ hs.aemeasurable, Measure.map_add _ _ hs, opp_Lmix_smul,
    opp_Lmix_add _ _ y (opp_integrable c s y) (opp_integrable (-c) s y),
    op_lmix_torus, op_lmix_torus, op_aR2_neg, opp_aL2_neg]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

end GwPaper.Op
