-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs
import GwPaper.TdGaussSq

/-!
# OpChi2Two: `x² + y² ~ χ²₂` (density `e^{-u/2}/2`) for two independent standard normals

## Proof plan
`Measure.ext_of_charFun`. Left: independence (`Measure.prod` of `gaussianReal 0 1`), `charFun` of `x²` is `(1 − 2it)^{-1/2}`
— avoid square roots: compute the charFun of the sum directly as a 2-D Gaussian integral
`∫∫ exp(it(x²+y²)) φ(x)φ(y) = (1 − 2it)⁻¹` (GwQ4's `charFun_sumsq` does this for four coordinates — copy its proof with two).
Right: `∫_0^∞ e^{itu} e^{-u/2}/2 du = (1 − 2it)⁻¹` (`integral_exp_mul_complex_Ioi` / `Complex.integral_exp_neg_Ioi`-type lemmas).
Alternative route: polar coordinates (`integral_comp_polarCoord_symm`) with `∫₀^{2π} dθ = 2π` and `r dr = du/2`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_chi2_two :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (rho2 u)) := by
  have hR : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (rho2 u)) =
      GwQ1.chi2 0 := by
    rw [GwQ1.chi2, ← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · have hu' : 0 < u := hu
      rw [Set.indicator_of_mem hu]
      simp [GwQ1.chiDens, hu', GwQ1.densF, rho2]
      rw [neg_div]
    · have hu' : ¬ 0 < u := hu
      rw [Set.indicator_of_notMem hu]
      simp [GwQ1.chiDens, hu']
  rw [hR]
  have hmeas : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)
  have hL : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) =
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).map
        (fun x => ∑ k, (x k + (0 : Fin 2 → ℝ) k) ^ 2) := by
    have h1 : (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ∘ (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ) =
        fun x => ∑ k, (x k + (0 : Fin 2 → ℝ) k) ^ 2 := by
      funext x
      simp [Fin.sum_univ_two, MeasurableEquiv.piFinTwo_apply]
    rw [← h1, ← Measure.map_map hmeas (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ).measurable]
    congr 1
    exact hmp.map_eq.symm
  rw [hL]
  apply Measure.ext_of_charFun
  funext t
  have := Ct.td_charFun_sumsq_even 1 (0 : Fin (2 * 1) → ℝ) t
  rw [GwQ1.charFun_chi2]
  simpa using this

end GwPaper.Op
