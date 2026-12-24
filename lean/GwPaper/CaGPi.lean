-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: a random vector all of whose linear functionals are centred real Gaussians has a Gaussian law

**Plan.** Unfold `HasGaussianLaw` (fields `aemeasurable`, `isGaussian_map`) and `IsGaussian`
(field `map_eq_gaussianReal : ∀ L, μ.map L = gaussianReal μ[L] (Var[L; μ]).toNNReal`).
For `L`: `(P.map Y).map L = P.map (L ∘ Y)` (`Measure.map_map`, `L.continuous.measurable`, `AEMeasurable` version
`AEMeasurable.map_map_of_aemeasurable`) `= gaussianReal 0 v` by `h`; then
`(P.map Y)[L] = ∫ x, x ∂(gaussianReal 0 v) = 0` (`integral_map`, `integral_id_gaussianReal`) and
`Var[L; P.map Y] = v` (`variance_map`, `variance_id_gaussianReal`); rewrite. About 40 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_hasGaussianLaw_of_dual {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Y : Ω → E} (hY : AEMeasurable Y P)
    (h : ∀ L : StrongDual ℝ E, ∃ v : ℝ≥0, P.map (fun ω => L (Y ω)) = gaussianReal 0 v) :
    HasGaussianLaw Y P := by
  refine ⟨hY, ⟨fun L => ?_⟩⟩
  obtain ⟨v, hv⟩ := h L
  have hL : Measurable (L : E → ℝ) := L.continuous.measurable
  have hmap : (P.map Y).map L = gaussianReal 0 v := by
    rw [AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hY]
    exact hv
  have hint : (P.map Y)[L] = 0 := by
    have h1 := integral_map (μ := P.map Y) (φ := L) hL.aemeasurable
      (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [hmap, integral_id_gaussianReal] at h1
    exact h1.symm
  have hvar : Var[L; P.map Y] = v := by
    have h2 : Var[id; (P.map Y).map L] = Var[id ∘ L; P.map Y] :=
      variance_map aemeasurable_id hL.aemeasurable
    rw [hmap, variance_id_gaussianReal] at h2
    exact h2.symm
  rw [hmap, hint, hvar, Real.toNNReal_coe]

end GwPaper.Cr
