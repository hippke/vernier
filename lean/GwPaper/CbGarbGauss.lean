-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbDefs
import GwPaper.CbFieldBasic

/-!
# Cb: the garbled field `a X(ω) + b X(ω')` on `(Ω × Ω, P ⊗ P)` is a Gaussian process

## Proof plan
`have := hX.isProb`. Fix `I : Finset Θ` and put `V ω := I.restrict (X · ω) : ↥I → V4`, Gaussian under `P`
(`hX.gaussian.hasGaussianLaw I`).
* Under `P.prod P` the maps `q ↦ V q.1` and `q ↦ V q.2` are independent (`ProbabilityTheory.indepFun_prod`-type
  lemma for product measures, e.g. `IndepFun.comp` of `indepFun_fst_snd`; search `indepFun_fst_snd` /
  `ProbabilityTheory.IndepFun` in `Mathlib/Probability/Independence/Basic.lean`), each with Gaussian law
  (`HasGaussianLaw` transported along `Prod.fst`/`Prod.snd`: `(P.prod P).map Prod.fst = P`, `Measure.map_fst_prod`).
* `IndepFun.hasGaussianLaw` (Mathlib, HasGaussianLaw/Independence.lean) gives the Gaussian law of the pair
  `q ↦ (V q.1, V q.2)`; then `HasGaussianLaw.map_fun` with the continuous linear map
  `L (u, v) = a • u + b • v` (`a • ContinuousLinearMap.fst + b • ContinuousLinearMap.snd`).
* `I.restrict (cbGarb a b X · q) = L (V q.1, V q.2)` (`funext`, `rfl` after unfolding `cbGarb`, `Finset.restrict`).
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbGarb_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) (a b : ℝ) : IsGaussianProcess (cbGarb a b X) (P.prod P) := by
  have := hX.isProb
  refine ⟨fun I => ?_⟩
  set V : Ω → (↥I → V4) := fun ω => I.restrict (X · ω) with hV
  have hVg : HasGaussianLaw V P := hX.gaussian.hasGaussianLaw I
  have hVm : Measurable V := by
    refine measurable_pi_iff.2 fun i => ?_
    exact hX.meas i
  have h1 : HasGaussianLaw (fun q : Ω × Ω => V q.1) (P.prod P) := by
    refine ⟨hVm.comp measurable_fst |>.aemeasurable, ?_⟩
    have e : (P.prod P).map (fun q : Ω × Ω => V q.1) = P.map V := by
      have := Measure.map_map hVm measurable_fst (μ := P.prod P)
      rw [Measure.map_fst_prod] at this
      simpa [Function.comp_def] using this.symm
    rw [e]; exact hVg.isGaussian_map
  have h2 : HasGaussianLaw (fun q : Ω × Ω => V q.2) (P.prod P) := by
    refine ⟨hVm.comp measurable_snd |>.aemeasurable, ?_⟩
    have e : (P.prod P).map (fun q : Ω × Ω => V q.2) = P.map V := by
      have := Measure.map_map hVm measurable_snd (μ := P.prod P)
      rw [Measure.map_snd_prod] at this
      simpa [Function.comp_def] using this.symm
    rw [e]; exact hVg.isGaussian_map
  have h3 := IndepFun.hasGaussianLaw h1 h2 (indepFun_prod (μ := P) (ν := P) hVm hVm)
  have h4 := h3.map_fun (a • ContinuousLinearMap.fst ℝ (↥I → V4) (↥I → V4) +
    b • ContinuousLinearMap.snd ℝ (↥I → V4) (↥I → V4))
  convert h4 using 1
  funext q
  funext i
  simp [cbGarb, hV, Finset.restrict]

end GwPaper.Cr
