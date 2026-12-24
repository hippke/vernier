-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.ChCovMatch
import GwPaper.ChGaussUniq

/-!
# Ch: the jet of the field has the law of the explicit model

## Proof plan
* `ch_jet_law`: `ch_gauss_law_eq` with `Y = jetVec X`, `A = chAmod`: `hY = ca_jet_gaussian hX`,
  `hmean = ca_jet_mean hX`, `hcov`: `ca_jet_cov hX p q` and `ch_Amod_cov p q` (symmetric orientation).
  `chModelJet = chAmod.mulVec` by definition.
* `ch_jet_lintegral`: `lintegral_map` twice (`hF` measurable; `jetVec X` is a.e.-measurable from
  `HasGaussianLaw.aemeasurable`; use `lintegral_map'` with `hF.aemeasurable`; `chAmod.mulVec` is continuous).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ch_jet_law (hX : IsMIQField P X) : P.map (jetVec X) = (chStd Noise).map chModelJet := by
  have hcov : ∀ p q : JetIdx,
      ∫ ω, jetVec X ω p * jetVec X ω q ∂P = ∑ m, chAmod p m * chAmod q m := by
    intro p q
    rw [ca_jet_cov hX p q, ch_Amod_cov p q]
  exact ch_gauss_law_eq (ca_jet_gaussian hX) (ca_jet_mean hX) chAmod hcov

theorem ch_jet_lintegral (hX : IsMIQField P X) (F : (JetIdx → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (jetVec X ω) ∂P = ∫⁻ ξ, F (chModelJet ξ) ∂(chStd Noise) := by
  have hC : Continuous chModelJet := by
    have : Continuous chAmod.mulVec := by fun_prop
    exact this
  rw [← lintegral_map' hF.aemeasurable (ca_jet_gaussian hX).aemeasurable]
  rw [ch_jet_law hX, lintegral_map hF hC.measurable]

end GwPaper.Cr
