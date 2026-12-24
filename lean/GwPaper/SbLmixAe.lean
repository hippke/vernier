-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbRadialLaw
import GwPaper.SbLmixRadial
import GwPaper.SbNcx2Dens
import GwPaper.SbMixLaw
import GwPaper.SbLmixReal

/-!
# SbLmixAe: `sbLr λ` and `ell λ` are densities of the same measure with respect to χ²₄

`(chi2 1).withDensity (ofReal ∘ sbLr λ) = ncx2 λ = (chi2 1).withDensity (ofReal ∘ ell λ)`.

Source: the design notes of part Sb step 1 (replaced: see the design notes of part Sb sect. 3).

## Proof plan
`rw [← sbNcx2_eq_withDensity hlam]`; `ext A hA`; `rw [withDensity_apply _ hA]`.
`chi2 1 = (μn 4).map nsq` (`sbMap_nsq.symm`); `setLIntegral_map hA (meas) (meas)` (or
`lintegral_map` with the indicator) turns `∫⁻ r in A, ofReal (sbLr λ r) ∂chi2 1` into
`∫⁻ y in nsq⁻¹' A, ofReal (sbLr λ (Σ yᵢ²)) ∂μn 4`; rewrite the integrand pointwise:
`ofReal (sbLr λ (Σ yᵢ²)) = ofReal (Lmix (isoPrior 4 λ) y) = GwQ9.Lmix (isoPrior 4 λ) y`
(`sbLmix_radial`, `sbLmix_ofReal`); `μn 4 = gaussC 4` (`sbGaussC_eq`); finish with `sbMix_law hlam hA`.
Measurability of `ofReal ∘ sbLr λ`: `(sbLr_continuous lam).measurable.ennreal_ofReal`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbLr_withDensity {lam : ℝ} (hlam : 0 ≤ lam) :
    (GwQ1.chi2 1).withDensity (fun r => ENNReal.ofReal (sbLr lam r)) =
      (GwQ1.chi2 1).withDensity (fun r => ENNReal.ofReal (ell lam r)) := by
  rw [← sbNcx2_eq_withDensity hlam]
  ext A hA
  rw [withDensity_apply _ hA, ← sbMix_law hlam hA, ← sbMap_nsq,
    setLIntegral_map hA (sbLr_continuous lam).measurable.ennreal_ofReal (by fun_prop), sbGaussC_eq]
  refine setLIntegral_congr_fun (GwQ9.measurable_nsq hA) (fun y _ => ?_)
  rw [sbLmix_ofReal, sbLmix_radial]

end GwPaper.Sg
