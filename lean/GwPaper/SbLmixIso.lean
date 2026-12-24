-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbLmixAe

/-!
# SbLmixIso: `Lmix (isoPrior 4 λ) y = ell λ |y|²` (the frozen `lmix_iso`)

Source: SgDefs (`ell`), the design notes of part Sb step 1.

## Proof plan
* `sbLr_eqOn_Ioi`: from `sbLr_withDensity hlam` and `withDensity_eq_iff_of_sigmaFinite` (`chi2 1` is s-finite:
  `sbChi2_one` exhibits it as a withDensity of a σ-finite measure with an `ofReal` density —
  instance `MeasureTheory.SigmaFinite.withDensity_ofReal`; or prove `IsFiniteMeasure (chi2 1)` from
  `sbRho4_integral`), get `ofReal ∘ sbLr λ =ᵐ[chi2 1] ofReal ∘ ell λ`. With `sbChi2_one` and
  `ae_withDensity_iff` (+ `ae_restrict_iff'` for `Ioi 0`): `∀ᵐ r ∂volume.restrict (Ioi 0), sbLr λ r = ell λ r`
  (on `r > 0`: `ofReal (rho4 r) ≠ 0` by `sbRho4_pos`; `ENNReal.ofReal_eq_ofReal_iff` with `sbLmix_nonneg` and
  `0 ≤ ell` (`sbEll_ge` + `exp_pos`)). Then `Measure.eqOn_open_of_ae_eq _ isOpen_Ioi` with
  `(sbLr_continuous lam).continuousOn`, `(sbEll_continuous lam).continuousOn` (`volume` is
  `IsOpenPosMeasure`).
* `sbLr_eq_ell`: `Set.EqOn.of_subset_closure (sbLr_eqOn_Ioi hlam) (cont) (cont) Set.Ioi_subset_Ici_self
  (by rw [closure_Ioi])` applied at `r ∈ Ici 0`.
* `sbLmix_iso`: `rw [sbLmix_radial]; exact sbLr_eq_ell hlam (Finset.sum_nonneg fun i _ => sq_nonneg _)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbLr_eqOn_Ioi {lam : ℝ} (hlam : 0 ≤ lam) : Set.EqOn (sbLr lam) (ell lam) (Set.Ioi 0) := by
  have h := (withDensity_eq_iff_of_sigmaFinite
    (sbLr_continuous lam).measurable.ennreal_ofReal.aemeasurable
    (sbEll_continuous lam).measurable.ennreal_ofReal.aemeasurable).1 (sbLr_withDensity hlam)
  have h2 : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (sbLr lam r) = ENNReal.ofReal (ell lam r) := by
    have h3 := h
    rw [Filter.EventuallyEq, sbChi2_one, ae_withDensity_iff (by
      exact (by unfold rho4; fun_prop : Measurable rho4).ennreal_ofReal)] at h3
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioi] with r hr hmem
    exact hr (by simpa using sbRho4_pos hmem)
  have h4 : sbLr lam =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] ell lam := by
    filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with r hr hmem
    have hl : 0 ≤ sbLr lam r := sbLmix_nonneg _ _
    have hl2 : 0 ≤ ell lam r := (Real.exp_pos _).le.trans (sbEll_ge hlam hmem.le)
    exact (ENNReal.ofReal_eq_ofReal_iff hl hl2).1 hr
  exact Measure.eqOn_open_of_ae_eq h4 isOpen_Ioi (sbLr_continuous lam).continuousOn
    (sbEll_continuous lam).continuousOn

theorem sbLr_eq_ell {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) : sbLr lam r = ell lam r := by
  refine Set.EqOn.of_subset_closure (sbLr_eqOn_Ioi hlam) (sbLr_continuous lam).continuousOn
    (sbEll_continuous lam).continuousOn Set.Ioi_subset_Ici_self (by rw [closure_Ioi]) hr

theorem sbLmix_iso {lam : ℝ} (hlam : 0 ≤ lam) (y : Fin 4 → ℝ) :
    GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y = ell lam (∑ i, y i ^ 2) := by
  rw [sbLmix_radial]
  exact sbLr_eq_ell hlam (Finset.sum_nonneg fun i _ => sq_nonneg _)

end GwPaper.Sg
