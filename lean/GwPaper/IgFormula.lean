-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgPopExact
import GwPaper.IgSigDet

/-!
# Sub-part Ig, package IgFormula: global power of the max test `= 1 - (1 - p_sig)(1 - s)^(N-1)`

For `N ≠ 0`, `t ≥ 0`, every depth `D`:
* `ig_popPower_toReal`: `(popPower N D (maxTest N t)).toReal = ∫_{[0,1]} igGlob N t λ(D,c) dc`;
* `ig_global_power_sigDet`: `(popPower N D (maxTest N t)).toReal = 1 - (1 - sigDet D t) · (1 - chiSf 1 t)^(N-1)`
  (`sigDet` = population-averaged signal-cell detection probability, `IkDefs`).

## Proof plan
* `ig_popPower_toReal`: `rw [ig_popPower_maxTest_eq N D ht]`. With `g c := igGlob N t (lamOf D c)`:
  `0 ≤ g ≤ 1` (`ig_glob_nonneg`, `ig_glob_le_one` at `⟨lamOf D c, lamOf_nonneg D c⟩`), measurable
  (`igGlob` is `1 - (1 - Q) * const`: `((measurable_const.sub (ig_measurable_Qtail D ht)).mul measurable_const)` after
  `unfold igGlob`), hence integrable on `Icc 0 1` (as in `ig_integrableOn_Qtail`). Then
  `(integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hmeas.aestronglyMeasurable).symm`
  (`∫ g = (∫⁻ ofReal g).toReal`, under `volume.restrict (Icc 0 1)`).
* `ig_global_power_sigDet`: `rw [ig_popPower_toReal N D ht, ig_sigDet_eq D ht]`; `unfold igGlob`;
  `∫ (1 - (1 - Q) r) = ∫ 1 - r (∫ 1 - ∫ Q)` with `integral_sub`, `integral_mul_const` / `integral_const_mul`,
  `setIntegral_const` and `Real.volume_Icc` (`volume (Icc 0 1) = 1`, `(1 - 0).toReal`... `simp`); integrability of the
  constant (`integrableOn_const`) and of `Q` (`ig_integrableOn_Qtail`). Finish with `unfold igKeep; ring`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_popPower_toReal (N : ℕ) [NeZero N] (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (GwQ1.popPower N D (GwQ1.maxTest N t)).toReal =
      ∫ c in Set.Icc (0 : ℝ) 1, igGlob N t (GwQ1.lamOf D c) := by
  rw [ig_popPower_maxTest_eq N D ht]
  have hmeas : Measurable (fun c : ℝ => igGlob N t (GwQ1.lamOf D c)) := by
    unfold igGlob
    exact measurable_const.sub ((measurable_const.sub (ig_measurable_Qtail D ht)).mul measurable_const)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun c : ℝ => igGlob N t (GwQ1.lamOf D c) :=
    Filter.Eventually.of_forall fun c => ig_glob_nonneg N ⟨GwQ1.lamOf D c, GwQ1.lamOf_nonneg D c⟩ ht
  exact (integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable).symm

theorem ig_global_power_sigDet (N : ℕ) [NeZero N] (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (GwQ1.popPower N D (GwQ1.maxTest N t)).toReal =
      1 - (1 - sigDet D t) * (1 - GwQ1.chiSf 1 t) ^ (N - 1) := by
  rw [ig_popPower_toReal N D ht, ig_sigDet_eq D ht]
  have hQ := ig_integrableOn_Qtail D ht
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := integrableOn_const (by simp [Real.volume_Icc])
  have h2 : IntegrableOn (fun c : ℝ => (1 - GwQ1.Qtail t (GwQ1.lamOf D c)) * igKeep N t) (Set.Icc (0 : ℝ) 1) :=
    (h1.sub hQ).mul_const _
  have e : (fun c : ℝ => igGlob N t (GwQ1.lamOf D c)) =
      fun c => 1 - (1 - GwQ1.Qtail t (GwQ1.lamOf D c)) * igKeep N t := rfl
  rw [e, integral_sub h1 h2, integral_mul_const, integral_sub h1 hQ]
  simp [igKeep]

end GwPaper.Ik
