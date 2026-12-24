-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgCellLaws
import GwPaper.IgQmeas

/-!
# Sub-part Ig, package IgSigDet: the signal-cell detection probability `sigDet` as a set integral

`sigDet D t = ∫_0^1 P(ncx2 λ(D,c) > t) dc` (`IkDefs`). For `t ≥ 0`:
* `ig_sigDet_integrand`: `(ncx2 (lamNN D c)).real (Ioi t) = Q(t; λ(D,c))`;
* `ig_integrableOn_Qtail`: `c ↦ Q(t; λ(D,c))` is integrable on `[0,1]`;
* `ig_sigDet_eq`: `sigDet D t = ∫_{c ∈ [0,1]} Q(t; λ(D,c)) dc`.

## Proof plan
* `ig_sigDet_integrand`: `rw [measureReal_def, GwQ1.ncx2_Ioi _ ht, ENNReal.toReal_ofReal (ig_Qtail_nonneg ht _)]`;
  the coercion `((lamNN D c : ℝ≥0) : ℝ) = GwQ1.lamOf D c` is `rfl` (`lamNN D c = ⟨lamOf D c, _⟩`).
* `ig_integrableOn_Qtail`: bounded (`0 ≤ Q ≤ 1`: `ig_Qtail_nonneg`, `ig_Qtail_le_one ⟨_, GwQ1.lamOf_nonneg D c⟩ ht`) and
  measurable (`ig_measurable_Qtail D ht`) on a set of finite measure: `Measure.integrableOn_of_bounded
  (M := 1) (by simp [Real.volume_Icc]) (ig_measurable_Qtail D ht).aestronglyMeasurable (ae_of_all _ fun c => …)`
  (or `IntegrableOn` via `Integrable.of_bound` / `integrableOn_const.mono`-type lemmas).
* `ig_sigDet_eq`: `unfold sigDet; rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]`;
  `exact setIntegral_congr_fun measurableSet_Icc fun c _ => ig_sigDet_integrand D c ht`
  (name in this Mathlib may be `setIntegral_congr_fun` or `setIntegral_congr`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_sigDet_integrand (D c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (GwQ1.ncx2 (lamNN D c)).real (Set.Ioi t) = GwQ1.Qtail t (GwQ1.lamOf D c) := by
  have h0 : 0 ≤ GwQ1.Qtail t (GwQ1.lamOf D c) := ig_Qtail_nonneg ht (GwQ1.lamOf_nonneg D c)
  have h1 : GwQ1.ncx2 (lamNN D c) (Set.Ioi t) = ENNReal.ofReal (GwQ1.Qtail t (GwQ1.lamOf D c)) :=
    GwQ1.ncx2_Ioi (lamNN D c) ht
  rw [measureReal_def, h1, ENNReal.toReal_ofReal h0]

theorem ig_integrableOn_Qtail (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun c : ℝ => GwQ1.Qtail t (GwQ1.lamOf D c)) (Set.Icc 0 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) ?_
    (ig_measurable_Qtail D ht).aestronglyMeasurable ?_
  · simp [Real.volume_Icc]
  · refine Filter.Eventually.of_forall fun c => ?_
    rw [Real.norm_of_nonneg (ig_Qtail_nonneg ht (GwQ1.lamOf_nonneg D c))]
    exact ig_Qtail_le_one ⟨GwQ1.lamOf D c, GwQ1.lamOf_nonneg D c⟩ ht

theorem ig_sigDet_eq (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sigDet D t = ∫ c in Set.Icc (0 : ℝ) 1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
  unfold sigDet
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun c _ => ig_sigDet_integrand D c ht

end GwPaper.Ik
