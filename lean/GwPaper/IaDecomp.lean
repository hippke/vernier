-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaMixBind

/-!
# Ia (group Ik), package `IaDecomp`: population power = orientation average of single-orientation powers

(`Measure.lintegral_bind`, `ofReal_integral_eq_lintegral_ofReal`).

Paper Sect. 4.1: the population power of a test `ψ` is `∫_0^1 E_{λ(D,c)}[ψ] dc` (lintegral form, so no
integrability side condition in `c` is needed).

## Statements
* `ia_lintegral_pop`: `∫⁻ f dP₁(D) = ∫⁻_{[0,1]} ∫⁻ f d altLam(λ(D,c)) dc` for measurable `f ≥ 0`.
* `ia_ofReal_integral_test`: `ofReal (∫ ψ dμ) = ∫⁻ ofReal ψ dμ` for a test `ψ` and a finite measure.
* `ia_pop_decomp_core`: the interface `ia_pop_decomp` of `IaMain`.

## Proof plan (`ia_pop_decomp_core` as below compiled in a test file)
* `ia_lintegral_pop`: `rw [ia_altLaw_pop_bind, Measure.lintegral_bind (ia_measurable_altLam n D).aemeasurable hf]`.
* `ia_ofReal_integral_test`: `ofReal_integral_eq_lintegral_ofReal (hψ.integrable μ) (Eventually.of_forall hψ.nonneg)`
  (`ae_of_all _ hψ.nonneg`).
* `ia_pop_decomp_core`: `haveI := GwQ6.altLaw_isProb hn D`;
  `rw [ia_ofReal_integral_test _ hψ, ia_lintegral_pop n D hψ.measurable.ennreal_ofReal]`;
  `refine lintegral_congr fun c => ?_`; `haveI := ia_altLam_isProb hn (lamNN D c)`;
  `exact (ia_ofReal_integral_test _ hψ).symm`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_lintegral_pop (n : ℕ) (D : ℝ) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) =
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ∫⁻ x, f x ∂altLam n (lamNN D c) := by
  rw [ia_altLaw_pop_bind, Measure.lintegral_bind (ia_measurable_altLam n D).aemeasurable hf.aemeasurable]

theorem ia_ofReal_integral_test {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ψ : X → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    ENNReal.ofReal (∫ x, ψ x ∂μ) = ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ := by
  have hint : Integrable ψ μ :=
    (integrable_const (1 : ℝ)).mono' hψ.1.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ.2 x).1]
        exact (hψ.2 x).2)
  exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hψ.2 x).1)

theorem ia_pop_decomp_core {n : ℕ} (hn : 0 < n) (D : ℝ) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) :
    ENNReal.ofReal (∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D)) =
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (∫ x, ψ x ∂altLam n (lamNN D c)) := by
  haveI := GwQ6.altLaw_isProb hn D
  rw [ia_ofReal_integral_test (GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D)) hψ, ia_lintegral_pop n D hψ.1.ennreal_ofReal]
  refine lintegral_congr fun c => ?_
  haveI := ia_altLam_isProb hn (lamNN D c)
  exact (ia_ofReal_integral_test (altLam n (lamNN D c)) hψ).symm

end GwPaper.Ik
