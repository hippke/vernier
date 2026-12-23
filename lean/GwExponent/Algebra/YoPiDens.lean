-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Products of laws with densities (package `YoPiDens`, part Yo)

Statement. For probability measures `μⱼ` on `ℝ` and measurable, nonnegative, `μⱼ`-integrable densities `ρⱼ`:
`∏ⱼ (μⱼ.withDensity ρⱼ) = (∏ⱼ μⱼ).withDensity (y ↦ ∏ⱼ ρⱼ(yⱼ))` (as `Measure.pi`), and hence
`∫ g d(∏ⱼ μⱼ.withDensity ρⱼ) = ∫ g(y) ∏ⱼ ρⱼ(yⱼ) d(∏ⱼ μⱼ)` for every `g`.
Used for the simulated law (`simKer`, densities `kerDens`) and for `N(μ, I)` (densities `exp(μⱼ y - μⱼ²/2)`).

Proof plan.
* `yo_pi_withDensity`: `(Measure.pi_eq h).symm` style: apply `Measure.pi_eq` to `μ' := RHS`
  (needs `SigmaFinite` of each `(μ j).withDensity (ofReal ∘ ρ j)`: finite measure by
  `isFiniteMeasure_withDensity_ofReal (hρi j).hasFiniteIntegral`). For a box `Set.pi univ s` with measurable `sⱼ`:
  `withDensity_apply _ (MeasurableSet.univ_pi hs)`, so `μ'(box) = ∫⁻_{box} ofReal(∏ ρ)`. Write the integrand on the box as
  `ofReal (∏ⱼ (sⱼ.indicator ρⱼ)(yⱼ))` (`Set.indicator`, `Set.mem_univ_pi`, `Finset.prod_eq_zero` off the box), then
  `← ofReal_integral_eq_lintegral_ofReal` (integrable by `Integrable.fintype_prod` of `(hρi j).indicator (hs j)`,
  nonneg a.e.), `integral_fintype_prod_eq_prod` (`MeasureTheory.integral_fintype_prod_eq_prod`), `ENNReal.ofReal_prod_of_nonneg`
  (each `∫ sⱼ.indicator ρⱼ ≥ 0` by `integral_nonneg`), and back per factor: `ofReal (∫ sⱼ.indicator ρⱼ dμⱼ) =
  ∫⁻_{sⱼ} ofReal ρⱼ dμⱼ = (μⱼ.withDensity _)(sⱼ)` (`ofReal_integral_eq_lintegral_ofReal`, `lintegral_indicator`,
  `withDensity_apply`).
* `yo_integral_pi_withDensity`: rewrite with the first lemma; `integral_withDensity_eq_integral_toReal_smul`
  (measurability: `Finset.measurable_prod _ (fun j _ => (hρm j).comp (measurable_pi_apply j))`, then
  `ENNReal.measurable_ofReal.comp`; finiteness `ENNReal.ofReal_lt_top`); `ENNReal.toReal_ofReal
  (Finset.prod_nonneg ...)`, `smul_eq_mul`, `mul_comm`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_pi_withDensity {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (ρ : ι → ℝ → ℝ) (hρm : ∀ j, Measurable (ρ j)) (hρ0 : ∀ j y, 0 ≤ ρ j y)
    (hρi : ∀ j, Integrable (ρ j) (μ j)) :
    Measure.pi (fun j => (μ j).withDensity (fun y => ENNReal.ofReal (ρ j y))) =
      (Measure.pi μ).withDensity (fun y => ENNReal.ofReal (∏ j, ρ j (y j))) := by
  have : ∀ j, IsFiniteMeasure ((μ j).withDensity (fun y => ENNReal.ofReal (ρ j y))) :=
    fun j => isFiniteMeasure_withDensity_ofReal (hρi j).hasFiniteIntegral
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox]
  -- the integrand on the box, written with indicators
  have hind : ∀ y : ι → ℝ, (Set.pi Set.univ s).indicator
      (fun y => ENNReal.ofReal (∏ j, ρ j (y j))) y =
      ENNReal.ofReal (∏ j, (s j).indicator (ρ j) (y j)) := by
    intro y
    by_cases hy : y ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hy]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hy j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hy]
      have : ∃ j, y j ∉ s j := by
        by_contra h
        exact hy (fun j _ => by_contra fun hj => h ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]
      simp
  rw [← lintegral_indicator hbox]
  simp_rw [hind]
  have hi : ∀ j, Integrable ((s j).indicator (ρ j)) (μ j) := fun j => (hρi j).indicator (hs j)
  have hnn : ∀ j y, 0 ≤ (s j).indicator (ρ j) y := fun j y =>
    Set.indicator_nonneg (fun y _ => hρ0 j y) y
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun j _ => hnn j (y j)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => integral_nonneg (hnn j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hi j) (Filter.Eventually.of_forall (hnn j)),
    withDensity_apply _ (hs j), ← lintegral_indicator (hs j)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s j
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

theorem yo_integral_pi_withDensity {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (ρ : ι → ℝ → ℝ) (hρm : ∀ j, Measurable (ρ j))
    (hρ0 : ∀ j y, 0 ≤ ρ j y) (hρi : ∀ j, Integrable (ρ j) (μ j)) (g : (ι → ℝ) → ℝ) :
    ∫ y, g y ∂(Measure.pi (fun j => (μ j).withDensity (fun y => ENNReal.ofReal (ρ j y)))) =
      ∫ y, g y * ∏ j, ρ j (y j) ∂(Measure.pi μ) := by
  have hm : Measurable (fun y : ι → ℝ => ENNReal.ofReal (∏ j, ρ j (y j))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun j _ => (hρm j).comp (measurable_pi_apply j))
  rw [yo_pi_withDensity μ ρ hρm hρ0 hρi,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hρ0 j _), mul_comm]

end GwExponent.Algebra
