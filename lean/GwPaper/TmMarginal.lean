-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: marginals of the product law of the free information

`nullF Na ν = Measure.pi (fun _ => ν)` is a probability measure; integrals of a function of one coordinate equal
the integral under `ν`; for two different coordinates the integral of a product factorises.

Proof plan.
* `isProbabilityMeasure_nullF`: `Measure.pi.instIsProbabilityMeasure` (inferInstance after `unfold nullF`).
* `integral_nullF_eval`: `(measurePreserving_eval (fun _ => ν) a)` gives `map (eval a) (nullF Na ν) = ν`; then
  `integral_map` (`measurable_pi_apply a`).aemeasurable and `hg.aestronglyMeasurable`.
* `integral_nullF_eval_mul`: apply `MeasureTheory.integral_fintype_prod_eq_prod` to
  `F i := if i = a then g else if i = a' then h else fun _ => 1`; the product over `Fin Na` equals `g (f a) * h (f a')`
  (`Finset.prod_eq_mul` / `Finset.prod_ite_eq`-style rewriting using `a ≠ a'`), and the product of integrals is
  `(∫ g) * (∫ h) * 1` (`integral_const`, `measure_univ`).
* `integrable_nullF_eval`: `(measurePreserving_eval _ a).integrable_comp` or `Integrable.comp_measurable`
  after rewriting the map.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

instance isProbabilityMeasure_nullF (Na : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (nullF Na ν) := by
  unfold nullF
  infer_instance

theorem integral_nullF_eval (Na : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] (a : Fin Na) (g : X → ℝ)
    (hg : Measurable g) :
    ∫ f, g (f a) ∂(nullF Na ν) = ∫ x, g x ∂ν := by
  have hm := MeasureTheory.measurePreserving_eval (fun _ : Fin Na => ν) a
  have h2 : (nullF Na ν).map (fun f : Fin Na → X => f a) = ν := hm.map_eq
  have h3 := integral_map (μ := nullF Na ν) (measurable_pi_apply a).aemeasurable (φ := fun f : Fin Na → X => f a) (f := g) (hg.aestronglyMeasurable.mono_ac (by rw [h2]))
  rw [h2] at h3
  exact h3.symm

theorem integrable_nullF_eval (Na : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] (a : Fin Na) (g : X → ℝ)
    (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (fun f : Fin Na → X => g (f a)) (nullF Na ν) := by
  have hm := MeasureTheory.measurePreserving_eval (fun _ : Fin Na => ν) a
  exact hm.integrable_comp_of_integrable hi

theorem integral_nullF_eval_mul (Na : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] (a a' : Fin Na) (haa : a ≠ a')
    (g h : X → ℝ) (hg : Measurable g) (hh : Measurable h) :
    ∫ f, g (f a) * h (f a') ∂(nullF Na ν) = (∫ x, g x ∂ν) * ∫ x, h x ∂ν := by
  classical
  let F : Fin Na → X → ℝ := fun i => if i = a then g else if i = a' then h else fun _ => 1
  have hprod : ∀ f : Fin Na → X, g (f a) * h (f a') = ∏ i, F i (f i) := by
    intro f
    rw [Finset.prod_eq_mul a a' haa]
    · simp [F, haa.symm]
    · intro i _ hi
      simp [F, hi.1, hi.2]
    · intro h0; exact absurd (Finset.mem_univ a) h0
    · intro h0; exact absurd (Finset.mem_univ a') h0
  have hint : ∀ i, ∫ x, F i x ∂ν = if i = a then ∫ x, g x ∂ν else if i = a' then ∫ x, h x ∂ν else 1 := by
    intro i
    by_cases h1 : i = a
    · simp [F, h1]
    · by_cases h2 : i = a'
      · subst h2; simp [F, h1, haa.symm]
      · simp [F, h1, h2]
  simp_rw [hprod]
  unfold nullF
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i => F i)]
  simp_rw [hint]
  rw [Finset.prod_eq_mul a a' haa]
  · simp [haa.symm]
  · intro i _ hi
    simp [hi.1, hi.2]
  · intro h0; exact absurd (Finset.mem_univ a) h0
  · intro h0; exact absurd (Finset.mem_univ a') h0

end GwPaper.Tm
