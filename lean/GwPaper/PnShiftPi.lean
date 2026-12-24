-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnShift1

/-!
# PnShiftPi: finite-dimensional Cameron-Martin formula for `gaussPi k`

Statements.
* `pn_pi_shift_withDensity`: `Measure.pi (fun j => N(c_j, 1)) = (gaussPi k).withDensity (y ↦ Π_j e^{c_j y_j - c_j²/2})`.
* `pn_gaussPi_shift`: for measurable `E`, `gaussPi{x | x + c ∈ E} = ∫⁻_E Π_j e^{c_j y_j - c_j²/2} d gaussPi`.

Proof plan.
* `pn_pi_shift_withDensity`: `(Measure.pi_eq _).symm`-style: `MeasureTheory.Measure.pi_eq (h : ∀ s, (∀ i, MeasurableSet (s i)) →
  μ' (Set.pi univ s) = ∏ i, μ i (s i)) : Measure.pi μ = μ'` (needs `SigmaFinite (gaussianReal (c j) 1)`: probability measure).
  For a box `s`: `withDensity_apply _ (MeasurableSet.univ_pi hs)`, `← lintegral_indicator (MeasurableSet.univ_pi hs)`; pointwise
  `(Set.univ.pi s).indicator (fun y => Π_j f j (y j)) y = Π_j (s j).indicator (f j) (y j)` with `f j t = ofReal (e^{c_j t - c_j²/2})`
  (`by_cases h : y ∈ Set.univ.pi s`; if not, some `j` has `y j ∉ s j` and that factor is `0`: `Finset.prod_eq_zero`;
  `Set.mem_univ_pi`; `Set.indicator_of_mem`/`Set.indicator_of_notMem`). Then
  `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun j y => (s j).indicator (f j) (y j))`
  with independence `ProbabilityTheory.iIndepFun_pi (μ := fun _ => gaussianReal 0 1) (X := fun j => (s j).indicator (f j))`
  (measurability: `(Measurable.indicator (by fun_prop) (hs j))`), unfolding `gaussPi`. Each factor:
  `∫⁻ t, (s j).indicator (f j) t ∂N(0,1) = ∫⁻ t in s j, f j t ∂N(0,1) = (N(0,1).withDensity (f j)) (s j)`
  (`lintegral_indicator (hs j)`, `withDensity_apply _ (hs j)`) `= N(c_j,1) (s j)` (`PnShift1.pn_gaussianReal_shift_density`).
* `pn_gaussPi_shift`: `{x | x + c ∈ E} = (fun x => x + c) ⁻¹' E`; `← Measure.map_apply (measurable_add_const c) hE`;
  `PnShift1.pn_gaussPi_map_add`, `pn_pi_shift_withDensity`, `withDensity_apply _ hE`, and
  `ENNReal.ofReal_prod_of_nonneg` (`Π ofReal = ofReal Π` for nonnegative factors, `Real.exp_pos`) to match the integrand.

Helper lemmas: `private` or prefix `pnShiftPi_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_pi_shift_withDensity {k : ℕ} (c : Fin k → ℝ) :
    Measure.pi (fun j => gaussianReal (c j) 1) =
      (gaussPi k).withDensity (fun y => ∏ j, ENNReal.ofReal (Real.exp (c j * y j - c j ^ 2 / 2))) := by
  apply Measure.pi_eq
  intro s hs
  set f : Fin k → ℝ → ENNReal := fun j t => ENNReal.ofReal (Real.exp (c j * t - c j ^ 2 / 2)) with hf
  have hfm : ∀ j, Measurable (f j) := fun j => by simp only [hf]; fun_prop
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hpt : ∀ y : Fin k → ℝ,
      (Set.univ.pi s).indicator (fun y => ∏ j, f j (y j)) y = ∏ j, (s j).indicator (f j) (y j) := by
    intro y
    by_cases h : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mp h j)]
    · rw [Set.indicator_of_notMem h]
      have : ∃ j, y j ∉ s j := by
        by_contra hc
        push Not at hc
        exact h (Set.mem_univ_pi.mpr hc)
      obtain ⟨j, hj⟩ := this
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [Set.indicator_of_notMem hj]
  have hpt' : (Set.univ.pi s).indicator (fun y : Fin k → ℝ => ∏ j, ENNReal.ofReal (Real.exp (c j * y j - c j ^ 2 / 2))) =
      fun y => ∏ j, (s j).indicator (f j) (y j) := funext hpt
  rw [hpt']
  have hind : iIndepFun (fun (j : Fin k) (y : Fin k → ℝ) => (s j).indicator (f j) (y j)) (gaussPi k) := by
    unfold gaussPi
    exact iIndepFun_pi (μ := fun _ : Fin k => gaussianReal 0 1)
      (X := fun j => (s j).indicator (f j)) (fun j => (Measurable.indicator (hfm j) (hs j)).aemeasurable)
  have hmeas : ∀ j, Measurable (fun y : Fin k → ℝ => (s j).indicator (f j) (y j)) := fun j =>
    (Measurable.indicator (hfm j) (hs j)).comp (measurable_pi_apply j)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := gaussPi k) Finset.univ
    (fun j (y : Fin k → ℝ) => (s j).indicator (f j) (y j)) hind hmeas
  refine hprod.trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmap : ∫⁻ y, (s j).indicator (f j) (y j) ∂(gaussPi k) = ∫⁻ t, (s j).indicator (f j) t ∂(gaussianReal 0 1) := by
    unfold gaussPi
    have := lintegral_map (μ := Measure.pi fun _ : Fin k => gaussianReal 0 1)
      (Measurable.indicator (hfm j) (hs j)) (measurable_pi_apply j)
    rw [← this]
    congr 1
    exact (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) j).map_eq
  rw [hmap, lintegral_indicator (hs j), ← withDensity_apply _ (hs j), ← pn_gaussianReal_shift_density]

theorem pn_gaussPi_shift {k : ℕ} (c : Fin k → ℝ) (E : Set (Fin k → ℝ)) (hE : MeasurableSet E) :
    gaussPi k {x | x + c ∈ E} =
      ∫⁻ y in E, ENNReal.ofReal (∏ j, Real.exp (c j * y j - c j ^ 2 / 2)) ∂(gaussPi k) := by
  have h1 : {x | x + c ∈ E} = (fun x : Fin k → ℝ => x + c) ⁻¹' E := rfl
  rw [h1, ← Measure.map_apply (measurable_add_const c) hE, pn_gaussPi_map_add, pn_pi_shift_withDensity,
    withDensity_apply _ hE]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]

end GwPaper.Pm
