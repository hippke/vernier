-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmMarginal

/-!
# Tm: the hitting tail of a step equals the one-cell signal tail

With free information `nullF Na ν` and densities `rhoF lr anc`, the quantity `Hitting.tailProbM` (P1(LR_U(F) ≥ l)
averaged over the planted upper cell) equals `sigTail ν lr l` = P_sig(lr ≥ l), whatever the ancestor map.
Also the integrability facts that `Hitting.hitProbM_le_tail` and `Hitting.test_advantageM_le` need.

Proof plan.
* `measurable_rhoF`: `hlr.comp (measurable_pi_apply (anc u))`.
* `integrable_rhoF`: `integrable_nullF_eval` with `g = fun x => (lr x : ℝ)`.
* `integral_rhoF`: `integral_nullF_eval` and `h1`.
* `tailProbM_rhoF`: unfold `Hitting.tailProbM`, `Hitting.lawM`; rewrite each summand with
  `integral_withDensity_eq_integral_smul` (as in `Hitting.hitProbM_le_tail`, `htail`) to
  `∫ f, (lr (f (anc u)) : ℝ) * 1{l ≤ lr (f (anc u))} ∂nullF`, then `integral_nullF_eval` with
  `g x = (lr x : ℝ) * (if l ≤ lr x then 1 else 0)` (measurable: `Measurable.ite`, `measurableSet_le`). Every
  summand is `sigTail ν lr l`; `Finset.sum_const`, `card_univ`, `Fintype.card_fin`, and `(Nb : ℝ)⁻¹ * Nb = 1`
  (`hNb`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

theorem measurable_rhoF {Na Nb : ℕ} (lr : X → ℝ≥0) (hlr : Measurable lr) (anc : Fin Nb → Fin Na) (u : Fin Nb) :
    Measurable (rhoF lr anc u) := by
  unfold rhoF
  exact hlr.comp (measurable_pi_apply (anc u))

theorem integrable_rhoF {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (anc : Fin Nb → Fin Na) (u : Fin Nb) :
    Integrable (fun f => (rhoF lr anc u f : ℝ)) (nullF Na ν) := by
  unfold rhoF
  exact integrable_nullF_eval Na ν (anc u) (fun x => (lr x : ℝ)) hlr.coe_nnreal_real hint

theorem integral_rhoF {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (h1 : ∫ x, (lr x : ℝ) ∂ν = 1) (anc : Fin Nb → Fin Na) (u : Fin Nb) :
    ∫ f, (rhoF lr anc u f : ℝ) ∂(nullF Na ν) = 1 := by
  unfold rhoF
  rw [integral_nullF_eval Na ν (anc u) (fun x => (lr x : ℝ)) hlr.coe_nnreal_real]
  exact h1

theorem tailProbM_rhoF {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (anc : Fin Nb → Fin Na) (hNb : 0 < Nb) (l : ℝ) :
    Hitting.tailProbM (nullF Na ν) (rhoF lr anc) l = sigTail ν lr l := by
  have hind : Measurable (fun x : X => (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0)) :=
    hlr.coe_nnreal_real.mul (Measurable.ite (measurableSet_le measurable_const hlr.coe_nnreal_real)
      measurable_const measurable_const)
  have hu : ∀ u : Fin Nb, ∫ f, (if l ≤ (rhoF lr anc u f : ℝ) then (1 : ℝ) else 0)
      ∂(Hitting.lawM (nullF Na ν) (rhoF lr anc) u) = sigTail ν lr l := by
    intro u
    unfold Hitting.lawM
    rw [integral_withDensity_eq_integral_smul (measurable_rhoF lr hlr anc u)]
    have : ∀ f : Fin Na → X, (rhoF lr anc u f) • (if l ≤ (rhoF lr anc u f : ℝ) then (1 : ℝ) else 0)
        = (fun x : X => (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0)) (f (anc u)) := by
      intro f
      by_cases h : l ≤ (lr (f (anc u)) : ℝ) <;> simp [rhoF, NNReal.smul_def, h]
    simp_rw [this]
    rw [integral_nullF_eval Na ν (anc u) _ hind]
    rfl
  unfold Hitting.tailProbM
  simp_rw [hu]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (Nb : ℝ) ≠ 0 := by positivity
  field_simp

end GwPaper.Tm
