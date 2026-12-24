-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpCellBox

/-!
# OpCellAlt: the alternative law of the 2F vector is GwQ2's population alternative

`(cellAlt n D).map (twoFvec n) = GwQ2.altLaw n chi4 (Qpop D)`: the physical 4-vector cell model, observed through its
2F values, IS the independent-cell model of GwQ2/GwQ6/Ik (whose `Qpop D` was built from the isotropic/2F convention).

## Proof plan
* `op_cell_planted_law`: `Measure.pi_eq` (`MeasureTheory.Measure.pi_eq`: a measure that agrees with
  `∏ μ i (s i)` on measurable boxes equals `Measure.pi μ`; sigma-finiteness of `chi4`, `Qpop D` — both probability measures,
  `GwQ6`/`GwQ1` instances) applied with `op_cell_box`, after rewriting
  `∏ i, (update (fun _ => chi4) u (Qpop D)) i (S i) = (∏_{i ∈ univ.erase u} chi4 (S i)) * Qpop D (S u)`
  (`Finset.mul_prod_erase`, `Function.update_self`, `Function.update_of_ne`).
* `op_cell_alt_law`: `cellAlt` is `n⁻¹ • ∑ u`; `Measure.map_smul`, `Measure.map_sum` (finite sum; `Measure.map` is additive
  for measurable maps: `Measure.map_add`), then `op_cell_planted_law` termwise and `GwQ2.altLaw` unfolds to the same shape.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma opca_twoF4_measurable : Measurable twoF4 := by
  unfold twoF4
  fun_prop

private lemma opca_twoFvec_measurable (n : ℕ) : Measurable (twoFvec n) :=
  Measurable.of_eval fun i => opca_twoF4_measurable.comp (measurable_pi_apply i)

private lemma opca_plantMap_measurable (n : ℕ) (u : Fin n) (D : ℝ) : Measurable (plantMap n u D) := by
  unfold plantMap
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable (fun q : (ℝ × Bool × ℝ × ℝ) × (Fin n → V4) =>
      q.2 u + Real.sqrt (GwQ1.Rdepth D) • physAmp q.1.1 q.1.2) := by
    have h2 : Measurable (fun q : (ℝ × Bool × ℝ × ℝ) × (Fin n → V4) => physAmp q.1.1 q.1.2) :=
      op_measurable_physAmp₂.comp measurable_fst
    have h3 : Measurable (fun q : (ℝ × Bool × ℝ × ℝ) × (Fin n → V4) =>
        Real.sqrt (GwQ1.Rdepth D) • physAmp q.1.1 q.1.2) := by
      refine Measurable.of_eval fun k => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact measurable_const.mul ((measurable_pi_apply k).comp h2)
    exact ((measurable_pi_apply u).comp measurable_snd).add h3
  by_cases hi : i = u
  · subst hi
    simp only [Function.update_self]
    exact h1
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_snd

theorem op_cell_planted_law (n : ℕ) (u : Fin n) (D : ℝ) :
    (((unifC.prod physDir).prod (cellNull n)).map (plantMap n u D)).map (twoFvec n) =
      GwQ2.plantedLaw n GwQ2.chi4 (GwQ6.Qpop D) u := by
  have : ∀ i, SigmaFinite (Function.update (fun _ : Fin n => GwQ2.chi4) u (GwQ6.Qpop D) i) := by
    intro i
    by_cases hi : i = u
    · subst hi; simp only [Function.update_self]; infer_instance
    · simp only [Function.update_of_ne hi]; infer_instance
  unfold GwQ2.plantedLaw
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [op_cell_box n u D S hS, ← Finset.mul_prod_erase univ _ (Finset.mem_univ u), Function.update_self,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem op_cell_alt_law (n : ℕ) (D : ℝ) :
    (cellAlt n D).map (twoFvec n) = GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) := by
  refine Measure.ext fun s hs => ?_
  have hTV := opca_twoFvec_measurable n
  rw [Measure.map_apply hTV hs]
  unfold cellAlt GwQ2.altLaw
  rw [Measure.smul_apply, Measure.smul_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← op_cell_planted_law n u D, Measure.map_apply hTV hs,
    Measure.map_apply (opca_plantMap_measurable n u D) (hTV hs)]

end GwPaper.Op
