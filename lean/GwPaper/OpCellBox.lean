-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpCellLaw
import GwPaper.OpPrior
import GwQ6.Garble

/-!
# OpCellBox: one planted cell of the physical population, value on boxes

For a fixed planted cell `u`, the 2F vector of the physical population at depth `D` gives every measurable box
`Set.pi univ S` the mass `∏_{i ≠ u} χ²₄(S i) · Qpop D (S u)` — the box value of `GwQ2.plantedLaw n chi4 (Qpop D)`.

## Proof plan
1. `Measure.map_map` and `Measure.map_apply` (measurability: `twoFvec` continuous; `plantMap n u D` measurable from
   `op_measurable_physAmp₂`, `measurable_snd`, `Measurable.update`/`measurable_pi_lambda`; box measurable:
   `MeasurableSet.univ_pi`).
2. `Measure.prod_apply` (the preimage is measurable): mass `= ∫⁻ p, cellNull n {z | twoFvec n (plantMap n u D (p, z)) ∈ box}
   ∂(unifC.prod physDir)`; the integrand is `((cellNull n).map (fun z => plantMap …)).map (twoFvec n) box`
   (`Measure.map_apply` twice) `= GwQ2.plantedLaw n chi4 (ncx2 (lamOf D p.1).toNNReal) box` (`op_cell_plant`)
   `= ∏ i, (update … u (ncx2 …)) i (S i)` (`Measure.pi_pi`) `= (∏_{i≠u} chi4 (S i)) * ncx2 (…) (S u)`
   (`Finset.prod_update_of_mem` / `Finset.mul_prod_erase`).
3. The integrand depends on `p.1` only: `lintegral_prod` with `physDir` a probability measure
   (`lintegral_const`, `measure_univ`), giving `∫⁻ c in Icc 0 1, …` (`unifC`); pull the constant product out
   (`lintegral_const_mul`; measurability of `c ↦ ncx2 (lamOf D c).toNNReal s`: `GwQ1.ncx2` is a `Measure.sum` of
   `ofReal (poisW (λ/2) j) • chi2 (j+1)`, so `Measure.sum_apply` + `Measurable.ennreal_tsum` of continuous coefficients).
4. `GwQ6.popMix_lintegral D (f := s.indicator 1)` (`lintegral_indicator_one`) turns `∫⁻ c in Icc 0 1, ncx2 (…) (S u)` into
   `Qpop D (S u)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private instance op_stdG4_prob : IsProbabilityMeasure stdG4 := by
  unfold stdG4
  infer_instance

private instance op_cellNull_prob (n : ℕ) : IsProbabilityMeasure (cellNull n) := by
  unfold cellNull
  exact Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => stdG4)

private lemma op_twoF4_measurable' : Measurable twoF4 := by
  unfold twoF4
  fun_prop

theorem op_cell_box (n : ℕ) (u : Fin n) (D : ℝ) (S : Fin n → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    ((((unifC.prod physDir).prod (cellNull n)).map (plantMap n u D)).map (twoFvec n)) (Set.pi univ S) =
      (∏ i ∈ univ.erase u, GwQ2.chi4 (S i)) * GwQ6.Qpop D (S u) := by
  have hTV : Measurable (twoFvec n) :=
    Measurable.of_eval fun i => op_twoF4_measurable'.comp (measurable_pi_apply i)
  have hP : Measurable (plantMap n u D) := by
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
  have hbox : MeasurableSet (Set.pi univ S) := MeasurableSet.univ_pi hS
  have hE : MeasurableSet (plantMap n u D ⁻¹' (twoFvec n ⁻¹' Set.pi univ S)) :=
    hP (hTV hbox)
  rw [Measure.map_apply hTV hbox, Measure.map_apply hP (hTV hbox), Measure.prod_apply hE]
  -- the inner measure, for fixed `p`
  have hin : ∀ p : ℝ × Bool × ℝ × ℝ,
      cellNull n (Prod.mk p ⁻¹' (plantMap n u D ⁻¹' (twoFvec n ⁻¹' Set.pi univ S))) =
        (∏ i ∈ univ.erase u, GwQ2.chi4 (S i)) *
          GwQ1.ncx2 (GwQ1.lamOf D p.1).toNNReal (S u) := by
    intro p
    have hPp : Measurable (fun z : Fin n → V4 => plantMap n u D (p, z)) :=
      hP.comp measurable_prodMk_left
    have h := op_cell_plant n u D p
    have hset : Prod.mk p ⁻¹' (plantMap n u D ⁻¹' (twoFvec n ⁻¹' Set.pi univ S)) =
        (fun z : Fin n → V4 => plantMap n u D (p, z)) ⁻¹' (twoFvec n ⁻¹' Set.pi univ S) := rfl
    rw [hset, ← Measure.map_apply hPp (hTV hbox), ← Measure.map_apply hTV hbox, h]
    unfold GwQ2.plantedLaw
    have : ∀ i, SigmaFinite (Function.update (fun _ : Fin n => GwQ2.chi4) u
        (GwQ1.ncx2 (GwQ1.lamOf D p.1).toNNReal) i) := by
      intro i
      by_cases hi : i = u
      · subst hi; simp only [Function.update_self]; infer_instance
      · simp only [Function.update_of_ne hi]; infer_instance
    rw [Measure.pi_pi, ← Finset.mul_prod_erase univ _ (Finset.mem_univ u)]
    rw [Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hmeasg : Measurable (fun p : ℝ × Bool × ℝ × ℝ =>
      cellNull n (Prod.mk p ⁻¹' (plantMap n u D ⁻¹' (twoFvec n ⁻¹' Set.pi univ S)))) :=
    measurable_measure_prodMk_left hE
  have hf : Measurable (fun c : ℝ => (∏ i ∈ univ.erase u, GwQ2.chi4 (S i)) *
      GwQ1.ncx2 (GwQ1.lamOf D c).toNNReal (S u)) := by
    have hq : Measurable (fun c : ℝ => (c, true, (0 : ℝ), (0 : ℝ))) := by fun_prop
    have := hmeasg.comp hq
    simpa only [Function.comp_def, hin] using this
  have hC : (∏ i ∈ univ.erase u, GwQ2.chi4 (S i)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
  simp_rw [hin]
  rw [lintegral_prod (μ := unifC) (ν := physDir)
    (fun p : ℝ × Bool × ℝ × ℝ => (∏ i ∈ univ.erase u, GwQ2.chi4 (S i)) *
      GwQ1.ncx2 (GwQ1.lamOf D p.1).toNNReal (S u)) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  unfold unifC
  rw [lintegral_const_mul' _ _ hC]
  congr 1
  have hind : Measurable ((S u).indicator (fun _ : ℝ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hS u)
  have h1 := GwQ6.popMix_lintegral D hind
  have e : ∀ μ : Measure ℝ, ∫⁻ y, (S u).indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ = μ (S u) :=
    fun μ => lintegral_indicator_one (hS u)
  simp only [e] at h1
  exact h1

end GwPaper.Op
