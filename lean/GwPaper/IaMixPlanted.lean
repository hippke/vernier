-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaBridge
import GwQ4.Q2Alt

/-!
# Ia (group Ik), package `IaMixPlanted`: the planted law of the population is the orientation average

(all four proofs were tested and are given below; Poisson-series manipulations; the pattern is `GwQ1.planted_gauss` in `GwQ4/Q2Alt.lean`
without the Gaussian part).

Paper Sect. 4.1 (population with `c ~ U(0,1)`): for every planted cell `u` and measurable event `A`,
`plantedLaw(Qpop D)(A) = ∫_0^1 plantedLaw(ncx2 λ(D,c))(A) dc`. Both sides are Poisson mixtures of the laws
`P_j = ⊗(chi2 1 except chi2 (j+1) in cell u)`: weights `p_j(λ/2)` (`GwQ1.ncx2` is defined this way) and the
population weights `w_j = ∫_0^1 p_j(λ(D,c)/2) dc` (`GwQ1.lamPop_withDensity`, `GwQ1.lintegral_poisW_eq_wPois`).

## Statements
* `ia_planted_series`: `plantedLaw(ncx2 λ) u = Σ_j p_j(λ/2) • P_j`.
* `ia_planted_pop_series`: `plantedLaw(Qpop D) u = Σ_j w_j • P_j`.
* `ia_measurable_planted_apply`: `c ↦ plantedLaw(ncx2 λ(D,c)) u A` is measurable.
* `ia_planted_mix_apply`: `∫⁻_{[0,1]} plantedLaw(ncx2 λ(D,c)) u A dc = plantedLaw(Qpop D) u A`.

## Proof plan (each step below compiled in a test file)
* `ia_planted_series`: `unfold GwQ2.plantedLaw; rw [GwQ1.chi4_eq_chi2, GwQ1.ncx2]`;
  `exact GwQ1.pi_update_sum u (GwQ1.chi2 1) _ _ (by rw [← GwQ1.ncx2]; infer_instance)` (as in `GwQ1.planted_gauss`,
  `hpt`; the instances `IsProbabilityMeasure (chi2 (j+1))` exist in `GwQ1.Erlang`).
* `ia_planted_pop_series`: `unfold GwQ2.plantedLaw GwQ6.Qpop; rw [GwQ1.lamPop_withDensity, GwQ1.chi4_eq_chi2]`
  (rewrite `lamPop_withDensity` FIRST: its left side contains `chi4`);
  `exact GwQ1.pi_update_sum u (GwQ1.chi2 1) _ _ (by rw [← GwQ1.lamPop_withDensity]; infer_instance)`
  (instance `GwQ1.isProbabilityMeasure_lamPop`).
* `ia_measurable_planted_apply` (tested):
  ```
  simp_rw [ia_planted_series, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun j => ?_
  simp only [lamNN]
  exact ((GwQ1.continuous_poisW_lamOf D j).measurable.ennreal_ofReal).mul_const _
  ```
* `ia_planted_mix_apply`: `simp_rw [ia_planted_series, ia_lamNN_eq]`; then
  `rw [GwQ1.mix_lintegral D _ A hA, ia_planted_pop_series]` (`mix_lintegral` has exactly the form
  `∫⁻ c in Icc 0 1, (Measure.sum fun j => ofReal (poisW (((lamOf D c).toNNReal : ℝ) / 2) j) • P j) A
  = (Measure.sum fun j => ofReal (wPois D j) • P j) A`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_planted_series (n : ℕ) (u : Fin n) (lam : ℝ≥0) :
    GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 lam) u =
      Measure.sum (fun j : ℕ => ENNReal.ofReal (GwQ1.poisW ((lam : ℝ) / 2) j) •
        Measure.pi (Function.update (fun _ : Fin n => GwQ1.chi2 1) u (GwQ1.chi2 (j + 1)))) := by
  unfold GwQ2.plantedLaw
  rw [GwQ1.chi4_eq_chi2, GwQ1.ncx2]
  exact GwQ1.pi_update_sum u (GwQ1.chi2 1) _ _ (by rw [← GwQ1.ncx2]; infer_instance)

theorem ia_planted_pop_series (n : ℕ) (u : Fin n) (D : ℝ) :
    GwQ2.plantedLaw n GwQ2.chi4 (GwQ6.Qpop D) u =
      Measure.sum (fun j : ℕ => ENNReal.ofReal (GwQ2.wPois D j) •
        Measure.pi (Function.update (fun _ : Fin n => GwQ1.chi2 1) u (GwQ1.chi2 (j + 1)))) := by
  unfold GwQ2.plantedLaw GwQ6.Qpop
  rw [GwQ1.lamPop_withDensity, GwQ1.chi4_eq_chi2]
  exact GwQ1.pi_update_sum u (GwQ1.chi2 1) _ _ (by rw [← GwQ1.lamPop_withDensity]; infer_instance)

theorem ia_measurable_planted_apply (n : ℕ) (u : Fin n) (D : ℝ) {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) :
    Measurable fun c : ℝ => GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 (lamNN D c)) u A := by
  simp_rw [ia_planted_series, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun j => ?_
  simp only [lamNN]
  exact ((GwQ1.continuous_poisW_lamOf D j).measurable.ennreal_ofReal).mul_const _

theorem ia_planted_mix_apply (n : ℕ) (u : Fin n) (D : ℝ) {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, GwQ2.plantedLaw n GwQ2.chi4 (GwQ1.ncx2 (lamNN D c)) u A =
      GwQ2.plantedLaw n GwQ2.chi4 (GwQ6.Qpop D) u A := by
  simp_rw [ia_planted_series, ia_lamNN_eq]
  rw [GwQ1.mix_lintegral D _ A hA, ia_planted_pop_series]

end GwPaper.Ik
