-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgPsdClosed

/-!
# CgJetMeas: the jet form of the Rice integrand is a Borel function of the jet

## Proof plan
`cgJVal`, `cgJGrad j J i`, `cgJHess j J` are polynomial in the coordinates of `j`, hence continuous
(`unfold cgJVal cgJGrad cgJHess cgJ1 cgJ2`; `continuous_finsetSum`, `continuous_apply`, `Continuous.mul`, `fun_prop`;
matrices: `continuous_pi` twice). The condition set is `⋂ i {|cgJGrad| ≤ c} ∩ {(-(cgJHess)).PosSemidef} ∩ {u - 1500ε ≤ cgJVal}`,
measurable (`measurableSet_le`, `MeasurableSet.iInter`, `cg_measurableSet_preimage_posSemidef` with the continuous
`j ↦ -(cgJHess j J)`). `unfold cgJRice`; `Measurable.ite` (`measurable_const`; `|det|`: `(continuous_abs.comp
(Continuous.matrix_det hH)).measurable`). The classical `Decidable` instance of the `if` must be matched: use
`Measurable.piecewise` after `show` with `Set.piecewise`, or `measurable_of_isClosed`-free route
`(measurable_const.ite hS hdet)` after `simp only [← Set.indicator_apply]`-type rewriting (`Set.indicator` + `congr`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cgjm_cont_J1 (c : Fin 4) (a : Θ) : Continuous fun j : JetIdx → ℝ => cgJ1 j c a := by
  unfold cgJ1
  exact continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_apply _))

private lemma cgjm_cont_J2 (c : Fin 4) (a b : Θ) : Continuous fun j : JetIdx → ℝ => cgJ2 j c a b := by
  unfold cgJ2
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    (continuous_const.mul (continuous_apply _))

private lemma cgjm_cont_val : Continuous fun j : JetIdx → ℝ => cgJVal j := by
  unfold cgJVal
  exact continuous_finsetSum _ fun c _ => (continuous_apply _).pow 2

private lemma cgjm_cont_grad (J : Face) (i : FreeIdx J) :
    Continuous fun j : JetIdx → ℝ => cgJGrad j J i := by
  unfold cgJGrad
  exact continuous_finsetSum _ fun c _ =>
    ((continuous_const.mul (continuous_apply _)).mul (cgjm_cont_J1 c _))

private lemma cgjm_cont_hess (J : Face) : Continuous fun j : JetIdx → ℝ => cgJHess j J := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro i'
  unfold cgJHess
  exact continuous_finsetSum _ fun c _ =>
    (continuous_const.mul ((((cgjm_cont_J1 c _).mul (cgjm_cont_J1 c _))).add
      ((continuous_apply _).mul (cgjm_cont_J2 c _ _)))) 

theorem cg_jRice_measurable (J : Face) (u ε : ℝ) : Measurable (cgJRice J u ε) := by
  have hneg : Continuous fun j : JetIdx → ℝ => -(cgJHess j J) := (cgjm_cont_hess J).neg
  have h1 : MeasurableSet {j : JetIdx → ℝ | ∀ i : FreeIdx J, |cgJGrad j J i| ≤ (1 + 1 / 10 ^ 6) * ε} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((cgjm_cont_grad J i).abs.measurable) measurable_const
  have h2 : MeasurableSet {j : JetIdx → ℝ | (-(cgJHess j J)).PosSemidef} :=
    cg_measurableSet_preimage_posSemidef hneg
  have h3 : MeasurableSet {j : JetIdx → ℝ | u - 1500 * ε ≤ cgJVal j} :=
    measurableSet_le measurable_const cgjm_cont_val.measurable
  have hS : MeasurableSet {j : JetIdx → ℝ | (∀ i : FreeIdx J, |cgJGrad j J i| ≤ (1 + 1 / 10 ^ 6) * ε) ∧
      (-(cgJHess j J)).PosSemidef ∧ u - 1500 * ε ≤ cgJVal j} := by
    simp only [Set.ofPred_and]
    exact h1.inter (h2.inter h3)
  have hdet : Measurable fun j : JetIdx → ℝ => |(cgJHess j J).det| :=
    (continuous_abs.comp (cgjm_cont_hess J).matrix_det).measurable
  unfold cgJRice
  exact Measurable.ite hS hdet measurable_const

end GwPaper.Cr
