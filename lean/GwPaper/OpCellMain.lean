-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpCellAlt
import GwPaper.IfMain
import GwPaper.IfBridge

/-!
# OpCellMain: independent-cell bounds under the physical prior, for tests of the 2F values

The 4-vector cell model with the physical orientation prior, observed through the cells' 2F values, has exactly the
laws of GwQ2's model (`op_cell_null_law`, `op_cell_alt_law`). Hence every statement of group Ik/If about tests of the 2F
values holds verbatim for the physical population:
* `op_cell_upper`: no test of the 2F values of size `≤ 0.01` reaches population power `0.9` at `D ≥ 145.8`
  (`Ik.if_capped_headline`).
* `op_cell_reach`: the maximum test at `tThr = 121.5926` has size `≤ 0.01` and power `≥ 0.9` at `D = 145.26`
  (`Ik.if_maxTest_certified`).
NOT covered (and false in general, see the design notes of part Op): tests that use the
cells' 4-vectors (their polarisation content) instead of their 2F values.

## Proof plan
* `op_cell_size`, `op_cell_power`: `(integral_map (measurable_twoFvec).aemeasurable hψ.1.aestronglyMeasurable).symm`
  (`twoFvec` measurable: `measurable_pi_lambda`, `Finset.measurable_sum`, `measurable_pi_apply`), then
  `op_cell_null_law` / `op_cell_alt_law`. (`hψ.1 : Measurable ψ` from `TauCeti.IsStatisticalTest`.)
* `op_cell_upper`: rewrite both integrals with `op_cell_size`, `op_cell_power` and apply `Ik.if_capped_headline`.
* `op_cell_reach`: the indicator of `GwQ1.maxTest` is a statistical test (`measurableSet` of `{y | ∃ i, t < y i}` as a finite
  union, `Set.indicator` values in `{0,1}`); rewrite with `op_cell_size`/`op_cell_power` and use `Ik.if_maxTest_certified`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma opcm_twoF4_measurable : Measurable twoF4 := by
  unfold twoF4
  fun_prop

private lemma opcm_twoFvec_measurable (n : ℕ) : Measurable (twoFvec n) :=
  Measurable.of_eval fun i => opcm_twoF4_measurable.comp (measurable_pi_apply i)

theorem op_cell_size (n : ℕ) (ψ : (Fin n → ℝ) → ℝ) (hψ : TauCeti.IsStatisticalTest ψ) :
    ∫ y, ψ (twoFvec n y) ∂cellNull n = ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 := by
  rw [← op_cell_null_law n]
  exact (integral_map (opcm_twoFvec_measurable n).aemeasurable
    hψ.measurable.aestronglyMeasurable).symm

theorem op_cell_power (n : ℕ) (D : ℝ) (ψ : (Fin n → ℝ) → ℝ) (hψ : TauCeti.IsStatisticalTest ψ) :
    ∫ y, ψ (twoFvec n y) ∂cellAlt n D = ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) := by
  rw [← op_cell_alt_law n D]
  exact (integral_map (opcm_twoFvec_measurable n).aemeasurable
    hψ.measurable.aestronglyMeasurable).symm

/-- **Independent cells, physical prior, tests of the 2F values: `D90 < 145.8`.** -/
theorem op_cell_upper : ∀ D' : ℝ, 729 / 5 ≤ D' →
    ∀ ψ : (Fin GwQ2.nCells → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ y, ψ (twoFvec GwQ2.nCells y) ∂cellNull GwQ2.nCells ≤ 1 / 100 →
        ∫ y, ψ (twoFvec GwQ2.nCells y) ∂cellAlt GwQ2.nCells D' < 9 / 10 := by
  intro D' hD' ψ hψ hs
  rw [op_cell_size GwQ2.nCells ψ hψ] at hs
  rw [op_cell_power GwQ2.nCells D' ψ hψ]
  exact Ik.if_capped_headline D' hD' ψ hψ hs

/-- **Independent cells, physical prior: the maximum-2F test reaches `D90 = 145.26`.** -/
theorem op_cell_reach :
    ∫ y, (GwQ1.maxTest GwQ2.nCells GwQ1.tThr).indicator (1 : (Fin GwQ2.nCells → ℝ) → ℝ)
        (twoFvec GwQ2.nCells y) ∂cellNull GwQ2.nCells ≤ 1 / 100 ∧
      9 / 10 ≤ ∫ y, (GwQ1.maxTest GwQ2.nCells GwQ1.tThr).indicator (1 : (Fin GwQ2.nCells → ℝ) → ℝ)
        (twoFvec GwQ2.nCells y) ∂cellAlt GwQ2.nCells (7263 / 50) := by
  have hψ : TauCeti.IsStatisticalTest
      ((GwQ1.maxTest GwQ2.nCells GwQ1.tThr).indicator (1 : (Fin GwQ2.nCells → ℝ) → ℝ)) :=
    TauCeti.isStatisticalTest_indicator_one_iff.mpr (GwQ1.measurableSet_maxTest _ _)
  rw [op_cell_size GwQ2.nCells _ hψ, op_cell_power GwQ2.nCells (7263 / 50) _ hψ]
  exact Ik.if_maxTest_certified

end GwPaper.Op
