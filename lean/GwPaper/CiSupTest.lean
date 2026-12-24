-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiKboxDense

/-!
# CiSupTest: the supremum test is a measurable test, and it rejects whenever a continuous field exceeds the
threshold at one point of `K` (package of part Ci)

Statements:
* `ci_supStat_measurable`: `supStat : (Θ → ℝ) → ℝ≥0∞` is measurable for the product σ-algebra on `Obs`.
* `ci_supTest_isTest`: `supTest x` is a statistical test (measurable, values in `[0,1]`).
* `ci_supTest_nonneg`, `ci_supTest_le_one`.
* `ci_le_supStat`: for a continuous `f` and `θ₀ ∈ K`, `ofReal (f θ₀) ≤ supStat (K.indicator f)`.
* `ci_supTest_eq_one`: if moreover `x ≤ f θ₀` then `supTest x (K.indicator f) = 1`.

## Proof plan
* `ci_supStat_measurable`: `supStat y = ⨆ θ ∈ KboxQ, ofReal (y θ)`; rewrite the bounded supremum as a supremum over
  the countable subtype (`iSup_subtype'`, `ci_kboxQ_countable.to_subtype` gives `Countable KboxQ`), then
  `Measurable.iSup` (countable index) of `ENNReal.measurable_ofReal.comp (measurable_pi_apply θ)`.
  (Alternative: `Measurable.biSup` with `ci_kboxQ_countable`.)
* `ci_supTest_isTest`: `⟨(measurable_const.indicator (measurableSet_le measurable_const ci_supStat_measurable)), _⟩`;
  values: `Set.indicator_apply`, `split_ifs`, `Pi.one_apply`; `0 ∈ Icc 0 1`, `1 ∈ Icc 0 1`.
* `ci_le_supStat`: `θ₀ ∈ closure KboxQ` (`ci_kbox_subset_closure`); take a sequence `θₙ ∈ KboxQ`, `θₙ → θ₀`
  (`mem_closure_iff_seq_limit`). On `KboxQ ⊆ K` the indicator equals `f` (`ci_kboxQ_subset`,
  `Set.indicator_of_mem`), so `ofReal (f θₙ) ≤ supStat (K.indicator f)` (`le_iSup₂_of_le θₙ hθₙ le_rfl`).
  Continuity: `ofReal ∘ f ∘ θₙ → ofReal (f θ₀)` (`ENNReal.continuous_ofReal`, `hf.tendsto`), and
  `le_of_tendsto'` gives the claim.
* `ci_supTest_eq_one`: `supTest x y = 1` iff `ofReal x ≤ supStat y` (`Set.indicator_of_mem`, `Pi.one_apply`);
  `ENNReal.ofReal_le_ofReal hx` then `ci_le_supStat`.

-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

theorem ci_supStat_measurable : Measurable supStat := by
  have : Countable KboxQ := ci_kboxQ_countable.to_subtype
  have hsub : ∀ y : Obs, supStat y = ⨆ θ : KboxQ, ENNReal.ofReal (y θ) := by
    intro y
    unfold supStat
    exact (iSup_subtype'' KboxQ (fun θ : Θ => ENNReal.ofReal (y θ))).symm
  have hfun : supStat = fun y : Obs => ⨆ θ : KboxQ, ENNReal.ofReal (y θ) := funext hsub
  rw [hfun]
  exact Measurable.iSup fun θ : KboxQ => ENNReal.measurable_ofReal.comp (measurable_pi_apply (θ : Θ))

theorem ci_supTest_isTest (x : ℝ) : TauCeti.IsStatisticalTest (supTest x) := by
  refine ⟨?_, fun y => ?_⟩
  · unfold supTest
    exact measurable_one.indicator (measurableSet_le measurable_const ci_supStat_measurable)
  · unfold supTest
    rw [Set.indicator_apply]
    split_ifs <;> norm_num

theorem ci_supTest_nonneg (x : ℝ) (y : Obs) : 0 ≤ supTest x y := by
  exact ((ci_supTest_isTest x).2 y).1

theorem ci_supTest_le_one (x : ℝ) (y : Obs) : supTest x y ≤ 1 := by
  exact ((ci_supTest_isTest x).2 y).2

theorem ci_le_supStat {f : Θ → ℝ} (hf : Continuous f) {θ₀ : Θ} (h0 : θ₀ ∈ Kbox) :
    ENNReal.ofReal (f θ₀) ≤ supStat (Kbox.indicator f) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (ci_kbox_subset_closure h0)
  have hle : ∀ n, ENNReal.ofReal (f (u n)) ≤ supStat (Kbox.indicator f) := by
    intro n
    unfold supStat
    exact le_iSup₂_of_le (u n) (hu n)
      (le_of_eq (by rw [Set.indicator_of_mem (ci_kboxQ_subset (hu n))]))
  have hT : Tendsto (fun n => ENNReal.ofReal (f (u n))) atTop (𝓝 (ENNReal.ofReal (f θ₀))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hf.tendsto θ₀).comp hlim)
  exact le_of_tendsto' hT hle

theorem ci_supTest_eq_one {x : ℝ} {f : Θ → ℝ} (hf : Continuous f) {θ₀ : Θ} (h0 : θ₀ ∈ Kbox)
    (hx : x ≤ f θ₀) : supTest x (Kbox.indicator f) = 1 := by
  have hmem : Kbox.indicator f ∈ {y : Obs | ENNReal.ofReal x ≤ supStat y} :=
    (ENNReal.ofReal_le_ofReal hx).trans (ci_le_supStat hf h0)
  unfold supTest
  rw [Set.indicator_of_mem hmem]
  rfl

end GwPaper.Cr
