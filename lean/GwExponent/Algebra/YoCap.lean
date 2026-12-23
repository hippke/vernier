-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# The cost cap with alarm on timeout (package `YoCap`, part Yo)

Statements. On a measurable space `Ω` (outcomes of data and coins), a randomised test `a : Ω → [0,1]` with cost
`W : Ω → [0, ∞)` (both measurable), cap `K > 0`; `capTest a W K` = `a` if `W ≤ K`, alarm (`1`) otherwise.
* `capTest ∈ [0,1]`, measurable, `a ≤ capTest` pointwise; the capped cost `min W K ≤ K` (worst case);
* power not lowered: `∫ a dP₁ ≤ ∫ capTest dP₁` for EVERY probability measure `P₁`;
* null size: if `∫ W dP₀ ≤ η K` then `∫ capTest dP₀ ≤ ∫ a dP₀ + η` (Markov).
Source: ONE_BIT.md sect. "Digital costs": "With expected noise work `W`, a hard limit of `W/η` and alarm on timeout
changes null size by at most `η` (Markov) and cannot lower power" (here the limit is any `K` with `E₀W ≤ ηK`; the
note's `K = E₀W/η` is the case of equality).

Proof plan.
* Range, monotonicity: `unfold capTest; split_ifs` with `ha01`.
* Measurability: `Measurable.ite (measurableSet_le hW measurable_const) ha measurable_const`.
* Power: `integral_mono` (both integrable: bounded measurable on a probability space).
* Null: pointwise `capTest - a ≤ 1{K < W}` (`Set.indicator`; cases); integrate
  (`integral_mono`, `integral_indicator_one`/`integral_indicator`, `measureReal_def`), Markov
  `P₀(K < W) ≤ P₀(K ≤ W) ≤ ∫ W / K` (`mul_meas_ge_le_integral_of_nonneg`, `ENNReal.toReal_mono`), `∫W/K ≤ η`
  (`div_le_iff₀ hK`).
-/

open MeasureTheory

namespace GwExponent.Algebra

variable {Ω : Type*}

/-- The cap value is `a ω` when the cost is at most `K`, and `1` otherwise, so it lies in `[0,1]`. -/
theorem yo_capTest_mem (a W : Ω → ℝ) (K : ℝ) (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ω : Ω) :
    0 ≤ capTest a W K ω ∧ capTest a W K ω ≤ 1 := by
  unfold capTest
  split_ifs
  · exact ha01 ω
  · exact ⟨zero_le_one, le_rfl⟩

/-- The cap never lowers the test: `a ≤ capTest a W K` pointwise. -/
theorem yo_capTest_ge (a W : Ω → ℝ) (K : ℝ) (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ω : Ω) :
    a ω ≤ capTest a W K ω := by
  unfold capTest
  split_ifs
  · exact le_rfl
  · exact (ha01 ω).2

/-- Measurability of the capped test: an `ite` on the measurable set `{W ≤ K}`. -/
theorem yo_capTest_measurable [MeasurableSpace Ω] {a W : Ω → ℝ} (K : ℝ) (ha : Measurable a)
    (hW : Measurable W) : Measurable (capTest a W K) := by
  unfold capTest
  exact Measurable.ite (measurableSet_le hW measurable_const) ha measurable_const

/-- The capped cost never exceeds the cap `K`. -/
theorem yo_cap_cost (W : Ω → ℝ) (K : ℝ) (ω : Ω) : min (W ω) K ≤ K := by
  exact min_le_right _ _

/-- A bounded measurable function with values in `[0,1]` is integrable on a probability measure. -/
private lemma yo_cap_integrable_of_bound [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f P :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
      exact (hb ω).2)

/-- Pointwise, the gain of the cap over `a` is at most the indicator of `{K < W}`. -/
private lemma yo_capTest_sub_le (a W : Ω → ℝ) (K : ℝ) (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ω : Ω) :
    capTest a W K ω - a ω ≤ {ω | K < W ω}.indicator (1 : Ω → ℝ) ω := by
  unfold capTest
  split_ifs with h
  · have hnot : ω ∉ {ω | K < W ω} := fun hK => absurd h (not_le.mpr hK)
    rw [Set.indicator_of_notMem hnot, sub_self]
  · have hK : ω ∈ {ω | K < W ω} := not_le.mp h
    rw [Set.indicator_of_mem hK, Pi.one_apply]
    linarith [(ha01 ω).1]

/-- Power is not lowered by the cap, for every probability measure. -/
theorem yo_cap_power [MeasurableSpace Ω] (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (a W : Ω → ℝ) (K : ℝ)
    (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ha : Measurable a) (hW : Measurable W) :
    ∫ ω, a ω ∂P₁ ≤ ∫ ω, capTest a W K ω ∂P₁ := by
  exact integral_mono (yo_cap_integrable_of_bound P₁ ha ha01)
    (yo_cap_integrable_of_bound P₁ (yo_capTest_measurable K ha hW) (yo_capTest_mem a W K ha01))
    (fun ω => yo_capTest_ge a W K ha01 ω)

/-- Null size: the cap raises the null acceptance by at most `η` when the expected cost is at most `η K`
(Markov's inequality `K P₀(K ≤ W) ≤ E₀ W`). -/
theorem yo_cap_null [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (a W : Ω → ℝ)
    {K η : ℝ} (hK : 0 < K) (ha01 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (ha : Measurable a) (hW : Measurable W)
    (hW0 : ∀ ω, 0 ≤ W ω) (hWi : Integrable W P₀) (hWK : ∫ ω, W ω ∂P₀ ≤ η * K) :
    ∫ ω, capTest a W K ω ∂P₀ ≤ ∫ ω, a ω ∂P₀ + η := by
  have hcap_int := yo_cap_integrable_of_bound P₀ (yo_capTest_measurable K ha hW)
    (yo_capTest_mem a W K ha01)
  have ha_int := yo_cap_integrable_of_bound P₀ ha ha01
  have hind_meas : MeasurableSet {ω | K < W ω} := measurableSet_lt measurable_const hW
  have hind_int : Integrable ({ω | K < W ω}.indicator (1 : Ω → ℝ)) P₀ :=
    (integrable_const (1 : ℝ)).indicator hind_meas
  -- integrate the pointwise bound: E₀ capTest - E₀ a ≤ P₀(K < W)
  have h1 : ∫ ω, (capTest a W K ω - a ω) ∂P₀ ≤ ∫ ω, {ω | K < W ω}.indicator (1 : Ω → ℝ) ω ∂P₀ :=
    integral_mono (hcap_int.sub ha_int) hind_int (fun ω => yo_capTest_sub_le a W K ha01 ω)
  rw [integral_sub hcap_int ha_int, integral_indicator_one hind_meas] at h1
  -- Markov: K P₀(K ≤ W) ≤ E₀ W ≤ η K
  have hmk : K * P₀.real {x | K ≤ W x} ≤ ∫ ω, W ω ∂P₀ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hW0) hWi K
  have hsub : P₀.real {ω | K < W ω} ≤ P₀.real {x | K ≤ W x} :=
    measureReal_mono (fun ω (hω : K < W ω) => le_of_lt hω)
  have hKp : K * P₀.real {ω | K < W ω} ≤ K * η := by
    calc K * P₀.real {ω | K < W ω} ≤ K * P₀.real {x | K ≤ W x} :=
          mul_le_mul_of_nonneg_left hsub hK.le
      _ ≤ ∫ ω, W ω ∂P₀ := hmk
      _ ≤ η * K := hWK
      _ = K * η := mul_comm _ _
  have hp : P₀.real {ω | K < W ω} ≤ η := le_of_mul_le_mul_left hKp hK
  linarith

end GwExponent.Algebra
