-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# The sign mean of a Gaussian as an integral of the density (package `YoSignMeanInt`, part Yo)

Statements.
* `gSignMean (-c) = -gSignMean c` (odd);
* for `c ≥ 0`: `gSignMean c = ∫_{-c}^{c} φ(t) dt`, `φ = gaussianPDFReal 0 1`.

Proof plan.
* `P_c(Ioi 0) = P_0(Ioi (-c))`: `gaussianReal_map_add_const` (`(gaussianReal 0 1).map (· + c) = gaussianReal c 1`),
  `Measure.map_apply (measurable_add_const c) measurableSet_Ioi`, preimage `{t | 0 < t + c} = Ioi (-c)`.
* Odd: `P_0(Ioi c) = P_0(Iio (-c))` (`gaussianReal_map_neg`, preimage), `P_0(Iio(-c)) + P_0(Ici(-c)) = 1`,
  `P_0(Ici (-c)) = P_0(Ioi (-c))` (no atoms: `Measure.measure_Ici`-free: `Ici = Ioi ∪ {pt}`, `measure_singleton`
  with `noAtoms_gaussianReal`), so `P_{-c}(Ioi 0) = 1 - P_c(Ioi 0)`; `unfold gSignMean`; `ring`.
* Integral: `2 P_0(Ioi(-c)) - 1 = P_0(Ioi(-c)) - P_0(Ioi c) = P_0(Ioc(-c, c))` (symmetry as above,
  `measure_diff`/`Set.Ioi_diff_Ioi`-type set identity `Ioi (-c) \ Ioi c = Ioc (-c) c`);
  `gaussianReal_apply_eq_integral 0 one_ne_zero` (`P(s) = ofReal (∫_s pdf)`), `ENNReal.toReal_ofReal`
  (`setIntegral_nonneg`, `gaussianPDFReal_nonneg`), `intervalIntegral.integral_of_le` (`-c ≤ c`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- `P_c(Ioi 0) = P_0(Ioi (-c))`. -/
private lemma yo_sm_shift (c : ℝ) :
    ((gaussianReal c 1) (Set.Ioi 0)).toReal = ((gaussianReal 0 1) (Set.Ioi (-c))).toReal := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 1) c
  rw [zero_add] at h
  rw [← h, Measure.map_apply (measurable_add_const c) measurableSet_Ioi]
  congr 3
  ext t; simp [neg_lt_iff_pos_add]

/-- Symmetry of the standard Gaussian: `P_0(Ioi c) = P_0(Iio (-c))`. -/
private lemma yo_sm_symm (c : ℝ) :
    ((gaussianReal 0 1) (Set.Ioi c)).toReal = ((gaussianReal 0 1) (Set.Iio (-c))).toReal := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  conv_lhs => rw [← h]
  rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  congr 3
  ext t; simp

/-- `P_0(Ioi c) + P_0(Ioi (-c)) = 1` (no atoms). -/
private lemma yo_sm_sum (c : ℝ) :
    ((gaussianReal 0 1) (Set.Ioi c)).toReal + ((gaussianReal 0 1) (Set.Ioi (-c))).toReal = 1 := by
  rw [yo_sm_symm]
  have hp : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have h1 : (gaussianReal 0 1) (Set.Iio (-c) ∪ Set.Ioi (-c)) = 1 := by
    have hset : (Set.Iio (-c) ∪ Set.Ioi (-c)) = ({-c} : Set ℝ)ᶜ := by
      ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact lt_or_lt_iff_ne
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hset, prob_compl_eq_one_sub (measurableSet_singleton _), measure_singleton]; simp
  rw [measure_union (Set.disjoint_left.2 fun t h1 h2 => lt_asymm h1 h2) measurableSet_Ioi] at h1
  have := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this

theorem yo_gSignMean_neg (c : ℝ) : gSignMean (-c) = -gSignMean c := by
  unfold gSignMean
  rw [yo_sm_shift, yo_sm_shift, neg_neg]
  have := yo_sm_sum c
  linarith

theorem yo_gSignMean_eq_integral {c : ℝ} (hc : 0 ≤ c) :
    gSignMean c = ∫ t in (-c)..c, gaussianPDFReal 0 1 t := by
  have hcc : -c ≤ c := by linarith
  unfold gSignMean
  rw [yo_sm_shift]
  have hs := yo_sm_sum c
  have hdiff : (gaussianReal 0 1) (Set.Ioc (-c) c) =
      (gaussianReal 0 1) (Set.Ioi (-c)) - (gaussianReal 0 1) (Set.Ioi c) := by
    rw [← measure_sdiff (Set.Ioi_subset_Ioi hcc) measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)]
    congr 1
    ext t; simp [and_comm]
  have h2 : ((gaussianReal 0 1) (Set.Ioc (-c) c)).toReal =
      ((gaussianReal 0 1) (Set.Ioi (-c))).toReal - ((gaussianReal 0 1) (Set.Ioi c)).toReal := by
    rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono (Set.Ioi_subset_Ioi hcc)) (measure_ne_top _ _)]
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg _ _ _)] at h2
  rw [intervalIntegral.integral_of_le hcc, h2]
  linarith
end GwExponent.Algebra
