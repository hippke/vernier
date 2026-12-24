-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwPit
import GwExponent.Algebra.YoGaussDens
import GwExponent.Algebra.GaussEquiv

/-!
# Yw: the law of the digital record (package)

`digit B` is measurable; the record of `N(μ, I)` data has the product law `∏ⱼ qT B (μⱼ)` (`yw_integral_digitVec`);
`qT` is a probability vector, given by the density `e^{cy - c²/2}` with respect to `N(0,1)`
(`yw_qT_eq_integral`), continuous in `c`; the acceptance `dAcc` is continuous in the real label.

Proof plan.
* `yw_measurable_digit`: `digit B y = (decide (0 < y), pitIdx B y)`; preimages of points are finite Boolean
  combinations of `{0 < y}` and `{k ≤ ⌊2^B F|y|⌋₊}` (measurable: `Nat.measurable_floor` composed with the continuous
  `F ∘ |·|`); `measurable_to_countable'` / `Measurable.prodMk`.
* `yw_qT_nonneg`: `ENNReal.toReal_nonneg`. `yw_qT_sum`: the sets `{digit B y = d}` partition `ℝ`;
  `measure_biUnion_finset`, `ENNReal.toReal_sum`, probability measure.
* `yw_qT_eq_integral`: `yo_gaussianReal_eq_withDensity`, `withDensity_apply`, `ofReal_integral_eq_lintegral_ofReal`,
  `integral_indicator`.
* `yw_qT_continuous`: dominated convergence (`continuous_of_dominated`) on the integral form, bound
  `e^{|c| |y|} ≤ e^{C|y|}` integrable (`yo_integrable_exp`) for `|c| ≤ C`.
* `yw_integral_digitVec`: `gShift_eq_pi` (GaussEquiv), the integrand is the finite sum
  `∑_d f d · 1{digitVec B y = d}`; `integral_finset_sum`, `Measure.pi_pi` on the box `Set.pi univ (fun j => {digit B ·
  = d j})` (as in `yo_integral_signVec`, YoSignLaw).
* `yw_dAcc_continuous`: `yw_integral_digitVec` writes `dAcc` as a finite sum of products of `qT B (chirpMeanR ..)`;
  `chirpMeanR` is continuous in `θ` (`Real.continuous_cos`, `Real.continuous_sin`, `cphaseR` polynomial);
  `continuous_finsetSum`, `continuous_finsetProd`; digital records at format `b` (`B := b`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_measurable_digit (B : ℕ) : Measurable (digit B) := by
  have hF : Measurable (fun y : ℝ => gSignMean |y|) := yw_F_continuous.measurable.comp measurable_abs
  have hfl : Measurable (fun y : ℝ => ⌊(2 : ℝ) ^ B * gSignMean |y|⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul hF)
  have hv : Measurable (fun y : ℝ => (pitIdx B y).val) := by
    have : Measurable (fun y : ℝ => min ⌊(2 : ℝ) ^ B * gSignMean |y|⌋₊ (2 ^ B - 1)) :=
      hfl.min measurable_const
    exact this
  have hp : Measurable (pitIdx B) := by
    refine measurable_to_countable' fun k => ?_
    have : pitIdx B ⁻¹' {k} = (fun y : ℝ => (pitIdx B y).val) ⁻¹' {k.val} := by
      ext y; simp [Fin.ext_iff]
    rw [this]
    exact hv (measurableSet_singleton _)
  have hs : Measurable (fun y : ℝ => decide (0 < y)) :=
    measurable_to_bool (by
      have : (fun y : ℝ => decide (0 < y)) ⁻¹' {true} = Set.Ioi 0 := by ext y; simp
      rw [this]; exact measurableSet_Ioi)
  exact hs.prodMk hp

theorem yw_qT_nonneg (B : ℕ) (c : ℝ) (d : Bool × Fin (2 ^ B)) : 0 ≤ qT B c d := by
  exact ENNReal.toReal_nonneg

private lemma yw_digit_cell_meas (B : ℕ) (d : Bool × Fin (2 ^ B)) :
    MeasurableSet {y : ℝ | digit B y = d} :=
  (yw_measurable_digit B) (measurableSet_singleton d)

theorem yw_qT_sum (B : ℕ) (c : ℝ) : ∑ d, qT B c d = 1 := by
  unfold qT
  rw [← ENNReal.toReal_sum (fun d _ => measure_ne_top _ _)]
  have h := sum_measure_preimage_singleton (μ := gaussianReal c 1) (f := digit B)
    (Finset.univ : Finset (Bool × Fin (2 ^ B))) (fun d _ => yw_digit_cell_meas B d)
  have e : ∀ d, {y : ℝ | digit B y = d} = digit B ⁻¹' {d} := fun d => rfl
  simp_rw [e]
  rw [h]
  simp

theorem yw_qT_eq_integral (B : ℕ) (c : ℝ) (d : Bool × Fin (2 ^ B)) :
    qT B c d = ∫ y, Set.indicator {y | digit B y = d} (fun y => Real.exp (c * y - c ^ 2 / 2)) y ∂(gaussianReal 0 1) := by
  have h := yo_integral_gaussianReal_shift c (Set.indicator {y | digit B y = d} (fun _ => (1 : ℝ)))
  have e : ∀ y : ℝ, Set.indicator {y | digit B y = d} (fun _ => (1 : ℝ)) y * Real.exp (c * y - c ^ 2 / 2)
      = Set.indicator {y | digit B y = d} (fun y => Real.exp (c * y - c ^ 2 / 2)) y := by
    intro y
    by_cases hy : y ∈ {y | digit B y = d} <;> simp [Set.indicator, hy]
  simp_rw [e] at h
  rw [← h, integral_indicator_const _ (yw_digit_cell_meas B d)]
  simp [qT, measureReal_def]

theorem yw_qT_continuous (B : ℕ) (d : Bool × Fin (2 ^ B)) : Continuous (fun c => qT B c d) := by
  simp_rw [yw_qT_eq_integral B _ d]
  refine continuous_iff_continuousAt.2 fun c0 => ?_
  set C : ℝ := |c0| + 1 with hC
  have hmeas : ∀ c : ℝ, Measurable (Set.indicator {y | digit B y = d} (fun y => Real.exp (c * y - c ^ 2 / 2))) :=
    fun c => (by fun_prop : Measurable fun y : ℝ => Real.exp (c * y - c ^ 2 / 2)).indicator
      (yw_digit_cell_meas B d)
  refine continuousAt_of_dominated (bound := fun y => Real.exp (C * y + 0) + Real.exp ((-C) * y + 0)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun c => (hmeas c).aestronglyMeasurable
  · have hn : ∀ᶠ c in nhds c0, |c - c0| < 1 := by
      have : Metric.ball c0 1 ∈ nhds c0 := Metric.ball_mem_nhds _ one_pos
      filter_upwards [this] with c hc
      simpa [Real.dist_eq] using hc
    filter_upwards [hn] with c hc
    refine Filter.Eventually.of_forall fun y => ?_
    have hcC : |c| ≤ C := by
      have := abs_sub_abs_le_abs_sub c c0
      rw [hC]; linarith
    have hexp : Real.exp (c * y - c ^ 2 / 2) ≤ Real.exp (C * y + 0) + Real.exp ((-C) * y + 0) := by
      have h1 : c * y - c ^ 2 / 2 ≤ C * |y| := by
        have : c * y ≤ |c| * |y| := by
          rw [← abs_mul]; exact le_abs_self _
        nlinarith [abs_nonneg y, sq_nonneg c]
      have h2 : Real.exp (C * |y|) ≤ Real.exp (C * y + 0) + Real.exp ((-C) * y + 0) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          have := Real.exp_pos ((-C) * y + 0)
          rw [add_zero]; linarith
        · rw [abs_of_nonpos hy]
          have := Real.exp_pos (C * y + 0)
          have e : C * -y = (-C) * y + 0 := by ring
          rw [e]; linarith
      exact (Real.exp_le_exp.2 h1).trans h2
    by_cases hy : y ∈ {y | digit B y = d}
    · simp only [Set.indicator, hy, ite_true, Real.norm_eq_abs]
      rw [abs_of_pos (Real.exp_pos _)]; exact hexp
    · simp only [Set.indicator, hy, ite_false, norm_zero]
      positivity
  · exact (yo_integrable_exp C 0).add (yo_integrable_exp (-C) 0)
  · refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ {y | digit B y = d}
    · simp only [Set.indicator, hy, ite_true]
      fun_prop
    · simp only [Set.indicator, hy, ite_false]
      exact continuousAt_const

private lemma yw_integral_digitVec_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (μ : ι → ℝ)
    (f : (ι → Bool × Fin (2 ^ B)) → ℝ) :
    ∫ y, f (digitVec B y) ∂(gShift μ) = ∑ d, f d * ∏ j, qT B (μ j) (d j) := by
  rw [gShift_eq_pi]
  have hcell : ∀ d : ι → Bool × Fin (2 ^ B), {y : ι → ℝ | digitVec B y = d} =
      Set.pi Set.univ (fun j => {y : ℝ | digit B y = d j}) := by
    intro d; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, funext_iff, digitVec]
  have hcm : ∀ d : ι → Bool × Fin (2 ^ B), MeasurableSet {y : ι → ℝ | digitVec B y = d} := by
    intro d; rw [hcell]
    exact MeasurableSet.univ_pi fun j => yw_digit_cell_meas B (d j)
  have hfun : ∀ y : ι → ℝ, f (digitVec B y) =
      ∑ x, f x * ({y' : ι → ℝ | digitVec B y' = x}.indicator (fun _ => (1 : ℝ)) y) := by
    intro y
    rw [Finset.sum_eq_single (digitVec B y)]
    · simp
    · intro x _ hx
      have : y ∉ {y' : ι → ℝ | digitVec B y' = x} := fun h => hx h.symm
      simp [this]
    · simp
  simp_rw [hfun]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_indicator_const _ (hcm x)]
    rw [hcell]
    simp only [smul_eq_mul, mul_one, measureReal_def]
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  · intro x _
    exact ((integrable_const (1 : ℝ)).indicator (hcm x)).const_mul _

theorem yw_integral_digitVec {m : ℕ} (B : ℕ) (μ : CIdx m → ℝ) (f : (CIdx m → Bool × Fin (2 ^ B)) → ℝ) :
    ∫ y, f (digitVec B y) ∂(gShift μ) = ∑ d, f d * ∏ j, qT B (μ j) (d j) := by
  exact yw_integral_digitVec_aux B μ f

theorem yw_dAcc_continuous (m b : ℕ) (hG : ℝ) (A : RCirc) : Continuous (dAcc m b hG A) := by
  have h : dAcc m b hG A = fun θ => ∑ d : CIdx m → Bool × Fin (2 ^ b),
      accR A (dBits d) * ∏ j, qT b (chirpMeanR m hG θ j) (d j) := by
    funext θ
    unfold dAcc
    exact yw_integral_digitVec b (chirpMeanR m hG θ) (fun d => accR A (dBits d))
  rw [h]
  refine continuous_finsetSum _ fun d _ => continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
  refine (yw_qT_continuous b (d j)).comp ?_
  have hph : Continuous (fun θ : ℝ × ℝ × ℝ => cphaseR m θ j.1) := by
    unfold cphaseR; fun_prop
  unfold chirpMeanR
  by_cases hj : j.2 = 0
  · simp only [hj, ite_true]
    exact continuous_const.mul (Real.continuous_cos.comp hph)
  · simp only [hj, ite_false]
    exact continuous_const.mul (Real.continuous_sin.comp hph)

end GwPaper.Yw
