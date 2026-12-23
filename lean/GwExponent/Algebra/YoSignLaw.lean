-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs
import GwExponent.Algebra.GaussEquiv

/-!
# The signs of Gaussian data form a product sign law (package `YoSignLaw`, part Yo)

Statements.
* `signVec` is measurable; every `f ∘ signVec` with `f : (ι → Bool) → ℝ` is measurable;
* `|gSignMean c| ≤ 1`, `gSignMean 0 = 0` (fair signs at the null);
* for every `v : ι → ℝ` and `f`: `∫ f(signVec y) dN(v, I) = expect (prodLaw (gSignMean ∘ v)) f` (EXACT);
* null: `∫ f(signVec y) dN(0, I) = expect nullLaw f`.
Source: ONE_BIT.md sect. "Converse" ("take signs of observations").

Proof plan.
* `measurable_signVec`: `measurable_pi_lambda`; each coordinate `y ↦ decide (0 < y j)` is measurable:
  `measurable_to_countable'`/`Measurable.of_discrete`-free route: preimage of `{true}` is `{y | 0 < y j}`
  (`measurableSet_lt measurable_const (measurable_pi_apply j)`), use `measurable_to_bool`.
  `f ∘ signVec`: `(measurable_of_countable f).comp measurable_signVec` (`ι → Bool` is finite, discrete).
* `yo_gSignMean_abs_le`: `0 ≤ P(Ioi 0).toReal ≤ 1` (`prob_le_one`, `ENNReal.toReal_mono`), `abs_le`, `linarith`.
* `yo_gSignMean_zero`: `P(Ioi 0) = P(Iio 0)` by `gaussianReal_map_neg` (`neg_zero`) and `Measure.map_apply`
  (`measurable_neg`, preimage of `Ioi 0` under `-·` is `Iio 0`); `P({0}) = 0` (`noAtoms_gaussianReal`/
  `measure_singleton`); `Iio 0 ∪ {0} ∪ Ioi 0 = univ` disjointly (`measure_union`), so `2 P(Ioi 0) = 1`.
* `yo_integral_signVec`: `f ∘ signVec = ∑ₓ f x · 1{signVec = x}` pointwise (`Finset.sum_ite_eq`); `integral_finset_sum`,
  `integral_mul_left`-type (`integral_indicator_one`/`integral_indicator_const`, `measureReal_def`), and
  `{signVec = x} = Set.pi univ (fun j => if x j then Ioi 0 else Iic 0)` (`Set.ext`, `funext_iff`, `decide_eq_true_iff`,
  `not_lt`); `gShift_eq_pi v`, `Measure.pi_pi`, `ENNReal.toReal_prod`. Each factor: `P(Ioi 0).toReal = (1 + mⱼ)/2`,
  `P(Iic 0).toReal = (1 - mⱼ)/2` (`prob_compl_eq_one_sub`, `Set.compl_Ioi`), i.e. `(1 + mⱼ sgn xⱼ)/2`
  (`cases x j <;> simp [sgn]`, `gSignMean`); `unfold prodLaw expect`, `mul_comm`.
* Null: `gNull ι = gShift 0` (`unfold gShift`, `add_zero`, `Measure.map_id`), the previous statement and
  `yo_gSignMean_zero`, `unfold nullLaw`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_signVec : Measurable (signVec : (ι → ℝ) → ι → Bool) := by
  refine Measurable.of_eval fun j => ?_
  refine measurable_to_bool ?_
  have h : MeasurableSet {y : ι → ℝ | 0 < y j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  convert h using 1
  ext y; simp [signVec]

theorem measurable_comp_signVec (f : (ι → Bool) → ℝ) : Measurable (fun y : ι → ℝ => f (signVec y)) := by
  exact (measurable_of_finite f).comp measurable_signVec

theorem yo_gSignMean_abs_le (c : ℝ) : |gSignMean c| ≤ 1 := by
  unfold gSignMean
  have h1 : ((gaussianReal c 1) (Set.Ioi 0)).toReal ≤ 1 := by
    have := prob_le_one (μ := gaussianReal c 1) (s := Set.Ioi 0)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  have h0 := ENNReal.toReal_nonneg (a := (gaussianReal c 1) (Set.Ioi 0))
  rw [abs_le]; constructor <;> linarith

/-- The mass of `Ioi 0` under `N(0,1)` is `1/2`. -/
private lemma yo_mass_Ioi_zero : ((gaussianReal 0 1) (Set.Ioi 0)).toReal = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : (gaussianReal 0 1) (Set.Iio 0) = (gaussianReal 0 1) (Set.Ioi 0) := by
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x; simp
  have h0 : (gaussianReal 0 1) {(0 : ℝ)} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  have hsum : (gaussianReal 0 1) (Set.Iio 0) + (gaussianReal 0 1) {0} +
      (gaussianReal 0 1) (Set.Ioi 0) = 1 := by
    have e : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
        Set.mem_univ, iff_true]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← measure_union (by
        rw [Set.disjoint_singleton_right]; simp) (by measurability),
      ← measure_union (by
        rw [Set.disjoint_left]; rintro x (hx | hx) hx' <;> simp at hx hx' <;> linarith) measurableSet_Ioi, e]
    exact measure_univ
  rw [h1, h0, add_zero] at hsum
  have : ((gaussianReal 0 1) (Set.Ioi 0)).toReal * 2 = 1 := by
    have := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    simpa [mul_two] using this
  linarith

theorem yo_gSignMean_zero : gSignMean 0 = 0 := by
  unfold gSignMean
  rw [yo_mass_Ioi_zero]; norm_num

/-- The cell of sign vector `x`: `{y | signVec y = x}` as a box. -/
private lemma signCell_eq (x : ι → Bool) :
    {y : ι → ℝ | signVec y = x} =
      Set.pi Set.univ (fun j => if x j then Set.Ioi (0 : ℝ) else Set.Iic 0) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, funext_iff, signVec]
  refine forall_congr' fun j => ?_
  cases hx : x j <;> simp

private lemma measurableSet_signCell (x : ι → Bool) : MeasurableSet {y : ι → ℝ | signVec y = x} := by
  rw [signCell_eq]
  exact MeasurableSet.univ_pi fun j => by split_ifs <;> measurability

/-- One coordinate: the real mass of the cell of a sign `b` under `N(c,1)` is `(1 + m sgn b)/2`. -/
private lemma yo_cell_mass (c : ℝ) (b : Bool) :
    (gaussianReal c 1).real (if b then Set.Ioi (0 : ℝ) else Set.Iic 0) =
      (1 + gSignMean c * sgn b) / 2 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, sgn]
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, gSignMean]
    simp [measureReal_def]; ring
  · simp [sgn, gSignMean, measureReal_def]

theorem yo_integral_signVec (v : ι → ℝ) (f : (ι → Bool) → ℝ) :
    ∫ y, f (signVec y) ∂(gShift v) = expect (prodLaw (fun j => gSignMean (v j))) f := by
  rw [gShift_eq_pi]
  have hprob : IsProbabilityMeasure (Measure.pi (fun j => gaussianReal (v j) 1)) := inferInstance
  have hfun : ∀ y : ι → ℝ, f (signVec y) =
      ∑ x, f x * ({y' : ι → ℝ | signVec y' = x}.indicator (fun _ => (1 : ℝ)) y) := by
    intro y
    rw [Finset.sum_eq_single (signVec y)]
    · simp
    · intro x _ hx
      have : y ∉ {y' : ι → ℝ | signVec y' = x} := fun h => hx h.symm
      simp [this]
    · simp
  simp_rw [hfun]
  rw [integral_finsetSum]
  · unfold expect
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_indicator_const _ (measurableSet_signCell x)]
    rw [signCell_eq]
    simp only [smul_eq_mul, mul_one, measureReal_def]
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    unfold prodLaw
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    exact yo_cell_mass (v j) (x j)
  · intro x _
    exact ((integrable_const (1 : ℝ)).indicator (measurableSet_signCell x)).const_mul _

theorem yo_integral_signVec_null (f : (ι → Bool) → ℝ) :
    ∫ y, f (signVec y) ∂(gNull ι) = expect nullLaw f := by
  have h : gNull ι = gShift (0 : ι → ℝ) := by
    unfold gShift; simp
  rw [h, yo_integral_signVec]
  unfold nullLaw
  simp [yo_gSignMean_zero]

end GwExponent.Algebra
