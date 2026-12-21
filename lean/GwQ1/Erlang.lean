-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Even-degree chi-square laws (Erlang laws with rate 1/2) and their exact tails

`chi2 n` is the chi-square law with `2n+2` degrees of freedom, density
`(1/2) e^{-x/2} (x/2)^n / n!` on `x > 0`. Its survival function is the elementary closed form
`chiSf n t = e^{-t/2} Σ_{i ≤ n} (t/2)^i / i!` (proved below for `t ≥ 0`).
The null law of one cell in the project's model is `chi2 1` (4 degrees of freedom):
`chiSf 1 t = e^{-t/2} (1 + t/2)`.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

noncomputable section

namespace GwQ1

/-- `tailPoly n x = Σ_{i ≤ n} (x/2)^i / i!`. -/
def tailPoly (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), (x / 2) ^ i / (i.factorial : ℝ)

/-- The density formula `(1/2) e^{-x/2} (x/2)^n / n!` (without the indicator of `x > 0`). -/
def densF (n : ℕ) (x : ℝ) : ℝ := exp (-(x / 2)) * (x / 2) ^ n / (2 * (n.factorial : ℝ))

/-- Density of the chi-square law with `2n+2` degrees of freedom. -/
def chiDens (n : ℕ) (x : ℝ) : ℝ := if 0 < x then densF n x else 0

/-- Closed-form survival function `e^{-t/2} Σ_{i ≤ n} (t/2)^i / i!`. -/
def chiSf (n : ℕ) (t : ℝ) : ℝ := exp (-(t / 2)) * tailPoly n t

/-- The chi-square law with `2n+2` degrees of freedom, as a measure on `ℝ`. -/
def chi2 (n : ℕ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (chiDens n x))

lemma tailPoly_succ (n : ℕ) (x : ℝ) :
    tailPoly (n + 1) x = tailPoly n x + (x / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simp only [tailPoly]
  rw [Finset.sum_range_succ _ (n + 1)]

lemma hasDerivAt_tailPoly_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (tailPoly (n + 1)) (tailPoly n x / 2) x := by
  induction n with
  | zero =>
    have h1 : tailPoly 1 = fun x => 1 + x / 2 := by
      funext x; simp [tailPoly, Finset.sum_range_succ]
    rw [h1]
    have h := ((hasDerivAt_id' x).div_const 2).const_add 1
    convert h using 1
    simp [tailPoly]
  | succ n ih =>
    have hfun : tailPoly (n + 1 + 1) =
        fun x => tailPoly (n + 1) x + (x / 2) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      funext x; exact tailPoly_succ (n + 1) x
    rw [hfun]
    have h2 : HasDerivAt (fun x : ℝ => (x / 2) ^ (n + 2) / ((n + 2).factorial : ℝ))
        ((((n + 2 : ℕ) : ℝ) * (x / 2) ^ (n + 1) * (1 / 2)) / ((n + 2).factorial : ℝ)) x := by
      have := (((hasDerivAt_id' x).div_const 2).pow (n + 2)).div_const ((n + 2).factorial : ℝ)
      convert this using 1
      norm_num
    convert ih.add h2 using 1
    have hf : (((n + 2).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    rw [tailPoly_succ n x, hf]
    push_cast
    field_simp

lemma hasDerivAt_chiSf (n : ℕ) (x : ℝ) : HasDerivAt (chiSf n) (-densF n x) x := by
  have he : HasDerivAt (fun x : ℝ => exp (-(x / 2))) (exp (-(x / 2)) * (-(1 / 2))) x :=
    ((hasDerivAt_id' x).div_const 2).neg.exp
  cases n with
  | zero =>
    have h0 : chiSf 0 = fun x => exp (-(x / 2)) := by
      funext x; simp [chiSf, tailPoly]
    rw [h0]
    convert he using 1
    simp only [densF, pow_zero, Nat.factorial_zero, Nat.cast_one]
    ring
  | succ n =>
    have h := he.mul (hasDerivAt_tailPoly_succ n x)
    have hf : chiSf (n + 1) = fun x => exp (-(x / 2)) * tailPoly (n + 1) x := rfl
    rw [hf]
    convert h using 1
    simp only [densF]
    rw [tailPoly_succ n x]
    field_simp
    ring

lemma hasDerivAt_neg_chiSf (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => -chiSf n y) (densF n x) x := by
  have := (hasDerivAt_chiSf n x).neg
  rw [neg_neg] at this
  exact this

lemma densF_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ densF n x := by
  unfold densF
  apply div_nonneg
  · exact mul_nonneg (exp_pos _).le (pow_nonneg (by linarith) n)
  · positivity

lemma tendsto_chiSf (n : ℕ) : Tendsto (chiSf n) atTop (𝓝 0) := by
  have h : ∀ i ∈ Finset.range (n + 1), Tendsto
      (fun x : ℝ => (x / 2) ^ i * exp (-(x / 2)) / (i.factorial : ℝ)) atTop (𝓝 0) := by
    intro i _
    have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp
      (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).div_const (i.factorial : ℝ)
    simpa using this
  have hs := tendsto_finsetSum _ h
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun x => ?_)
  simp only [chiSf, tailPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tendsto_neg_chiSf (n : ℕ) : Tendsto (fun x => -chiSf n x) atTop (𝓝 0) := by
  simpa using (tendsto_chiSf n).neg

lemma integrableOn_densF (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : IntegrableOn (densF n) (Ioi t) :=
  integrableOn_Ioi_deriv_of_nonneg (g := fun x => -chiSf n x)
    ((hasDerivAt_neg_chiSf n t).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_neg_chiSf n x)
    (fun x hx => densF_nonneg n (le_trans ht (le_of_lt hx))) (tendsto_neg_chiSf n)

/-- The exact tail: `∫_{t}^{∞} densF n = chiSf n t` for `t ≥ 0`. -/
lemma integral_Ioi_densF (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi t, densF n x = chiSf n t := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (g := fun x => -chiSf n x) (g' := densF n)
    (a := t) (l := 0)
    ((hasDerivAt_neg_chiSf n t).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_neg_chiSf n x)
    (fun x hx => densF_nonneg n (le_trans ht (le_of_lt hx))) (tendsto_neg_chiSf n)
  simpa using this

/-- **Exact tail of the chi-square law with `2n+2` degrees of freedom.** -/
theorem chi2_Ioi (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : chi2 n (Ioi t) = ENNReal.ofReal (chiSf n t) := by
  rw [chi2, withDensity_apply _ measurableSet_Ioi, ← integral_Ioi_densF n ht,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_densF n ht)
      ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun x hx => densF_nonneg n (le_trans ht (le_of_lt hx))))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := lt_of_le_of_lt ht hx
  simp [chiDens, hx0]

lemma chiSf_zero_right (n : ℕ) : chiSf n 0 = 1 := by
  simp only [chiSf, tailPoly]
  rw [Finset.sum_range_succ']
  simp

instance (n : ℕ) : IsProbabilityMeasure (chi2 n) := by
  constructor
  rw [chi2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← setLIntegral_eq_of_support_subset (s := Ioi 0)]
  · rw [← withDensity_apply _ measurableSet_Ioi, ← chi2, chi2_Ioi n le_rfl, chiSf_zero_right]
    simp
  · intro x hx
    by_contra h
    apply hx
    simp [chiDens, show ¬ 0 < x from h]

/-- `chiSf n t` is non-decreasing in the number of degrees of freedom. -/
lemma chiSf_succ_sub (n : ℕ) (t : ℝ) :
    chiSf (n + 1) t - chiSf n t = exp (-(t / 2)) * ((t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  simp only [chiSf]
  rw [tailPoly_succ]
  ring

lemma chiSf_mono_index {t : ℝ} (ht : 0 ≤ t) : Monotone (fun n => chiSf n t) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := chiSf_succ_sub n t
  have : 0 ≤ exp (-(t / 2)) * ((t / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    apply mul_nonneg (exp_pos _).le
    apply div_nonneg (pow_nonneg (by linarith) _)
    positivity
  linarith

lemma chiSf_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ chiSf n t := by
  unfold chiSf tailPoly
  apply mul_nonneg (exp_pos _).le
  apply Finset.sum_nonneg
  intro i _
  apply div_nonneg (pow_nonneg (by linarith) _)
  positivity

/-- `chiSf n` is non-increasing on `[0, ∞)` (its derivative is `-densF n ≤ 0`). -/
lemma chiSf_antitoneOn (n : ℕ) : AntitoneOn (chiSf n) (Ici 0) := by
  have hcont : ContinuousOn (chiSf n) (Ici 0) :=
    fun x _ => (hasDerivAt_chiSf n x).continuousAt.continuousWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
  · intro x _
    exact (hasDerivAt_chiSf n x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_chiSf n x).deriv]
    have := densF_nonneg n (le_of_lt (show (0 : ℝ) < x from hx))
    linarith

end GwQ1
