-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Hoeffding's lemma for one sign (package `PipeHoeffding`)

`E e^{aX} ≤ e^{aμ + a²/2}` for a `±1` sign `X` with mean `μ`, `|μ| ≤ 1`:
  `(1 + μ)/2 · e^a + (1 - μ)/2 · e^{-a} ≤ exp(a μ + a²/2)`.
Needed for the matched-filter footprint (ROUTING.md "Hoeffding for the independent translated signs").
Checked numerically on a grid (`a ∈ [-8, 8]`, `μ ∈ [-1, 1]`; equality at `a = 0` and at `μ = ±1`).

Proof plan (two options).
1. Mathlib: `ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero`
   (`Mathlib/Probability/Moments/SubGaussian.lean`, line 812) for the measure
   `ν = ENNReal.ofReal ((1+μ)/2) • Measure.dirac true + ENNReal.ofReal ((1-μ)/2) • Measure.dirac false` on `Bool`
   (a probability measure), `X b = (if b then 1 else -1) - μ ∈ [-1-μ, 1-μ]`, `∫ X dν = 0`; the bound is
   `exp(t² (b-a)²/8) = exp(t²/2)`. Then `mgf X ν a = e^{-aμ} ((1+μ)/2 e^a + (1-μ)/2 e^{-a})` (`integral_dirac`,
   `MeasureTheory.integral_add_measure`, `integral_smul_measure`); multiply by `e^{aμ}`.
2. Elementary: for `|μ| < 1` put `μ = tanh c` and reduce to `log cosh(a + c) - log cosh c - a tanh c ≤ a²/2`
   (second derivative `sech² ≤ 1`, Taylor with `ConvexOn`); `μ = ±1` is an equality `e^{±a} ≤ e^{±a + a²/2}`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The two-point measure on `Bool` with mass `p` at `true` and `q` at `false`. -/
private noncomputable def signTwoPt (p q : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false

/-- Integral against the two-point measure: a weighted sum of the two values. -/
private lemma integral_signTwoPt (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (f : Bool → ℝ) :
    ∫ ω, f ω ∂(signTwoPt p q) = p * f true + q * f false := by
  unfold signTwoPt
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul,
    smul_eq_mul]
  · exact Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top
  · exact Integrable.smul_measure Integrable.of_finite ENNReal.ofReal_ne_top

/-- The two-point measure is a probability measure when the masses are nonnegative and sum to one. -/
private lemma signTwoPt_isProb (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (signTwoPt p q) := by
  constructor
  unfold signTwoPt
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_eq_mul]
  rw [← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]

/-- Hoeffding for the sign, for a positive exponent: the Mathlib sub-Gaussian bound applied to the
two-point law. -/
private lemma sign_mgf_le_of_pos (a μ : ℝ) (ha : 0 < a) (hμ : |μ| ≤ 1) :
    (1 + μ) / 2 * Real.exp a + (1 - μ) / 2 * Real.exp (-a) ≤ Real.exp (a * μ + a ^ 2 / 2) := by
  have hμ' := abs_le.mp hμ
  have hp : 0 ≤ (1 + μ) / 2 := by linarith [hμ'.1]
  have hq : 0 ≤ (1 - μ) / 2 := by linarith [hμ'.2]
  have hpq : (1 + μ) / 2 + (1 - μ) / 2 = 1 := by ring
  have := signTwoPt_isProb _ _ hp hq hpq
  set X : Bool → ℝ := fun b => (if b then 1 else -1) - μ with hXdef
  have hm : AEMeasurable X (signTwoPt ((1 + μ) / 2) ((1 - μ) / 2)) :=
    (Measurable.of_discrete).aemeasurable
  have hb : ∀ᵐ ω ∂(signTwoPt ((1 + μ) / 2) ((1 - μ) / 2)), X ω ∈ Set.Icc (-1 - μ) (1 - μ) := by
    refine ae_of_all _ (fun b => ?_)
    cases b <;> simp [X]
  have hc : (signTwoPt ((1 + μ) / 2) ((1 - μ) / 2))[X] = 0 := by
    rw [integral_signTwoPt _ _ hp hq]
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
    ring
  have key := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm hb hc ha
  have e : (1 - μ) - (-1 - μ) = 2 := by ring
  rw [e] at key
  norm_num at key
  have hmgf : mgf X (signTwoPt ((1 + μ) / 2) ((1 - μ) / 2)) a
      = (1 + μ) / 2 * Real.exp (a * (1 - μ)) + (1 - μ) / 2 * Real.exp (a * (-1 - μ)) := by
    unfold mgf
    rw [integral_signTwoPt _ _ hp hq]
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
  rw [hmgf] at key
  have h1 : Real.exp (a * μ) * Real.exp (a * (1 - μ)) = Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (a * μ) * Real.exp (a * (-1 - μ)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : (1 + μ) / 2 * Real.exp a + (1 - μ) / 2 * Real.exp (-a)
      = Real.exp (a * μ) * ((1 + μ) / 2 * Real.exp (a * (1 - μ))
          + (1 - μ) / 2 * Real.exp (a * (-1 - μ))) := by
    linear_combination (-((1 + μ) / 2)) * h1 + (-((1 - μ) / 2)) * h2
  calc (1 + μ) / 2 * Real.exp a + (1 - μ) / 2 * Real.exp (-a)
      = Real.exp (a * μ) * ((1 + μ) / 2 * Real.exp (a * (1 - μ))
          + (1 - μ) / 2 * Real.exp (a * (-1 - μ))) := h3
    _ ≤ Real.exp (a * μ) * Real.exp (a ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = Real.exp (a * μ + a ^ 2 / 2) := by rw [← Real.exp_add]

/-- Hoeffding's lemma for one sign, `E e^{aX} ≤ e^{aμ + a²/2}` for `X = ±1` with mean `μ`, `|μ| ≤ 1`. -/
theorem sign_mgf_le (a μ : ℝ) (hμ : |μ| ≤ 1) :
    (1 + μ) / 2 * Real.exp a + (1 - μ) / 2 * Real.exp (-a) ≤ Real.exp (a * μ + a ^ 2 / 2) := by
  by_cases h0 : a = 0
  · subst h0
    norm_num
    linarith [(abs_le.mp hμ).1, (abs_le.mp hμ).2]
  by_cases hpos : 0 < a
  · exact sign_mgf_le_of_pos a μ hpos hμ
  · -- `a < 0`: the statement is symmetric under `(a, μ) ↦ (-a, -μ)`.
    have hneg : 0 < -a := by
      have : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      linarith
    have h := sign_mgf_le_of_pos (-a) (-μ) hneg (by rwa [abs_neg])
    have e1 : (1 + -μ) / 2 * Real.exp (-a) + (1 - -μ) / 2 * Real.exp (-(-a))
        = (1 + μ) / 2 * Real.exp a + (1 - μ) / 2 * Real.exp (-a) := by
      rw [neg_neg]; ring
    have e2 : -a * -μ + (-a) ^ 2 / 2 = a * μ + a ^ 2 / 2 := by ring
    rw [e1, e2] at h
    exact h

end GwExponent.Algebra
