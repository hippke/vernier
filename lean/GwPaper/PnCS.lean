-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnCS: second-moment (Cauchy-Schwarz) bound for the probability of an event under a density

Statement. `pn_setIntegral_le_sqrt`: on a probability space `(Ω, P)`, let `L ≥ 0` with `L`, `L²` integrable and `∫ L dP = 1`.
For every measurable `E`, `∫_E L dP ≤ P(E) + √((∫ L² dP - 1) · P(E))` (`P(E)` as a real number).

Proof plan. Put `p = (P E).toReal ∈ [0, 1]`, `V = ∫ (L - 1)² dP = ∫ L² - 2 ∫ L + 1 = ∫ L² - 1 ≥ 0` (expand, `integral_sub`,
`integral_add`, `integral_const`, `measure_univ`; `integral_nonneg` for `V ≥ 0`). Then
`∫_E L - p = ∫_E (L - 1) dP` (`integral_sub`, `setIntegral_const`, `Measure.real`), and for every `t > 0` pointwise
`(L - 1) ≤ (L - 1)²/(2t) + t/2` (AM-GM: `0 ≤ (L - 1 - t)²`), so `∫_E (L - 1) ≤ (∫_E (L-1)²)/(2t) + t p/2 ≤ V/(2t) + t p/2`
(`setIntegral_mono_on`, `setIntegral_le_integral` for the nonnegative `(L-1)²`). Case `V p = 0`: let `t → 0⁺` if `p > 0`
and `V = 0` (`le_of_forall_pos_lt_add` or a direct `nlinarith` with `t = ε / (p+1)`); if `p = 0` then `P E = 0` and
`∫_E L = 0` (`Measure.restrict_eq_zero.2`, `setIntegral_measure_zero`). Case `V p > 0`: take `t = √(V/p)`, which gives
`√(V p)/2 + √(V p)/2` (`Real.sqrt_div`, `Real.sq_sqrt`, `field_simp`).
Alternative: Hölder `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2` for `|L - 1|` and `E.indicator 1`,
then `Real.sqrt_eq_rpow`.

Helper lemmas: `private` or prefix `pnCS_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pnCS_real (a V p : ℝ) (hV : 0 ≤ V) (hp : 0 ≤ p)
    (h : ∀ t : ℝ, 0 < t → a ≤ V / (2 * t) + t * p / 2) : a ≤ √(V * p) := by
  by_contra hcon
  rw [not_le] at hcon
  have hs : 0 ≤ √(V * p) := Real.sqrt_nonneg _
  have ha : 0 < a := lt_of_le_of_lt hs hcon
  have hsq : V * p < a ^ 2 := by
    have := Real.sq_sqrt (mul_nonneg hV hp)
    nlinarith
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0
    have := h ((V + 1) / a) (by positivity)
    have e : V / (2 * ((V + 1) / a)) = V * a / (2 * (V + 1)) := by
      field_simp
    rw [e] at this
    have : V * a / (2 * (V + 1)) < a := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simp at *
    linarith
  · have := h (a / p) (by positivity)
    have e : V / (2 * (a / p)) + a / p * p / 2 = V * p / (2 * a) + a / 2 := by
      field_simp
    rw [e] at this
    have : V * p / (2 * a) < a / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

theorem pn_setIntegral_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → ℝ) (hL0 : ∀ ω, 0 ≤ L ω) (hLi : Integrable L P) (hL2 : Integrable (fun ω => L ω ^ 2) P)
    (h1 : ∫ ω, L ω ∂P = 1) (E : Set Ω) (hE : MeasurableSet E) :
    ∫ ω in E, L ω ∂P ≤ (P E).toReal + √((∫ ω, L ω ^ 2 ∂P - 1) * (P E).toReal) := by
  set p := (P E).toReal with hpdef
  set V := ∫ ω, L ω ^ 2 ∂P - 1 with hVdef
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hd : Integrable (fun ω => (L ω - 1) ^ 2) P := by
    have : (fun ω => (L ω - 1) ^ 2) = fun ω => L ω ^ 2 - 2 * L ω + 1 := by
      ext ω; ring
    rw [this]
    exact (hL2.sub (hLi.const_mul 2)).add (integrable_const 1)
  have hVeq : ∫ ω, (L ω - 1) ^ 2 ∂P = V := by
    have : (fun ω => (L ω - 1) ^ 2) = fun ω => L ω ^ 2 - 2 * L ω + 1 := by
      ext ω; ring
    have hi : Integrable (fun ω => L ω ^ 2 - 2 * L ω) P := hL2.sub (hLi.const_mul 2)
    rw [this, integral_add hi (integrable_const 1),
      integral_sub hL2 (hLi.const_mul 2), integral_const_mul, h1]
    simp [hVdef]
    ring
  have hV : 0 ≤ V := by
    rw [← hVeq]; exact integral_nonneg fun ω => sq_nonneg _
  have hEint : ∫ ω in E, (L ω - 1) ^ 2 ∂P ≤ V := by
    rw [← hVeq]
    exact setIntegral_le_integral hd (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  have hsplit : ∫ ω in E, L ω ∂P = ∫ ω in E, (L ω - 1) ∂P + p := by
    rw [integral_sub hLi.integrableOn (integrable_const 1).integrableOn]
    simp [hpdef, Measure.real]
  rw [hsplit]
  have key : ∫ ω in E, (L ω - 1) ∂P ≤ √(V * p) := by
    apply pnCS_real _ _ _ hV hp
    intro t ht
    have hmono : ∫ ω in E, (L ω - 1) ∂P ≤
        ∫ ω in E, ((L ω - 1) ^ 2 / (2 * t) + t / 2) ∂P := by
      apply integral_mono
        (show IntegrableOn (fun ω => L ω - 1) E P from
          hLi.integrableOn.sub (integrable_const 1).integrableOn)
      · exact (hd.integrableOn.div_const _).add (integrable_const _).integrableOn
      · intro ω
        show L ω - 1 ≤ (L ω - 1) ^ 2 / (2 * t) + t / 2
        have e : (L ω - 1) ^ 2 / (2 * t) + t / 2 - (L ω - 1) = (L ω - 1 - t) ^ 2 / (2 * t) := by
          field_simp
          ring
        have : 0 ≤ (L ω - 1 - t) ^ 2 / (2 * t) := by positivity
        linarith
    have heq : ∫ ω in E, ((L ω - 1) ^ 2 / (2 * t) + t / 2) ∂P
        = (∫ ω in E, (L ω - 1) ^ 2 ∂P) / (2 * t) + t * p / 2 := by
      rw [integral_add (hd.integrableOn.div_const _) (integrable_const _).integrableOn,
        integral_div]
      simp [hpdef, Measure.real]
      ring
    have h3 : (∫ ω in E, (L ω - 1) ^ 2 ∂P) / (2 * t) ≤ V / (2 * t) :=
      div_le_div_of_nonneg_right hEint (by positivity)
    linarith
  linarith

end GwPaper.Pm
