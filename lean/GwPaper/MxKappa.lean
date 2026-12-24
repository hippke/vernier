-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxKappa — retained coherent power is at least 1 minus the mean-square phase residual (target 5)

**Statement.** For a probability measure `ρ` on time and a measurable phase residual `r` with `∫ r² dρ < ∞`:
`|∫ exp(i r(t)) dρ(t)|² ≥ 1 - ∫ r² dρ`. (The fraction `κ` of the segment's signal power retained by the best
template is `|⟨exp(i r)⟩|²`; the source notes use `κ ≈ 1 - ⟨r²⟩`, which this makes a rigorous lower bound, so
`T(1 - σ²(T))` is a guaranteed lower bound on the retained `T κ(T)`.)

**Proof plan.** `‖z‖ ≥ Re z` (`Complex.re_le_norm`); `Re ∫ exp(i r) = ∫ cos r` (`integral_re` with integrability
of the bounded continuous integrand: `Integrable.of_bound`/`integrable_const`-style, `‖exp(i x)‖ = 1`
(`Complex.norm_exp_ofReal_mul_I`); `Complex.exp_ofReal_mul_I_re`). `cos x ≥ 1 - x²/2`
(`Real.one_sub_sq_div_two_le_cos`), integrate (`integral_mono`, `integral_sub`, `integral_const`,
probability measure): `∫ cos r ≥ 1 - (∫ r²)/2 =: y`. If `y < 0` then `1 - ∫r² < 0 ≤ ‖·‖²`. Otherwise
`‖·‖² ≥ y² = 1 - ∫r² + (∫r²)²/4 ≥ 1 - ∫r²` (`pow_le_pow_left`, `nlinarith`).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory

theorem mx_retained_power_lb {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {r : ℝ → ℝ} (hr : Measurable r)
    (hr2 : Integrable (fun t => r t ^ 2) ρ) :
    1 - ∫ t, r t ^ 2 ∂ρ ≤ ‖∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ‖ ^ 2 := by
  have hint : Integrable (fun t => Complex.exp ((r t : ℂ) * Complex.I)) ρ := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hr).mul_const _)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ).re = ∫ t, Real.cos (r t) ∂ρ := by
    have := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    simp [Complex.exp_ofReal_mul_I_re]
  have hcosint : Integrable (fun t => Real.cos (r t)) ρ := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Real.measurable_cos.comp hr).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by simpa using Real.abs_cos_le_one (r t))
  have hlow : 1 - (∫ t, r t ^ 2 ∂ρ) / 2 ≤ ∫ t, Real.cos (r t) ∂ρ := by
    have h1 : ∫ t, (1 - r t ^ 2 / 2) ∂ρ ≤ ∫ t, Real.cos (r t) ∂ρ :=
      integral_mono ((integrable_const 1).sub (hr2.div_const 2)) hcosint
        (fun t => Real.one_sub_sq_div_two_le_cos)
    have h2 : ∫ t, (1 - r t ^ 2 / 2) ∂ρ = 1 - (∫ t, r t ^ 2 ∂ρ) / 2 := by
      rw [integral_sub (integrable_const 1) (hr2.div_const 2), integral_div]
      simp
    linarith
  have hnorm : (∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ).re ≤
      ‖∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ‖ := Complex.re_le_norm _
  set m := ∫ t, r t ^ 2 ∂ρ with hm
  set y := 1 - m / 2 with hy
  have hy' : y ≤ ‖∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ‖ := by
    rw [hre] at hnorm; linarith
  by_cases hy0 : y < 0
  · have : 0 ≤ ‖∫ t, Complex.exp ((r t : ℂ) * Complex.I) ∂ρ‖ ^ 2 := by positivity
    have hm0 : 0 ≤ m := integral_nonneg (fun t => sq_nonneg _)
    nlinarith
  · rw [not_lt] at hy0
    have := pow_le_pow_left₀ hy0 hy' 2
    nlinarith [sq_nonneg m]

end GwPaper.Mx
