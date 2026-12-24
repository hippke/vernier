-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmGauss

/-!
# Tm: basic facts on the U(1) block likelihood ratio

`blockLR lam` is continuous (hence measurable), positive, integrable under `gauss2`, and has mean 1 (it is a
likelihood ratio). Also the Tonelli identity used in later files: for `lam ≥ 0` and every `ψ`,
E exp(√lam (g₁ cos ψ + g₂ sin ψ) − lam/2) = 1.

Proof plan.
* `integral_exp_phase`: `integral_exp_gauss2` with `a = √lam cos ψ`, `b = √lam sin ψ`; `cos² + sin² = 1`,
  `Real.sq_sqrt`; `Real.exp_sub`/`exp_add` to pull out `exp(−lam/2)`.
* `continuous_blockLR`: `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous` (the integrand is
  jointly continuous in `(g, ψ)`), times a constant.
* `blockLR_pos`: integral over `[0, 2π]` of a positive continuous function (`intervalIntegral.intervalIntegral_pos_of_pos_on`).
* `integral_blockLR`: swap the integrals (`MeasureTheory.integral_integral_swap` for the product of `gauss2` and the
  restricted Lebesgue measure on `[0, 2π]`; integrability from `integrable_exp_gauss2` and boundedness in `ψ`,
  e.g. `Integrable.mono'` with dominating function `exp(√lam (|g₁| + |g₂|))`, itself integrable as a sum of four
  exponentials), then `integral_exp_phase` and `(2π)⁻¹ · 2π = 1`.
* `integrable_blockLR`: dominated by `(2π)⁻¹ · 2π · exp(√lam (|g₁|+|g₂|))`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

/-- The integrand of `blockLR`, as a function of `(ψ, g)`. -/
private def tmbF (lam : ℝ) (ψ : ℝ) (g : ℝ × ℝ) : ℝ :=
  Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2)

private lemma tmbF_cont (lam : ℝ) : Continuous (Function.uncurry (tmbF lam)) := by
  unfold tmbF Function.uncurry
  fun_prop

/-- Dominating function (integrable under `gauss2`). -/
private def tmbD (lam : ℝ) (g : ℝ × ℝ) : ℝ :=
  Real.exp (Real.sqrt lam * g.1 + Real.sqrt lam * g.2) +
  Real.exp (Real.sqrt lam * g.1 + (-Real.sqrt lam) * g.2) +
  Real.exp ((-Real.sqrt lam) * g.1 + Real.sqrt lam * g.2) +
  Real.exp ((-Real.sqrt lam) * g.1 + (-Real.sqrt lam) * g.2)

private lemma tmbD_int (lam : ℝ) : Integrable (tmbD lam) gauss2 := by
  unfold tmbD
  exact (((integrable_exp_gauss2 _ _).add (integrable_exp_gauss2 _ _)).add
    (integrable_exp_gauss2 _ _)).add (integrable_exp_gauss2 _ _)

private lemma tmbF_le (lam ψ : ℝ) (hlam : 0 ≤ lam) (g : ℝ × ℝ) : tmbF lam ψ g ≤ tmbD lam g := by
  unfold tmbF tmbD
  set a := Real.sqrt lam with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : a * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2 ≤ a * |g.1| + a * |g.2| := by
    have hc : g.1 * Real.cos ψ ≤ |g.1| := by
      calc g.1 * Real.cos ψ ≤ |g.1 * Real.cos ψ| := le_abs_self _
        _ = |g.1| * |Real.cos ψ| := abs_mul _ _
        _ ≤ |g.1| * 1 := by gcongr; exact Real.abs_cos_le_one ψ
        _ = |g.1| := mul_one _
    have hs : g.2 * Real.sin ψ ≤ |g.2| := by
      calc g.2 * Real.sin ψ ≤ |g.2 * Real.sin ψ| := le_abs_self _
        _ = |g.2| * |Real.sin ψ| := abs_mul _ _
        _ ≤ |g.2| * 1 := by gcongr; exact Real.abs_sin_le_one ψ
        _ = |g.2| := mul_one _
    nlinarith [mul_le_mul_of_nonneg_left hc ha0, mul_le_mul_of_nonneg_left hs ha0]
  have h2 : Real.exp (a * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2) ≤
      Real.exp (a * |g.1| + a * |g.2|) := Real.exp_le_exp.mpr h1
  refine h2.trans ?_
  have p1 := Real.exp_pos (a * g.1 + a * g.2)
  have p2 := Real.exp_pos (a * g.1 + (-a) * g.2)
  have p3 := Real.exp_pos ((-a) * g.1 + a * g.2)
  have p4 := Real.exp_pos ((-a) * g.1 + (-a) * g.2)
  rcases abs_cases g.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases g.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2]
  · have : a * g.1 + a * g.2 = a * g.1 + a * g.2 := rfl
    linarith
  · have : a * g.1 + a * -g.2 = a * g.1 + (-a) * g.2 := by ring
    rw [this]; linarith
  · have : a * -g.1 + a * g.2 = (-a) * g.1 + a * g.2 := by ring
    rw [this]; linarith
  · have : a * -g.1 + a * -g.2 = (-a) * g.1 + (-a) * g.2 := by ring
    rw [this]; linarith

theorem integral_exp_phase (lam ψ : ℝ) (hlam : 0 ≤ lam) :
    ∫ g, Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2) ∂gauss2 = 1 := by
  have h := integral_exp_gauss2 (Real.sqrt lam * Real.cos ψ) (Real.sqrt lam * Real.sin ψ)
  have e : ∀ g : ℝ × ℝ, Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2)
      = Real.exp (Real.sqrt lam * Real.cos ψ * g.1 + Real.sqrt lam * Real.sin ψ * g.2) *
        Real.exp (-(lam / 2)) := by
    intro g
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_mul_const, h, ← Real.exp_add]
  have : (Real.sqrt lam * Real.cos ψ) ^ 2 + (Real.sqrt lam * Real.sin ψ) ^ 2 = lam := by
    have := Real.sq_sqrt hlam
    nlinarith [Real.sin_sq_add_cos_sq ψ]
  rw [this]
  simp

theorem continuous_blockLR (lam : ℝ) : Continuous (blockLR lam) := by
  unfold blockLR
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun g ψ => tmbF lam ψ g) (by unfold tmbF Function.uncurry; fun_prop) 0 (2 * π)
  exact continuous_const.mul this

theorem blockLR_pos (lam : ℝ) (g : ℝ × ℝ) : 0 < blockLR lam g := by
  unfold blockLR
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x _ => Real.exp_pos _)
    (by positivity)
  exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem integrable_blockLR (lam : ℝ) (hlam : 0 ≤ lam) : Integrable (blockLR lam) gauss2 := by
  refine Integrable.mono' (tmbD_int lam) (continuous_blockLR lam).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun g => ?_)
  have hb : ‖∫ ψ in (0 : ℝ)..2 * π, tmbF lam ψ g‖ ≤ tmbD lam g * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun ψ _ => ?_)
    rw [show tmbF lam ψ g = Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2) from rfl, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact tmbF_le lam ψ hlam g
  have h2 : |2 * π - 0| = 2 * π := by
    rw [sub_zero]; exact abs_of_pos (by positivity)
  rw [h2] at hb
  have : blockLR lam g = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmbF lam ψ g := rfl
  rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ ψ in (0 : ℝ)..2 * π, tmbF lam ψ g‖ ≤ (2 * π)⁻¹ * (tmbD lam g * (2 * π)) := by
        gcongr
    _ = tmbD lam g := by field_simp

theorem integral_blockLR (lam : ℝ) (hlam : 0 ≤ lam) : ∫ g, blockLR lam g ∂gauss2 = 1 := by
  have hint : Integrable (Function.uncurry (tmbF lam))
      ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := by
      rw [Set.uIoc_of_le (by positivity)]; infer_instance
    have hD : Integrable (fun p : ℝ × (ℝ × ℝ) => (1 : ℝ) * tmbD lam p.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) := by
      refine Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := tmbD lam) ?_ (tmbD_int lam)
      refine integrable_const _
    refine Integrable.mono' hD (tmbF_cont lam).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [one_mul, show Function.uncurry (tmbF lam) p = Real.exp (Real.sqrt lam * (p.2.1 * Real.cos p.1 + p.2.2 * Real.sin p.1) - lam / 2) from rfl, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact tmbF_le lam p.1 hlam p.2
  have hsw := intervalIntegral_integral_swap (a := 0) (b := 2 * π) (f := tmbF lam) (μ := gauss2) hint
  have hone : ∀ ψ, ∫ g, tmbF lam ψ g ∂gauss2 = 1 := fun ψ => integral_exp_phase lam ψ hlam
  simp_rw [hone] at hsw
  have : (fun g => blockLR lam g) = fun g => (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmbF lam ψ g := rfl
  rw [this, integral_const_mul, ← hsw]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  field_simp

end GwPaper.Tm
