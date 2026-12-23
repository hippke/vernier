-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClipKer

/-!
# One coordinate: chi-square at most twice the L² error (package `YoCoordChi`, part Yo)

Statement. For `L ≥ 1`, `|μ| L ≤ 1/2`, `p(t) = 1 + μ clip(t, -L, L)`, `q(t) = exp(μ t - μ²/2)`, under `γ = N(0,1)`:
`∫ q²/p dγ ≤ 1 + 2 ∫ (p - q)² dγ`. Also `(p - q)²` is `γ`-integrable.
Source: ONE_BIT.md: "Since `P ≥ 1/2`, `χ²(Qφ‖Pφ) ≤ 2 E_φ(P−Q)²`".

Proof plan.
* Pointwise: `q²/p = (p - q)²/p + 2q - p` (`field_simp` with `p ≠ 0`, `ring`) and `(p - q)²/p ≤ 2 (p - q)²`
  (`div_le_iff₀`, `one_add_clip_ge_half`, `nlinarith [sq_nonneg (p - q)]`).
* Integrate: `integral_mono` and linearity; `∫ q = 1` (`yo_gauss_int_q`), `∫ p = 1` (`yo_integral_one_add_clip`).
* Integrability: `(p - q)² ≤ 2p² + 2q²`, `p² ≤ 9/4` (`one_add_clip_le`, `one_add_clip_ge_half`), `q² = exp(2μt - μ²)`
  integrable (`yo_integrable_exp`); `(p-q)²/p ≤ 2(p-q)²`; `Integrable.mono'` with measurability by `fun_prop`
  (`continuous_clipL`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- `q² = exp(2 μ t - μ²)`. -/
private lemma exp_sq_eq (μ t : ℝ) :
    Real.exp (μ * t - μ ^ 2 / 2) ^ 2 = Real.exp (2 * μ * t + (-μ ^ 2)) := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

theorem yo_coord_sq_integrable {L μ : ℝ} (hL : 1 ≤ L) (hμ : |μ| * L ≤ 1 / 2) :
    Integrable (fun t => (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2) (gaussianReal 0 1) := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hbd : Integrable (fun t => (9 / 2 : ℝ) + 2 * Real.exp (2 * μ * t + (-μ ^ 2))) (gaussianReal 0 1) :=
    (integrable_const _).add ((yo_integrable_exp (2 * μ) (-μ ^ 2)).const_mul 2)
  refine hbd.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have : Continuous fun t : ℝ => (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 := by
      have := continuous_clipL L
      fun_prop
    exact this.aestronglyMeasurable
  · have h1 := one_add_clip_ge_half hL0 hμ t
    have h2 := one_add_clip_le hL0 hμ t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← exp_sq_eq]
    nlinarith [sq_nonneg (1 + μ * clipL L t + Real.exp (μ * t - μ ^ 2 / 2))]

theorem yo_coord_chi {L μ : ℝ} (hL : 1 ≤ L) (hμ : |μ| * L ≤ 1 / 2) :
    ∫ t, Real.exp (μ * t - μ ^ 2 / 2) ^ 2 / (1 + μ * clipL L t) ∂(gaussianReal 0 1) ≤
      1 + 2 * ∫ t, (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 ∂(gaussianReal 0 1) := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hsq := yo_coord_sq_integrable hL hμ
  have hq : Integrable (fun t => Real.exp (μ * t - μ ^ 2 / 2)) (gaussianReal 0 1) := by
    have := yo_integrable_exp μ (-(μ ^ 2 / 2))
    simpa [sub_eq_add_neg] using this
  have hp := yo_integrable_one_add_clip L μ hL0
  -- the pointwise bound
  have key : ∀ t, Real.exp (μ * t - μ ^ 2 / 2) ^ 2 / (1 + μ * clipL L t) ≤
      2 * (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 + 2 * Real.exp (μ * t - μ ^ 2 / 2)
        - (1 + μ * clipL L t) := by
    intro t
    have h1 := one_add_clip_ge_half hL0 hμ t
    set p := 1 + μ * clipL L t
    set q := Real.exp (μ * t - μ ^ 2 / 2)
    have hp0 : 0 < p := by linarith
    have : q ^ 2 / p = (p - q) ^ 2 / p + 2 * q - p := by field_simp; ring
    rw [this]
    have : (p - q) ^ 2 / p ≤ 2 * (p - q) ^ 2 := by
      rw [div_le_iff₀ hp0]; nlinarith [sq_nonneg (p - q)]
    linarith
  have hrhs : Integrable (fun t => 2 * (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2
      + 2 * Real.exp (μ * t - μ ^ 2 / 2) - (1 + μ * clipL L t)) (gaussianReal 0 1) :=
    ((hsq.const_mul 2).add (hq.const_mul 2)).sub hp
  have hlhs : Integrable (fun t => Real.exp (μ * t - μ ^ 2 / 2) ^ 2 / (1 + μ * clipL L t))
      (gaussianReal 0 1) := by
    refine hrhs.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hc := continuous_clipL L
      have hqc : Continuous fun t : ℝ => Real.exp (μ * t - μ ^ 2 / 2) ^ 2 := by fun_prop
      have hpc : Continuous fun t : ℝ => 1 + μ * clipL L t := by fun_prop
      refine (hqc.div hpc fun t => ?_).aestronglyMeasurable
      have := one_add_clip_ge_half hL0 hμ t
      exact ne_of_gt (by linarith)
    · have h1 := one_add_clip_ge_half hL0 hμ t
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      exact key t
  calc _ ≤ ∫ t, (2 * (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2
      + 2 * Real.exp (μ * t - μ ^ 2 / 2) - (1 + μ * clipL L t)) ∂(gaussianReal 0 1) :=
        integral_mono hlhs hrhs key
    _ = _ := by
        have ha : Integrable (fun t => 2 * (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2
            + 2 * Real.exp (μ * t - μ ^ 2 / 2)) (gaussianReal 0 1) :=
          (hsq.const_mul 2).add (hq.const_mul 2)
        rw [integral_sub ha hp,
          integral_add (hsq.const_mul 2) (hq.const_mul 2), integral_const_mul, integral_const_mul,
          yo_gauss_int_q, yo_integral_one_add_clip L μ hL0]
        ring

end GwExponent.Algebra
