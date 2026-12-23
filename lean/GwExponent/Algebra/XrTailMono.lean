-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrMills

open MeasureTheory ProbabilityTheory

/-!
# Monotonicity of `Φ̄(y) e^{y²/2 + y}` and its consequences (package `XrTailMono`)

Source: G1CORNER.md sect. 2, steps (1)-(2): the `χ²₁` hazard is at most `1/2 + 1/(2√s)`, written multiplicatively.

* `xrTail_monoOn`: `y ↦ Φ̄(y) exp(y²/2 + y)` is monotone on `[0, ∞)`.
* `xrTail_ratio`: for `0 ≤ y₁ ≤ y₂`: `Φ̄(y₁) ≤ exp((y₂² - y₁²)/2 + (y₂ - y₁)) Φ̄(y₂)`.
* `xrTail_lower`: for `0 ≤ y`: `exp(-(y²/2 + y))/2 ≤ Φ̄(y)`.

Proof plan.
* `G(y) = xrTail y * exp(y²/2 + y)`; `HasDerivAt G (exp(y²/2+y) * ((y + 1) xrTail y - φ y)) y` from
  `xrTail_hasDerivAt` and `HasDerivAt.mul`, `(Real.hasDerivAt_exp _).comp`; nonnegative on `y ≥ 0` by `xr_mills`.
  `monotoneOn_of_deriv_nonneg (convex_Ici 0)` (continuity from differentiability; interior `Ioi 0`).
* `xrTail_ratio`: `G y₁ ≤ G y₂`, divide by `exp(y₁²/2 + y₁) > 0`, combine exponentials (`Real.exp_add`, `Real.exp_sub`).
* `xrTail_lower`: `G 0 = 1/2 ≤ G y` (`xrTail_zero`), rearrange.
-/

namespace GwExponent.Algebra

/-- The exponent `y²/2 + y` has derivative `y + 1`. -/
private lemma xrTailQ_hasDerivAt (y : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x) (y + 1) y := by
  have h := ((hasDerivAt_pow 2 y).div_const 2).add (hasDerivAt_id' y)
  convert h using 1
  norm_num

/-- Derivative of `G(y) = Φ̄(y) e^{y²/2 + y}`. -/
private lemma xrTailG_hasDerivAt (y : ℝ) :
    HasDerivAt (fun x => xrTail x * Real.exp (x ^ 2 / 2 + x))
      (-gaussianPDFReal 0 1 y * Real.exp (y ^ 2 / 2 + y)
        + xrTail y * (Real.exp (y ^ 2 / 2 + y) * (y + 1))) y :=
  (xrTail_hasDerivAt y).mul ((xrTailQ_hasDerivAt y).exp)

/-- The derivative of `G` is nonnegative on `[0, ∞)` by the Mills bound. -/
private lemma xrTailG_deriv_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ -gaussianPDFReal 0 1 y * Real.exp (y ^ 2 / 2 + y)
        + xrTail y * (Real.exp (y ^ 2 / 2 + y) * (y + 1)) := by
  have key : -gaussianPDFReal 0 1 y * Real.exp (y ^ 2 / 2 + y)
        + xrTail y * (Real.exp (y ^ 2 / 2 + y) * (y + 1))
      = Real.exp (y ^ 2 / 2 + y) * ((y + 1) * xrTail y - gaussianPDFReal 0 1 y) := by ring
  rw [key]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (by linarith [xr_mills hy]))

theorem xrTail_monoOn :
    MonotoneOn (fun y => xrTail y * Real.exp (y ^ 2 / 2 + y)) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · intro y _
    exact (xrTailG_hasDerivAt y).continuousAt.continuousWithinAt
  · intro y _
    exact (xrTailG_hasDerivAt y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(xrTailG_hasDerivAt y).deriv]
    exact xrTailG_deriv_nonneg (le_of_lt hy)

theorem xrTail_ratio {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ ≤ y₂) :
    xrTail y₁ ≤ Real.exp ((y₂ ^ 2 - y₁ ^ 2) / 2 + (y₂ - y₁)) * xrTail y₂ := by
  have h : xrTail y₁ * Real.exp (y₁ ^ 2 / 2 + y₁) ≤ xrTail y₂ * Real.exp (y₂ ^ 2 / 2 + y₂) :=
    xrTail_monoOn (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans h12)) h12
  have e : Real.exp ((y₂ ^ 2 - y₁ ^ 2) / 2 + (y₂ - y₁))
      = Real.exp (y₂ ^ 2 / 2 + y₂) / Real.exp (y₁ ^ 2 / 2 + y₁) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (xrTail y₂) (Real.exp (y₂ ^ 2 / 2 + y₂))]

theorem xrTail_lower {y : ℝ} (hy : 0 ≤ y) : Real.exp (-(y ^ 2 / 2 + y)) / 2 ≤ xrTail y := by
  have h : xrTail 0 * Real.exp (0 ^ 2 / 2 + 0) ≤ xrTail y * Real.exp (y ^ 2 / 2 + y) :=
    xrTail_monoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  rw [xrTail_zero] at h
  have h0 : (0:ℝ) ^ 2 / 2 + 0 = 0 := by norm_num
  rw [h0, Real.exp_zero, mul_one] at h
  have hprod : Real.exp (-(y ^ 2 / 2 + y)) * Real.exp (y ^ 2 / 2 + y) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : Real.exp (-(y ^ 2 / 2 + y)) * (xrTail y * Real.exp (y ^ 2 / 2 + y))
      = xrTail y := by
    rw [← mul_assoc, mul_comm (Real.exp (-(y ^ 2 / 2 + y))) (xrTail y), mul_assoc, hprod, mul_one]
  have hle := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(y ^ 2 / 2 + y))).le
  linarith

end GwExponent.Algebra
