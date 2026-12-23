-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoCoordExact
import GwExponent.Algebra.YoCoordChi
import GwExponent.Algebra.YoTail
import GwExponent.Algebra.GaussScalar

/-!
# One coordinate: explicit L² error of the clipped kernel (package `YoCoordErr`, part Yo)

Statement. For `L ≥ 1`, `|μ| L ≤ 1/2`, under `γ = N(0,1)`:
`∫ (1 + μ clip(t,-L,L) - exp(μt - μ²/2))² dγ ≤ 2(e-2) μ⁴ + 8 μ² e^{-L²/2}/L²`.
Source: ONE_BIT.md display `E_φ(P-Q)² ≤ 2(e^{μ²} - 1 - μ²) + 2μ² E_φ(|Y| - L)_+²`, with both terms made explicit.

Proof plan.
* Pointwise `(A + B)² ≤ 2A² + 2B²` with `A = 1 + μt - q`, `B = μ(clip t - t)` (`add_pow_le_pow_mul_pow_of_sq_le_sq`-free:
  `nlinarith [sq_nonneg (A - B)]`); note `1 + μ clip - q = A + B` (`ring`).
* Integrate (`integral_mono`, integrability: `yo_coord_sq_integrable`, `yo_coord_main_integrable`,
  `yo_tail_integrable` times `μ²`): `≤ 2(e^{μ²} - 1 - μ²) + 2μ² ∫(clip - t)²`
  (`yo_coord_main_exact`, `integral_mul_left`).
* `e^{μ²} - 1 - μ² ≤ (e - 2) μ⁴`: `l4b` (`GaussScalar.lean`) with `v = μ²`, `0 ≤ v ≤ 1` (`|μ| ≤ 1/2` from
  `|μ| L ≤ 1/2`, `L ≥ 1`); `(μ²)² = μ⁴`.
* `∫ (clip - t)² ≤ 4 e^{-L²/2}/L²` (`yo_tail_sq`, `L > 0`); `mul_le_mul_of_nonneg_left`; `ring_nf`/`linarith`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_coord_err {L μ : ℝ} (hL : 1 ≤ L) (hμ : |μ| * L ≤ 1 / 2) :
    ∫ t, (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 ∂(gaussianReal 0 1) ≤
      2 * (Real.exp 1 - 2) * μ ^ 4 + 8 * μ ^ 2 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  set γ := gaussianReal 0 1
  have hA := yo_coord_main_integrable μ
  have hT := (yo_tail_integrable L).const_mul (μ ^ 2)
  have hRHS : Integrable (fun t => 2 * (1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 +
      2 * (μ ^ 2 * (clipL L t - t) ^ 2)) γ := (hA.const_mul 2).add (hT.const_mul 2)
  have hmono : ∫ t, (1 + μ * clipL L t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 ∂γ ≤
      ∫ t, (2 * (1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 +
        2 * (μ ^ 2 * (clipL L t - t) ^ 2)) ∂γ := by
    refine integral_mono (yo_coord_sq_integrable hL hμ) hRHS fun t => ?_
    nlinarith [sq_nonneg ((1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) - μ * (clipL L t - t))]
  have hμ2 : |μ| ≤ 1 / 2 := by nlinarith [abs_nonneg μ]
  have hv1 : μ ^ 2 ≤ 1 := by
    have : μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
    nlinarith [abs_nonneg μ]
  have hl4 := l4b (sq_nonneg μ) hv1
  have htail := yo_tail_sq hL0
  rw [integral_add (hA.const_mul 2) (hT.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, yo_coord_main_exact] at hmono
  have h2 : μ ^ 2 * ∫ t, (clipL L t - t) ^ 2 ∂γ ≤
      μ ^ 2 * (4 * Real.exp (-(L ^ 2) / 2) / L ^ 2) :=
    mul_le_mul_of_nonneg_left htail (sq_nonneg μ)
  have h4 : (μ ^ 2) ^ 2 = μ ^ 4 := by ring
  rw [h4] at hl4
  have : 8 * μ ^ 2 * Real.exp (-(L ^ 2) / 2) / L ^ 2 =
      2 * (μ ^ 2 * (4 * Real.exp (-(L ^ 2) / 2) / L ^ 2)) := by ring
  rw [this]
  linarith

end GwExponent.Algebra
