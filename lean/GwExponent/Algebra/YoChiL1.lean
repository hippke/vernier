-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# L¹ distance at most the square root of the chi-square divergence (package `YoChiL1`, part Yo)

Statement. On any measure space `(Ω, ν)`, for `P > 0`, `Q ≥ 0`, both integrable with `∫ P = ∫ Q = 1`, and
`Q²/P` integrable: `∫ |P - Q| ≤ √(∫ Q²/P - 1)` (the right side is `√χ²(Q ‖ P)`).
Source: ONE_BIT.md (chi-square route; here without KL and Pinsker).

Proof plan (pointwise AM-GM, no Hölder).
* `X := ∫ Q²/P`. Pointwise `(P - Q)²/P = Q²/P - 2Q + P` (`field_simp`, `ring`; `P ω ≠ 0`), so
  `∫ (P - Q)²/P = X - 1` (`integral_add`, `integral_sub`, `integral_mul_left`; integrability of each piece). In
  particular `0 ≤ X - 1` (`integral_nonneg`, `div_nonneg (sq_nonneg _) (hP0 ω).le`).
* For `t > 0`: `|P - Q| ≤ (P - Q)²/(2tP) + tP/2` pointwise (AM-GM: `0 ≤ (|P-Q| - tP)²/(2tP)`; `nlinarith`/
  `div_add_div`, `sq_abs`), hence `∫|P - Q| ≤ (X - 1)/(2t) + t/2` (`integral_mono`, `integral_add`,
  `integral_div`, `integral_mul_left`).
* If `X - 1 > 0` take `t = √(X - 1)` (`Real.sq_sqrt`, `Real.sqrt_pos`): bound `= √(X-1)`. If `X - 1 = 0`:
  the bound `≤ t/2` for all `t > 0` gives `∫|P - Q| ≤ 0 = √0` (`le_of_forall_pos_le_add` or `le_of_forall_lt'`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- Pointwise: `(P - Q)²/P = Q²/P - 2Q + P` for `P ≠ 0`. -/
private lemma yo_chi_pointwise (p q : ℝ) (hp : p ≠ 0) :
    (p - q) ^ 2 / p = q ^ 2 / p - 2 * q + p := by
  field_simp
  ring

/-- Pointwise AM-GM: `|p - q| ≤ (p - q)²/p/(2t) + t p/2` for `p, t > 0`. -/
private lemma yo_amgm (p q t : ℝ) (hp : 0 < p) (ht : 0 < t) :
    |p - q| ≤ (p - q) ^ 2 / p / (2 * t) + t * p / 2 := by
  have h : (p - q) ^ 2 / p / (2 * t) + t * p / 2 - |p - q| = (|p - q| - t * p) ^ 2 / (2 * t * p) := by
    have : (p - q) ^ 2 = |p - q| ^ 2 := (sq_abs _).symm
    rw [this]
    field_simp
    ring
  have : 0 ≤ (|p - q| - t * p) ^ 2 / (2 * t * p) := by positivity
  linarith

theorem yo_l1_le_sqrt_chi {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (P Q : Ω → ℝ)
    (hP0 : ∀ ω, 0 < P ω) (hQ0 : ∀ ω, 0 ≤ Q ω) (hP : Integrable P ν) (hQ : Integrable Q ν)
    (hQP : Integrable (fun ω => Q ω ^ 2 / P ω) ν) (hP1 : ∫ ω, P ω ∂ν = 1) (hQ1 : ∫ ω, Q ω ∂ν = 1) :
    ∫ ω, |P ω - Q ω| ∂ν ≤ Real.sqrt (∫ ω, Q ω ^ 2 / P ω ∂ν - 1) := by
  set X := ∫ ω, Q ω ^ 2 / P ω ∂ν with hX
  have hfun : (fun ω => (P ω - Q ω) ^ 2 / P ω) = fun ω => Q ω ^ 2 / P ω - 2 * Q ω + P ω := by
    funext ω
    exact yo_chi_pointwise _ _ (hP0 ω).ne'
  have hgi : Integrable (fun ω => (P ω - Q ω) ^ 2 / P ω) ν := by
    rw [hfun]
    exact (hQP.sub (hQ.const_mul 2)).add hP
  have hgint : ∫ ω, (P ω - Q ω) ^ 2 / P ω ∂ν = X - 1 := by
    have h2 : Integrable (fun ω => Q ω ^ 2 / P ω - 2 * Q ω) ν := hQP.sub (hQ.const_mul 2)
    have e1 : ∫ ω, (Q ω ^ 2 / P ω - 2 * Q ω + P ω) ∂ν
        = ∫ ω, (Q ω ^ 2 / P ω - 2 * Q ω) ∂ν + ∫ ω, P ω ∂ν := integral_add h2 hP
    have e2 : ∫ ω, (Q ω ^ 2 / P ω - 2 * Q ω) ∂ν
        = ∫ ω, Q ω ^ 2 / P ω ∂ν - ∫ ω, 2 * Q ω ∂ν := integral_sub hQP (hQ.const_mul 2)
    rw [hfun, e1, e2, integral_const_mul, hP1, hQ1]
    ring
  have hc : 0 ≤ X - 1 := by
    rw [← hgint]
    exact integral_nonneg fun ω => div_nonneg (sq_nonneg _) (hP0 ω).le
  have hbound : ∀ t : ℝ, 0 < t → ∫ ω, |P ω - Q ω| ∂ν ≤ (X - 1) / (2 * t) + t / 2 := by
    intro t ht
    have h1 : Integrable (fun ω => (P ω - Q ω) ^ 2 / P ω / (2 * t) + t * P ω / 2) ν :=
      (hgi.div_const _).add ((hP.const_mul t).div_const 2)
    calc ∫ ω, |P ω - Q ω| ∂ν
        ≤ ∫ ω, ((P ω - Q ω) ^ 2 / P ω / (2 * t) + t * P ω / 2) ∂ν :=
          integral_mono (hP.sub hQ).abs h1 fun ω => yo_amgm _ _ t (hP0 ω) ht
      _ = (X - 1) / (2 * t) + t / 2 := by
          rw [integral_add (hgi.div_const _) ((hP.const_mul t).div_const 2), integral_div,
            integral_div, integral_const_mul, hgint, hP1]
          ring
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hbound (2 * ε) (by positivity)
    rw [← h0] at this
    simp only [zero_div, zero_add] at this ⊢
    linarith
  · have hs : 0 < Real.sqrt (X - 1) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (X - 1) ^ 2 = X - 1 := Real.sq_sqrt hc
    refine (hbound _ hs).trans (le_of_eq ?_)
    field_simp
    nlinarith [hsq]

end GwExponent.Algebra
