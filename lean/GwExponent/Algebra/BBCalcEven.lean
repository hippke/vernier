-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBCalcOdd

/-!
# Scalar inequality, even part (package `BBCalcEven`, part BB)

Statement. For `0 < r ≤ 1` and `0 ≤ x ≤ 1`:
`1 + (1 + r) r x² / 2 ≤ ((1 + x)^{1+r} + (1 - x)^{1+r}) / 2`  (real powers `1 + r`, natural square).

This is the scalar core of Bonami's two-point inequality for the exponent `p = 1 + r ∈ (1, 2]`: the right side is
`∑_k C(p, 2k) x^{2k} ≥ 1 + C(p, 2) x²` (all `C(p, 2k) ≥ 0` for `1 < p ≤ 2`); here proved by calculus instead of
the binomial series. Numerics: `bb_numerics/check_bb.py` (`calcEven`, min slack 0 at `x = 0`).

Proof plan. `ψ x = ((1+x)^{1+r} + (1-x)^{1+r})/2 - 1 - (1+r) r x²/2`; `MonotoneOn ψ (Icc 0 1)` by
`monotoneOn_of_deriv_nonneg (convex_Icc 0 1)`:
* continuity: `ContinuousOn.rpow_const` with `Or.inr (by linarith : 0 ≤ 1 + r)`, polynomial part `continuity`/`fun_prop`;
* on `Ioo 0 1` (`interior_Icc`): `HasDerivAt.rpow_const` for `1 + x` and `1 - x` (base `≠ 0`), so
  `ψ' x = (1+r)/2 · ((1+x)^r - (1-x)^r) - (1+r) r x` (note `(1 + r) - 1 = r`: rewrite the exponent with
  `add_sub_cancel_left` before `ring_nf`; `HasDerivAt.deriv`);
* `ψ' x = (1+r)/2 · ((1+x)^r - (1-x)^r - 2 r x) ≥ 0` by `bb_calc_odd hr0 hr1` (`mul_nonneg`).
`ψ 0 = (1 + 1)/2 - 1 - 0 = 0` (`Real.one_rpow`), so `0 = ψ 0 ≤ ψ x`; rearrange with `linarith`.
-/

namespace GwExponent.Algebra

theorem bb_calc_even {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + (1 + r) * r / 2 * x ^ 2 ≤ ((1 + x) ^ (1 + r) + (1 - x) ^ (1 + r)) / 2 := by
  have hp : (0 : ℝ) ≤ 1 + r := by linarith
  -- derivative of the auxiliary function `ψ y = ((1+y)^(1+r) + (1-y)^(1+r))/2 - 1 - (1+r) r y²/2`
  have hderiv : ∀ y : ℝ, 0 < 1 + y → 0 < 1 - y →
      HasDerivAt (fun y : ℝ => ((1 + y) ^ (1 + r) + (1 - y) ^ (1 + r)) / 2 - 1 - (1 + r) * r / 2 * y ^ 2)
        ((1 + r) / 2 * ((1 + y) ^ r - (1 - y) ^ r) - (1 + r) * r * y) y := by
    intro y h1 h2
    have e : (1 + r) - 1 = r := by ring
    have A : HasDerivAt (fun y : ℝ => (1 + y) ^ (1 + r)) ((1 + r) * (1 + y) ^ r) y := by
      have := ((hasDerivAt_id' y).const_add 1).rpow_const (p := 1 + r) (Or.inl h1.ne')
      convert this using 1
      rw [e]
      ring
    have B : HasDerivAt (fun y : ℝ => (1 - y) ^ (1 + r)) (-((1 + r) * (1 - y) ^ r)) y := by
      have := ((hasDerivAt_id' y).const_sub 1).rpow_const (p := 1 + r) (Or.inl h2.ne')
      convert this using 1
      rw [e]
      ring
    have C := (((A.add B).div_const 2).sub_const 1).sub
      ((hasDerivAt_pow 2 y).const_mul ((1 + r) * r / 2))
    convert C using 1
    · norm_num
      ring
  have hmono : MonotoneOn
      (fun y : ℝ => ((1 + y) ^ (1 + r) + (1 - y) ^ (1 + r)) / 2 - 1 - (1 + r) * r / 2 * y ^ 2)
      (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · -- continuity on [0, 1]
      apply ContinuousOn.sub
      · apply ContinuousOn.sub
        · apply ContinuousOn.div_const
          apply ContinuousOn.add
          · exact ContinuousOn.rpow_const (by fun_prop) (fun y _ => Or.inr hp)
          · exact ContinuousOn.rpow_const (by fun_prop) (fun y _ => Or.inr hp)
        · exact continuousOn_const
      · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    · -- differentiability on the interior (0, 1)
      intro y hy
      rw [interior_Icc] at hy
      exact ((hderiv y (by linarith [hy.1]) (by linarith [hy.2])).differentiableAt).differentiableWithinAt
    · -- nonnegative derivative, from the odd-part inequality
      intro y hy
      rw [interior_Icc] at hy
      obtain ⟨hy0, hy1⟩ := hy
      rw [(hderiv y (by linarith) (by linarith)).deriv]
      have key := bb_calc_odd hr0 hr1 hy0.le hy1.le
      have hpos : 0 ≤ (1 + r) / 2 := by linarith
      have eq : (1 + r) / 2 * ((1 + y) ^ r - (1 - y) ^ r) - (1 + r) * r * y
          = (1 + r) / 2 * ((1 + y) ^ r - (1 - y) ^ r - 2 * r * y) := by ring
      rw [eq]
      exact mul_nonneg hpos (by linarith)
  have h0 : ((1 + 0 : ℝ) ^ (1 + r) + (1 - 0 : ℝ) ^ (1 + r)) / 2 - 1 - (1 + r) * r / 2 * (0 : ℝ) ^ 2 = 0 := by
    norm_num [Real.one_rpow]
  have h := hmono (Set.left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  dsimp only at h
  rw [h0] at h
  linarith

end GwExponent.Algebra
