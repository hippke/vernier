-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Scalar inequality, odd part (package `BBCalcOdd`, part BB)

Statement. For `0 < r ≤ 1` and `0 ≤ x ≤ 1`:  `2 r x ≤ (1 + x)^r - (1 - x)^r`  (real powers).
Helper: for `u, v > 0` with `u v ≤ 1` and `r ≤ 1`:  `2 ≤ u^{r-1} + v^{r-1}`.

Source: standard proof of Bonami's two-point inequality (O'Donnell, *Analysis of Boolean Functions*, ch. 9-10);
used in `BBCalcEven` (derivative of the even part). Numerics: `check_bb.py` (`calcOdd`).

Proof plan.
* `bb_amgm_neg`: put `a = u^{r-1}`, `b = v^{r-1}` (both `> 0`, `Real.rpow_pos_of_pos`). `a * b = (u v)^{r-1}`
  (`Real.mul_rpow`, `u, v ≥ 0`) `≥ 1` (`Real.one_le_rpow_of_pos_of_le_one_of_nonpos`, `0 < u v ≤ 1`, `r - 1 ≤ 0`).
  Then `a + b ≥ 2` from `(a + b)² ≥ 4 a b ≥ 4` (`nlinarith [sq_nonneg (a - b)]`, `a + b > 0`).
* `bb_calc_odd`: `φ x = (1 + x)^r - (1 - x)^r - 2 r x`. Show `MonotoneOn φ (Icc 0 1)` by
  `monotoneOn_of_deriv_nonneg (convex_Icc 0 1)`:
  - continuity on `Icc 0 1`: `Real.continuousAt_rpow_const _ _ (Or.inr hr0.le)` composed with `1 ± x`
    (`ContinuousOn.rpow_const` with `Or.inr`), `continuousOn_id`, constants;
  - on `interior (Icc 0 1) = Ioo 0 1` (`interior_Icc`): `1 + x > 0`, `1 - x > 0`; derivative from
    `HasDerivAt.rpow_const` (`(hasDerivAt_id x).const_add 1`, `((hasDerivAt_id x).const_sub 1)`, `Or.inl (ne')`):
    `φ' x = r (1+x)^{r-1} + r (1-x)^{r-1} - 2 r` (`HasDerivAt.deriv`; `ring_nf` on the chain-rule factors);
  - `φ' x ≥ 0`: `r * (bb_amgm_neg (1+x) (1-x) _ _ (by nlinarith) hr1 - 2) ≥ 0`, `(1+x)(1-x) = 1 - x² ≤ 1`.
  Then `φ 0 = 1 - 1 - 0 = 0` (`Real.one_rpow`) and `φ 0 ≤ φ x`.
-/

namespace GwExponent.Algebra

/-- AM-GM for the negative-exponent pair: if `u v ≤ 1` and `r ≤ 1`, then `u^(r-1) + v^(r-1) ≥ 2`.
Indeed `a = u^(r-1)`, `b = v^(r-1)` satisfy `a b = (u v)^(r-1) ≥ 1`, and `(a+b)^2 ≥ 4ab ≥ 4`. -/
theorem bb_amgm_neg {r u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u * v ≤ 1) (hr1 : r ≤ 1) :
    2 ≤ u ^ (r - 1) + v ^ (r - 1) := by
  have ha : 0 < u ^ (r - 1) := Real.rpow_pos_of_pos hu _
  have hb : 0 < v ^ (r - 1) := Real.rpow_pos_of_pos hv _
  have hab : 1 ≤ u ^ (r - 1) * v ^ (r - 1) := by
    rw [← Real.mul_rpow hu.le hv.le]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos hu hv) huv (by linarith)
  nlinarith [sq_nonneg (u ^ (r - 1) - v ^ (r - 1)), sq_nonneg (u ^ (r - 1) + v ^ (r - 1) - 2)]

/-- Bonami's odd-part inequality `2 r x ≤ (1+x)^r - (1-x)^r` on `[0,1]` for `0 < r ≤ 1`.
Proof: `φ x = (1+x)^r - (1-x)^r - 2 r x` is continuous, and on `(0,1)` its derivative is
`r ((1+x)^(r-1) + (1-x)^(r-1) - 2) ≥ 0` by `bb_amgm_neg`, so `φ` is monotone and `φ 0 = 0`. -/
theorem bb_calc_odd {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * r * x ≤ (1 + x) ^ r - (1 - x) ^ r := by
  have hc : Continuous (fun y : ℝ => (1 + y) ^ r - (1 - y) ^ r - 2 * r * y) := by
    have hp : Continuous (fun y : ℝ => (1 + y) ^ r) :=
      (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr hr0.le)
    have hm : Continuous (fun y : ℝ => (1 - y) ^ r) :=
      (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hr0.le)
    exact (hp.sub hm).sub (continuous_const.mul continuous_id)
  have hd : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (fun y : ℝ => (1 + y) ^ r - (1 - y) ^ r - 2 * r * y)
        (1 * r * (1 + y) ^ (r - 1) - -1 * r * (1 - y) ^ (r - 1) - 2 * r * 1) y := by
    intro y hy
    have hy1 : (1 + y) ≠ 0 := (by linarith [hy.1] : (0:ℝ) < 1 + y).ne'
    have hy2 : (1 - y) ≠ 0 := (by linarith [hy.2] : (0:ℝ) < 1 - y).ne'
    have h1 : HasDerivAt (fun z : ℝ => (1 + z) ^ r) (1 * r * (1 + y) ^ (r - 1)) y :=
      ((hasDerivAt_id' y).const_add 1).rpow_const (Or.inl hy1)
    have h2 : HasDerivAt (fun z : ℝ => (1 - z) ^ r) (-1 * r * (1 - y) ^ (r - 1)) y :=
      ((hasDerivAt_id' y).const_sub 1).rpow_const (Or.inl hy2)
    have h3 : HasDerivAt (fun z : ℝ => 2 * r * z) (2 * r * 1) y :=
      (hasDerivAt_id' y).const_mul (2 * r)
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn (fun y : ℝ => (1 + y) ^ r - (1 - y) ^ r - 2 * r * y) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hd y hy).deriv]
      have huv : (1 + y) * (1 - y) ≤ 1 := by nlinarith [sq_nonneg y]
      have key := bb_amgm_neg (r := r) (u := 1 + y) (v := 1 - y) (by linarith [hy.1])
        (by linarith [hy.2]) huv hr1
      have hprod := mul_nonneg hr0.le (sub_nonneg.2 key)
      nlinarith [hprod]
  have h0 := hmono (Set.left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [add_zero, sub_zero, Real.one_rpow, mul_zero, sub_self] at h0
  linarith

end GwExponent.Algebra
