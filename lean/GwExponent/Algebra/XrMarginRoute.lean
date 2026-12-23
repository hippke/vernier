-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrShift

/-!
# Per-test bound with the TRUE false-alarm probability, margin route (package `XrMarginRoute`)

Source: G1CORNER.md sect. 3, Thm CC** (i), in the simplified form without split (the design report sect. 4).
Let `p = P₀(η ≤ Y) > 0`, `L = ln(1/p)`, `L' = L + ln(1/ε)`, `0 < ε ≤ 1`, `aₖ > 0`. If
`d ≤ ε² aₖ/2` and `32 L' w ≤ ε⁴ aₖ²` then `P_m(η ≤ Y) ≤ e^{5ε/2} p`.

Proof plan. If `L' = 0` then `p = 1` (both logs are `≥ 0`: `Real.log_nonneg`, `one_le_one_div`; `xrP0_le_one`),
and `P_m ≤ 1 = p ≤ e^{5ε/2} p` (`xrPm_le_one`). Else `L' > 0`; put `r = ε² aₖ/2 > 0`, `V = ε⁴ aₖ²/(32 L') > 0`
(`w ≤ V` from the hypothesis, `le_div_iff₀`). `xr_shift`: first factor: `v = (d + r)/aₖ ≤ ε²`, so
`v/2 + √v ≤ ε²/2 + ε ≤ 3ε/2` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`, `ε ≤ 1`). Second term:
`r²/(8V) = L'` (`field_simp`; `ring`), `exp(-L') = p · ε` (`Real.exp_neg`, `Real.exp_add`, `Real.exp_log`,
`one_div`, `p > 0`, `ε > 0`). Total `≤ (e^{3ε/2} + ε) p ≤ e^{3ε/2}(1 + ε) p ≤ e^{5ε/2} p`
(`Real.add_one_le_exp`, `Real.exp_add`, `Real.one_le_exp`).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem xr_margin_route (a m : ι → ℝ) {k : ι} (hk : 0 < a k) (η : ℝ) {eps : ℝ} (he0 : 0 < eps)
    (he1 : eps ≤ 1) (hp : 0 < xrP0 a η) (hd : xrD a m ≤ eps ^ 2 * a k / 2)
    (hw : 32 * (Real.log (1 / xrP0 a η) + Real.log (1 / eps)) * xrW a m ≤ eps ^ 4 * a k ^ 2) :
    xrPm a m η ≤ Real.exp (5 * eps / 2) * xrP0 a η := by
  have hp1 : xrP0 a η ≤ 1 := xrP0_le_one a η
  have hPm1 : xrPm a m η ≤ 1 := xrPm_le_one a m η
  have hpnn : 0 ≤ xrP0 a η := xrP0_nonneg a η
  have hpos1 : 0 < 1 / xrP0 a η := one_div_pos.mpr hp
  have hepos1 : 0 < 1 / eps := one_div_pos.mpr he0
  have hL : 0 ≤ Real.log (1 / xrP0 a η) := Real.log_nonneg (one_le_one_div hp hp1)
  have hℓ : 0 ≤ Real.log (1 / eps) := Real.log_nonneg (one_le_one_div he0 he1)
  have hexp5 : 1 ≤ Real.exp (5 * eps / 2) := Real.one_le_exp (by positivity)
  by_cases hzero : Real.log (1 / xrP0 a η) + Real.log (1 / eps) = 0
  · -- degenerate case: both logarithms vanish, so p = 1 and the bound is trivial
    have hL0 : Real.log (1 / xrP0 a η) = 0 := by linarith
    have h1 : 1 / xrP0 a η = 1 := by
      rw [← Real.exp_log hpos1, hL0, Real.exp_zero]
    have hp_eq : xrP0 a η = 1 := inv_eq_one.mp (by rw [← one_div]; exact h1)
    rw [hp_eq, mul_one]
    exact le_trans hPm1 hexp5
  · have hLp : 0 < Real.log (1 / xrP0 a η) + Real.log (1 / eps) :=
      lt_of_le_of_ne (add_nonneg hL hℓ) (Ne.symm hzero)
    set L := Real.log (1 / xrP0 a η) with hLdef
    set ℓ := Real.log (1 / eps) with hℓdef
    have hexpL : Real.exp (-L) = xrP0 a η := by
      rw [hLdef, Real.exp_neg, Real.exp_log hpos1, one_div, inv_inv]
    have hexpℓ : Real.exp (-ℓ) = eps := by
      rw [hℓdef, Real.exp_neg, Real.exp_log hepos1, one_div, inv_inv]
    have hak : 0 < a k := hk
    have hak' : a k ≠ 0 := hak.ne'
    have he0' : eps ≠ 0 := he0.ne'
    have hLp' : L + ℓ ≠ 0 := hLp.ne'
    set r := eps ^ 2 * a k / 2 with hrdef
    set V := eps ^ 4 * a k ^ 2 / (32 * (L + ℓ)) with hVdef
    have hr : 0 < r := by rw [hrdef]; positivity
    have hV : 0 < V := by
      rw [hVdef]
      apply div_pos
      · positivity
      · linarith
    have hW : xrW a m ≤ V := by
      rw [hVdef, le_div_iff₀ (by linarith)]
      nlinarith [hw]
    have hd' : xrD a m + r ≤ eps ^ 2 * a k := by
      rw [hrdef]; linarith
    have hshift := xr_shift a m hk hr hV hW η
    have hv : (xrD a m + r) / a k ≤ eps ^ 2 := by
      rw [div_le_iff₀ hak]; exact hd'
    have hsq : Real.sqrt ((xrD a m + r) / a k) ≤ eps := by
      calc Real.sqrt ((xrD a m + r) / a k) ≤ Real.sqrt (eps ^ 2) := Real.sqrt_le_sqrt hv
        _ = eps := Real.sqrt_sq he0.le
    have hlin : (xrD a m + r) / (2 * a k) = ((xrD a m + r) / a k) / 2 := by
      field_simp
    have hsum : (xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k) ≤ 3 * eps / 2 := by
      rw [hlin]
      nlinarith [hv, hsq, he0, he1]
    have hE1 : Real.exp ((xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k))
        ≤ Real.exp (3 * eps / 2) := Real.exp_le_exp.mpr hsum
    have hE2 : Real.exp (-(r ^ 2) / (8 * V)) = xrP0 a η * eps := by
      have hkey : -(r ^ 2) / (8 * V) = -(L + ℓ) := by
        rw [hrdef, hVdef]
        field_simp
        ring
      rw [hkey, neg_add, Real.exp_add, hexpL, hexpℓ]
    rw [hE2] at hshift
    have hmul : Real.exp ((xrD a m + r) / (2 * a k) + Real.sqrt ((xrD a m + r) / a k)) * xrP0 a η
        ≤ Real.exp (3 * eps / 2) * xrP0 a η := mul_le_mul_of_nonneg_right hE1 hpnn
    have hX : Real.exp (3 * eps / 2) + eps ≤ Real.exp (5 * eps / 2) := by
      have h1 : Real.exp (5 * eps / 2) = Real.exp (3 * eps / 2) * Real.exp eps := by
        rw [← Real.exp_add]; ring_nf
      have h2 : eps + 1 ≤ Real.exp eps := by linarith [Real.add_one_le_exp eps]
      have h3 : 1 ≤ Real.exp (3 * eps / 2) := Real.one_le_exp (by linarith)
      rw [h1]
      nlinarith
    have hXp : (Real.exp (3 * eps / 2) + eps) * xrP0 a η ≤ Real.exp (5 * eps / 2) * xrP0 a η :=
      mul_le_mul_of_nonneg_right hX hpnn
    nlinarith [hshift, hmul, hXp]

end GwExponent.Algebra
