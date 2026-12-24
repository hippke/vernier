-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs

/-!
# Tf package `TfRetPoly` (polynomial lower bound of the cos² law)

Statement: `1 - m + m²/3 - m³/15 ≤ retCos2 m` for `0 ≤ m ≤ 1`.

Proof plan (~80 lines). `m ≤ 1 < (π/2)²` (`Real.pi_gt_three`), so `retCos2 m = cos(√m)²`. With `y = √m`,
`cos² y = (1 + cos 2y)/2` (`Real.cos_sq`). For `z = 2y ∈ [0, 2]`: `cos z ≥ 1 - z²/2 + z⁴/24 - z⁶/720` (true for all real
`z`). Route A (|z| ≤ 1 is not guaranteed, so use the global bound): chain of derivative arguments, each by
`monotoneOn_of_deriv_nonneg` on `[0, ∞)` (even functions): `sin z ≤ z` (`Real.sin_le`), `cos z ≥ 1 - z²/2`
(`Real.one_sub_sq_div_two_le_cos`), `sin z ≥ z - z³/6`, `cos z ≤ 1 - z²/2 + z⁴/24`, `sin z ≤ z - z³/6 + z⁵/120`,
`cos z ≥ 1 - z²/2 + z⁴/24 - z⁶/720`. Then `cos² y ≥ 1 - y² + y⁴/3 - 2y⁶/45 ≥ 1 - m + m²/3 - m³/15`
(`y² = m`, `Real.sq_sqrt`; `2/45 ≤ 1/15`, `m³ ≥ 0`). Route B for `m ≤ 1/4` only (`z ≤ 1`): `Real.cos_bound`-type
`|cos z - (1 - z²/2 + z⁴/24)| ≤ |z|⁶ · 7/4320` from `Complex.exp_bound`; not sufficient for `m ∈ (1/4, 1]`.
-/

open Real

namespace GwPaper.Ct

private lemma tfrp_aux (f f' : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (hp : ∀ t, 0 ≤ t → 0 ≤ f' t) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuousOn
    · intro t _; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]; exact hp t (le_of_lt ht)
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  linarith

private lemma tfrp_cos_le (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := tfrp_aux (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (fun t => -t + t ^ 3 / 6 + sin t)
    (fun t => by
      have := ((((hasDerivAt_id t).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id t).pow 4).div_const 24) |>.sub (hasDerivAt_cos t)
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by linarith [sin_ge_sub_cube ht]) x hx
  linarith

private lemma tfrp_sin_le (x : ℝ) (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := tfrp_aux (fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (fun t => by
      have := (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))).add
        (((hasDerivAt_id t).pow 5).div_const 120) |>.sub (hasDerivAt_sin t)
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by linarith [tfrp_cos_le t ht]) x hx
  linarith

private lemma tfrp_cos_ge (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := tfrp_aux (fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => -sin t + t - t ^ 3 / 6 + t ^ 5 / 120)
    (fun t => by
      have := (hasDerivAt_cos t).sub (((((hasDerivAt_id t).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id t).pow 4).div_const 24) |>.sub (((hasDerivAt_id t).pow 6).div_const 720))
      exact this.congr_deriv (by simp; ring))
    (by simp) (fun t ht => by linarith [tfrp_sin_le t ht]) x hx
  linarith

theorem tf_retCos2_poly (m : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) : 1 - m + m ^ 2 / 3 - m ^ 3 / 15 ≤ retCos2 m := by
  have hpi : (1 : ℝ) ≤ (π / 2) ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  unfold retCos2
  rw [if_pos (h1.trans hpi)]
  have hy := Real.sq_sqrt h0
  set y := Real.sqrt m with hydef
  have hy0 : 0 ≤ y := Real.sqrt_nonneg m
  have h2 := tfrp_cos_ge (2 * y) (by linarith)
  have hc : cos y ^ 2 = (1 + cos (2 * y)) / 2 := by
    rw [Real.cos_sq y]; ring_nf
  rw [hc]
  have e2 : (2 * y) ^ 2 = 4 * m := by rw [← hy]; ring
  have e4 : (2 * y) ^ 4 = 16 * m ^ 2 := by
    calc (2 * y) ^ 4 = ((2 * y) ^ 2) ^ 2 := by ring
      _ = _ := by rw [e2]; ring
  have e6 : (2 * y) ^ 6 = 64 * m ^ 3 := by
    calc (2 * y) ^ 6 = ((2 * y) ^ 2) ^ 3 := by ring
      _ = _ := by rw [e2]; ring
  rw [e2, e4, e6] at h2
  have : 0 ≤ m ^ 3 := by positivity
  nlinarith

end GwPaper.Ct
