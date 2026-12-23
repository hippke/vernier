-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Scalar facts for the rate and the tilted variance (package `XrScalar`)

Source: G1CLASS_S.md sect. 3 (a), (b); G1RC.md sect. 1 "Scalar fact".
`xrF u = u/(2(1-u)) + ½ ln(1-u)`, `xrG u = u²/(2(1-u)²)`.

* `xrF_nonneg`: `0 ≤ xrF u` for `u < 1`.
* `xrF_ge_sq`: `u²/4 ≤ xrF u` for `0 ≤ u < 1`.
* `xrG_le_four_xrF`: `xrG u ≤ 4 xrF u` for `u ≤ 1/2`. This REPLACES the inequality `g ≤ 4(f + f²)` on `(-∞, 1)` of
  G1CLASS_S sect. 3 (a) (only checked at sample points there): with the tilt cap `t ≤ 1/(4a₊)` only `u ≤ 1/2` occurs.

Proof plan (one-variable calculus, `monotoneOn_of_deriv_nonneg` / `antitoneOn_of_deriv_nonpos` on `Set.Iic 0` and
`Set.Icc 0 c`, convexity `convex_Iic`, `convex_Icc`; continuity from `Real.continuousOn_log` on `{x | x ≠ 0}` and
`1 - u > 0`; derivatives by `HasDerivAt` combinators `HasDerivAt.div`, `HasDerivAt.log`):
* `xrF' u = u/(2(1-u)²)` (`f(u) = u/(2(1-u)) + ½ log(1-u)`, derivative `1/(2(1-u)²) - 1/(2(1-u)) = u/(2(1-u)²)`).
  So `xrF` is antitone on `(-∞, 0]`, monotone on `[0, 1)`, `xrF 0 = 0`: `xrF_nonneg`.
* `h(u) = xrF u - u²/4` has `h' = u/(2(1-u)²) - u/2 = u (1 - (1-u)²)/(2(1-u)²) ≥ 0` on `[0,1)`, `h 0 = 0`.
* `k(u) = 4 xrF u - xrG u` has `k'(u) = u(1 - 2u)/(1-u)³` (`xrG' = u/(1-u)³`): `k' ≤ 0` on `(-∞, 0]`, `k' ≥ 0` on
  `[0, 1/2]`, `k 0 = 0`. For `u < 0` use antitone on `Iic 0`; for `0 ≤ u ≤ 1/2` monotone on `Icc 0 (1/2)`.
  (No alternative without derivatives: `nlinarith` cannot handle `log`.)
-/

namespace GwExponent.Algebra

/-- `xrF` vanishes at `0`. -/
private lemma xrF_zero : xrF 0 = 0 := by
  simp [xrF]

/-- `xrG` vanishes at `0`. -/
private lemma xrG_zero : xrG 0 = 0 := by
  simp [xrG]

/-- Derivative of `xrF` on `u < 1`: `xrF' u = u / (2 (1-u)²)`. -/
private lemma xrF_hasDerivAt {u : ℝ} (hu : u < 1) :
    HasDerivAt xrF (u / (2 * (1 - u) ^ 2)) u := by
  have h1 : (1 - u) ≠ 0 := (sub_pos.mpr hu).ne'
  have h2 : 2 * (1 - u) ≠ 0 := by positivity
  have hA : HasDerivAt (fun v : ℝ => v / (2 * (1 - v)))
      ((1 * (2 * (1 - u)) - u * (2 * (-1))) / (2 * (1 - u)) ^ 2) u :=
    (hasDerivAt_id' u).div (((hasDerivAt_id' u).const_sub 1).const_mul 2) h2
  have hB : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-1 / (1 - u)) u :=
    ((hasDerivAt_id' u).const_sub 1).log h1
  have hC := hA.add (hB.div_const 2)
  unfold xrF
  convert hC using 1
  field_simp
  ring

/-- Derivative of `xrG` on `u < 1`: `xrG' u = u / (1-u)³`. -/
private lemma xrG_hasDerivAt {u : ℝ} (hu : u < 1) :
    HasDerivAt xrG (u / (1 - u) ^ 3) u := by
  have h1 : (1 - u) ≠ 0 := (sub_pos.mpr hu).ne'
  have hc : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hd : HasDerivAt (fun v : ℝ => 2 * (1 - v) ^ 2) (2 * (2 * (1 - u) * (-1))) u := by
    have := (((hasDerivAt_id' u).const_sub 1).pow 2).const_mul 2
    convert this using 1
    norm_num
  have hd0 : 2 * (1 - u) ^ 2 ≠ 0 := by positivity
  have hC := hc.div hd hd0
  unfold xrG
  convert hC using 1
  field_simp
  ring

/-- Derivative of `k(u) = 4 xrF u - xrG u` on `u < 1`: `k' u = u (1 - 2u) / (1-u)³`. -/
private lemma xrK_hasDerivAt {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun v => 4 * xrF v - xrG v) (u * (1 - 2 * u) / (1 - u) ^ 3) u :=
  ((xrF_hasDerivAt hu).const_mul 4).sub (xrG_hasDerivAt hu) |>.congr_deriv (by
    have h1 : (1 - u) ≠ 0 := (sub_pos.mpr hu).ne'
    field_simp
    ring)

theorem xrF_nonneg {u : ℝ} (hu : u < 1) : 0 ≤ xrF u := by
  have hx : (0:ℝ) < 1 - u := by linarith
  have hx' : (1 - u) ≠ 0 := hx.ne'
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hdiv : u / (2 * (1 - u)) = ((1 - u)⁻¹ - 1) / 2 := by
    field_simp
    ring
  unfold xrF
  rw [hdiv]
  linarith

theorem xrF_ge_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : u ^ 2 / 4 ≤ xrF u := by
  -- `h(u) = xrF u - u²/4` is monotone on `[0, 1)` and vanishes at `0`
  have hd : ∀ v : ℝ, v < 1 → HasDerivAt (fun w => xrF w - w ^ 2 / 4)
      (v / (2 * (1 - v) ^ 2) - v / 2) v := by
    intro v hv
    have hp : HasDerivAt (fun w : ℝ => w ^ 2 / 4) (v / 2) v := by
      have := (hasDerivAt_pow 2 v).div_const 4
      convert this using 1
      norm_num
      ring
    exact (xrF_hasDerivAt hv).sub hp
  have hmono : MonotoneOn (fun w => xrF w - w ^ 2 / 4) (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro v hv
      exact (hd v hv.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro v hv
      exact (hd v hv.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro v hv
      rw [(hd v hv.2).deriv]
      have hv1 : (0:ℝ) < 1 - v := by linarith [hv.2]
      have key : v / (2 * (1 - v) ^ 2) - v / 2 = v ^ 2 * (2 - v) / (2 * (1 - v) ^ 2) := by
        field_simp
        ring
      rw [key]
      apply div_nonneg
      · have := hv.1
        have := hv.2
        nlinarith
      · positivity
  have h00 : xrF 0 - (0:ℝ) ^ 2 / 4 = 0 := by
    rw [xrF_zero]
    norm_num
  have := hmono ⟨le_refl 0, one_pos⟩ ⟨h0, h1⟩ h0
  dsimp only at this
  rw [h00] at this
  linarith

theorem xrG_le_four_xrF {u : ℝ} (hu : u ≤ 1 / 2) : xrG u ≤ 4 * xrF u := by
  -- `k(u) = 4 xrF u - xrG u` is antitone on `(-∞, 0]` and monotone on `[0, 1/2]`, with `k 0 = 0`
  have hk0 : (4 * xrF 0 - xrG 0) = 0 := by
    rw [xrF_zero, xrG_zero]
    norm_num
  rcases le_total u 0 with h | h
  · have hanti : AntitoneOn (fun w => 4 * xrF w - xrG w) (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · intro v hv
        exact (xrK_hasDerivAt (by linarith [Set.mem_Iic.mp hv])).continuousAt.continuousWithinAt
      · rw [interior_Iic]
        intro v hv
        exact (xrK_hasDerivAt (by linarith [Set.mem_Iio.mp hv])).differentiableAt.differentiableWithinAt
      · rw [interior_Iic]
        intro v hv
        have hv0 : v < 0 := Set.mem_Iio.mp hv
        rw [(xrK_hasDerivAt (by linarith)).deriv]
        have hv1 : (0:ℝ) < 1 - v := by linarith
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith
        · positivity
    have := hanti (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
    dsimp only at this
    linarith
  · have hmono : MonotoneOn (fun w => 4 * xrF w - xrG w) (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · intro v hv
        exact (xrK_hasDerivAt (by linarith [hv.2])).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro v hv
        exact (xrK_hasDerivAt (by linarith [hv.2])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro v hv
        rw [(xrK_hasDerivAt (by linarith [hv.2])).deriv]
        have hv1 : (0:ℝ) < 1 - v := by linarith [hv.2]
        apply div_nonneg
        · have := hv.1
          have := hv.2
          nlinarith
        · positivity
    have := hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.mpr ⟨h, hu⟩) h
    dsimp only at this
    linarith

end GwExponent.Algebra
