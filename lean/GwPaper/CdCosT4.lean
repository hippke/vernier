-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CdCosT4: `cos u ≤ 1 - u²/2 + u⁴/24` (package; port of `GwU6.cos_le_taylor4`)

Source (proved): `GwU6.ReachGain` (an earlier formalisation, not in this repository), theorems
`sin_ge_sub_cube`, `nonneg_of_deriv_nonneg`, `cos_le_taylor4`. Copy them (as private lemmas) and adapt names.
Alternative: Mathlib `Real.cos_le_one_sub_mul_cos_sq`-type lemmas do not give the quartic; the chain
`sin u ≤ u ⇒ cos u ≥ 1 - u²/2 ⇒ sin u ≥ u - u³/6 ⇒ cos u ≤ 1 - u²/2 + u⁴/24` on `u ≥ 0` (monotonicity from the
sign of the derivative, `monotoneOn_of_deriv_nonneg`), then evenness of `cos`.
-/

namespace GwPaper.Cr

private theorem cd_sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun y => Real.sin y - y + y ^ 3 / 6
  have hd : ∀ y, HasDerivAt f (Real.cos y - 1 + y ^ 2 / 2) y := by
    intro y
    have h : HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6)
        (Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6) y :=
      ((Real.hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6)
    have e : Real.cos y - 1 + ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6 = Real.cos y - 1 + y ^ 2 / 2 := by
      norm_num; ring
    rw [e] at h
    exact h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f, Real.sin_zero] at h
  linarith

private theorem cd_nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (hpos : ∀ y, 0 ≤ y → 0 ≤ f' y) (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      exact hpos y (le_of_lt hy)
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rw [h0] at h
  exact h

theorem cd_cos_le_T4 (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have key : ∀ y, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    have hd : ∀ z, HasDerivAt (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
        (-z + z ^ 3 / 6 + Real.sin z) z := by
      intro z
      have h := ((((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)).add
        ((hasDerivAt_pow 4 z).div_const 24)).sub (Real.hasDerivAt_cos z))
      convert h using 1
      norm_num; ring
    have := cd_nonneg_of_deriv_nonneg hd (fun z hz => by linarith [cd_sin_ge_sub_cube hz]) (by simp) hy
    linarith
  rcases le_total 0 u with hx | hx
  · exact key u hx
  · have := key (-u) (by linarith)
    rw [Real.cos_neg] at this
    have e1 : (-u) ^ 2 = u ^ 2 := by ring
    have e2 : (-u) ^ 4 = u ^ 4 := by ring
    rw [e1, e2] at this; exact this

end GwPaper.Cr
