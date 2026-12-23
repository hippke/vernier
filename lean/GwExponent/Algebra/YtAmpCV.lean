-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtPhiInt

/-!
# Part Yt, package `YtAmpCV`: change of variables in the chirp pairing

Source: THEOREM.md sect. 2.

Statement. `ytAmp_eq`: `a(λ) = ∫ √B w(B(t - τ)) e(λ·p(t)) dt = B^{-1/2} ∫ w(s) e(λ·p(τ + s/B)) ds` (`B > 0`).

Plan. Unfold `ytAmp`, `ytPhi`; pull `√B` out (`integral_const_mul`).
Translation: `integral_sub_right_eq_self`/`integral_add_right_eq_self` with `t = x + τ`:
`∫ t, w(B(t - τ)) e(p(t)) = ∫ x, w(B x) e(p(x + τ))` (apply `integral_add_right_eq_self (fun t => ...) τ`
to the function `x ↦ w (B * x) * e(λ·p(x + τ))` and simplify `(t + τ) - τ`... choose the direction that matches).
Scaling: `Measure.integral_comp_mul_left (g := fun y => w y * e(λ·p(τ + y / B))) B`:
`∫ x, g (B * x) = |B⁻¹| • ∫ y, g y`; here `g (B x) = w(B x) e(p(τ + x))` needs `B * x / B = x`
(`mul_div_cancel_left₀`, `hB.ne'`) and `add_comm`.
Constants: `√B * B⁻¹ = (√B)⁻¹` in `ℂ` (`Real.sqrt_eq_iff`, `Real.mul_self_sqrt`, `field_simp` with
`Real.sqrt_pos.2 hB`, then `push_cast`). `Complex.real_smul` for the `•`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem ytAmp_eq {B : ℝ} (hB : 0 < B) (τ : ℝ) (lam : ℝ × ℝ × ℝ) :
    ytAmp B τ lam = ((Real.sqrt B : ℂ))⁻¹ * ∫ s : ℝ, ytW s * ytPhase lam (τ + s / B) := by
  set g : ℝ → ℂ := fun y => ytW y * ytPhase lam (τ + y / B) with hg
  have h1 : ∀ t : ℝ, ytPhi B τ t * ytPhase lam t = (Real.sqrt B : ℂ) * g (B * (t - τ)) := by
    intro t
    simp only [ytPhi, hg]
    have : τ + B * (t - τ) / B = t := by field_simp [hB.ne']; ring
    rw [this, mul_assoc]
  have h2 : ∫ t : ℝ, g (B * (t - τ)) = ∫ x : ℝ, g (B * x) :=
    integral_sub_right_eq_self (fun x : ℝ => g (B * x)) τ
  have h3 : ∫ x : ℝ, g (B * x) = |B⁻¹| • ∫ y : ℝ, g y :=
    Measure.integral_comp_mul_left g B
  have hs : (Real.sqrt B : ℝ) ≠ 0 := (Real.sqrt_pos.2 hB).ne'
  have hsq : (Real.sqrt B : ℂ) * (Real.sqrt B : ℂ) = (B : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hB.le
  have hs' : (Real.sqrt B : ℂ) ≠ 0 := by exact_mod_cast hs
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold ytAmp
  simp_rw [h1]
  rw [integral_const_mul, h2, h3, abs_of_pos (inv_pos.2 hB), Complex.real_smul]
  push_cast
  field_simp
  rw [← hsq]
  ring

end GwExponent.Algebra
