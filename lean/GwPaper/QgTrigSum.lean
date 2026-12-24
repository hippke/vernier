-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# A trigonometric sum (package `QgTrigSum`)

Statement. If `sin (2θ) ≠ 0` then for every `M`
`∑_{j<M} sin²((2j+1)θ) = M/2 - sin(4Mθ) / (4 sin(2θ))`.

Source: Boyer, Brassard, Høyer, Tapp (1998), Lemma 1 (`∑_{j<m} cos((2j+1)α) = sin(2mα) / (2 sin α)`), used in their
Lemma 2.

Proof plan.
1. `sin² x = (1 - cos(2x))/2` (`Real.sin_sq`, `Real.cos_sq`, or `Real.cos_two_mul`).
2. Telescoping with `α = 2θ`: `2 sin α · cos((2j+1)α) = sin((2j+2)α) - sin(2jα)` (`Real.two_mul_sin_mul_cos` or
   `Real.sin_add`/`Real.sin_sub` expanded), so `2 sin α ∑_{j<M} cos((2j+1)α) = sin(2Mα)` (`Finset.sum_range_sub`,
   induction on `M` with `Finset.sum_range_succ`).
3. Combine: `∑ sin² = M/2 - (1/2) sin(4Mθ)/(2 sin 2θ)`; `field_simp`, `ring_nf` (note `2·(2j+1)θ = (2j+1)·2θ`).
-/

namespace GwPaper.Qg

/-- Telescoping: `2 sin a ∑_{j<M} cos((2j+1)a) = sin(2Ma)`. -/
private theorem qg_trig_tele (a : ℝ) (M : ℕ) :
    2 * Real.sin a * ∑ j ∈ Finset.range M, Real.cos ((2 * (j : ℝ) + 1) * a) =
      Real.sin (2 * (M : ℝ) * a) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : (2 * ((n + 1 : ℕ) : ℝ)) * a = (2 * (n : ℝ) + 1) * a + a := by push_cast; ring
    have h2 : 2 * (n : ℝ) * a = (2 * (n : ℝ) + 1) * a - a := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

theorem sum_sin_sq_odd (θ : ℝ) (hθ : Real.sin (2 * θ) ≠ 0) (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 =
      M / 2 - Real.sin (4 * M * θ) / (4 * Real.sin (2 * θ)) := by
  have key : ∀ j : ℕ, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      1 / 2 - Real.cos ((2 * (j : ℝ) + 1) * (2 * θ)) / 2 := by
    intro j
    have h : (2 * (j : ℝ) + 1) * (2 * θ) = 2 * ((2 * (j : ℝ) + 1) * θ) := by ring
    rw [h, Real.cos_two_mul]
    linear_combination Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * θ)
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  have hS : ∑ j ∈ Finset.range M, Real.cos ((2 * (j : ℝ) + 1) * (2 * θ)) =
      Real.sin (4 * M * θ) / (2 * Real.sin (2 * θ)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hθ)]
    have t := qg_trig_tele (2 * θ) M
    rw [show 2 * (M : ℝ) * (2 * θ) = 4 * M * θ by ring] at t
    linarith [t]
  rw [hS]
  field_simp
  ring

end GwPaper.Qg
