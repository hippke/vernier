-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Jac

/-!
# Box8 (part C): lower bound for the Jacobian on the ordered region

Difficulty: easy.

Statement: on `ordReg ρ η` (`x0 + η ≤ x2`, `x2 + η ≤ x1`, `x0 + ρ ≤ x1`), `ρ, η ≥ 0`:
`3 ρ² η ≤ |det DG3(x)|`.

Plan: `G3deriv_det`, `abs_mul`, `|esgn b| = 1` (`abs_esgn`: `cases b <;> simp [esgn]`). With
`a = x2 - x0 ≥ η`, `b = x1 - x2 ≥ η`, `a + b = x1 - x0 ≥ ρ`: `|(x0-x1)(x0-x2)(x1-x2)| = (a+b) a b`
and `a b ≥ η · max(a, b) ≥ η (a+b)/2 ≥ η ρ/2` (case `a ≤ b` or `b ≤ a`, `nlinarith`/`mul_le_mul`),
so `6 (a+b) a b ≥ 6 ρ · η ρ / 2 = 3 ρ² η`.
-/

namespace GwExponent.Algebra

/-- `|esgn b| = 1` for every sign `b`. -/
theorem abs_esgn (b : Bool) : |esgn b| = 1 := by
  cases b <;> simp [esgn]

/-- The absolute Jacobian determinant on the ordered region is `6 (a+b) a b` with
`a = x2 - x0`, `b = x1 - x2`, `a + b = x1 - x0`. -/
private theorem abs_det_eq (ε : Fin 3 → Bool) (x : Fin 3 → ℝ) :
    |(G3deriv ε x).det| = 6 * |x 0 - x 1| * |x 0 - x 2| * |x 1 - x 2| := by
  rw [G3deriv_det]
  simp only [abs_mul, abs_neg, abs_esgn]
  norm_num
  ring

theorem jac_lower {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (ε : Fin 3 → Bool) (x : Fin 3 → ℝ)
    (hx : ordReg ρ η x) : 3 * ρ ^ 2 * η ≤ |(G3deriv ε x).det| := by
  obtain ⟨h02, h21, h01⟩ := hx
  rw [abs_det_eq]
  -- `a = x2 - x0`, `b = x1 - x2`, both at least `η`, with `a + b ≥ ρ`.
  set a := x 2 - x 0 with ha_def
  set b := x 1 - x 2 with hb_def
  have ha : η ≤ a := by linarith
  have hb : η ≤ b := by linarith
  have hab : ρ ≤ a + b := by linarith
  have hsum : |x 0 - x 1| = a + b := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hA : |x 0 - x 2| = a := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hB : |x 1 - x 2| = b := by
    rw [abs_of_nonneg (by linarith)]
  rw [hsum, hA, hB]
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  -- `a b ≥ η ρ / 2`: `a b ≥ η b` and `a b ≥ η a`, and `max a b ≥ (a+b)/2 ≥ ρ/2`.
  have hprod : η * ρ / 2 ≤ a * b := by
    rcases le_total a b with h | h
    · have h1 : η * (ρ / 2) ≤ η * b := mul_le_mul_of_nonneg_left (by linarith) hη
      have h2 : η * b ≤ a * b := mul_le_mul_of_nonneg_right ha hb0
      linarith [show η * ρ / 2 = η * (ρ / 2) by ring]
    · have h1 : η * (ρ / 2) ≤ η * a := mul_le_mul_of_nonneg_left (by linarith) hη
      have h2 : η * a ≤ a * b := by nlinarith
      linarith [show η * ρ / 2 = η * (ρ / 2) by ring]
  have hmul : ρ * (η * ρ / 2) ≤ (a + b) * (a * b) :=
    mul_le_mul hab hprod (by positivity) (by linarith)
  nlinarith [hmul]

end GwExponent.Algebra
