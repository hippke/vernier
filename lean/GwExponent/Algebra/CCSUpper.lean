-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Upper bound for a product close to a power (package `CCSUpper`)

Pure real lemma behind the upper bound of Thm A (CCSPREAD.md sect. 2). Let `16 ≤ D`, `0 ≤ η`, `|y| ≤ 1`,
`|x_c - y| ≤ η` for all `c < D`. Then

  `|∏_{c<D} x_c| ≤ e · y^16 + ((D+1) η)^D`.

Proof plan.
* `|∏ x_c| = ∏ |x_c| ≤ (|y| + η)^D` (`Finset.abs_prod`, `Finset.prod_le_prod`, `|x_c| ≤ |y| + |x_c - y|`,
  `Finset.prod_const`, `card_range`).
* Case `D η ≤ |y|`: `|y| + η ≤ |y| (1 + 1/D)` (`D > 0`), so `(|y|+η)^D ≤ |y|^D (1+1/D)^D` (`pow_le_pow_left`,
  `mul_pow`); `(1 + 1/D)^D ≤ exp(1/D)^D = exp 1` (`Real.add_one_le_exp`, `← Real.exp_nat_mul`, `D · (1/D) = 1`);
  `|y|^D ≤ |y|^16 = y^16` (`pow_le_pow_of_le_one` with `|y| ≤ 1`, `16 ≤ D`; `pow_abs`, `Even.pow_abs`).
  Add the nonnegative second term (`pow_nonneg`).
* Case `|y| < D η`: `|y| + η < (D+1) η`, so `(|y|+η)^D ≤ ((D+1)η)^D` (`pow_le_pow_left`); add `e y^16 ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

/-- Each factor is at most `|y| + η` in absolute value. -/
private lemma abs_x_le {η y : ℝ} {x : ℝ} (h : |x - y| ≤ η) : |x| ≤ |y| + η := by
  have h1 : |x| ≤ |y| + |x - y| := by
    calc |x| = |y + (x - y)| := by ring_nf
      _ ≤ |y| + |x - y| := abs_add_le _ _
  linarith

/-- The absolute value of the product is at most `(|y| + η)^D`. -/
private lemma abs_prod_le_pow {D : ℕ} {η y : ℝ} (x : ℕ → ℝ) (hx : ∀ c < D, |x c - y| ≤ η) :
    |∏ c ∈ range D, x c| ≤ (|y| + η) ^ D := by
  rw [Finset.abs_prod]
  calc ∏ c ∈ range D, |x c| ≤ ∏ c ∈ range D, (|y| + η) :=
        Finset.prod_le_prod₀ (fun c _ => abs_nonneg _)
          (fun c hc => abs_x_le (hx c (Finset.mem_range.mp hc)))
    _ = (|y| + η) ^ D := by rw [Finset.prod_const, Finset.card_range]

/-- `(1 + 1/D)^D ≤ e` for `D > 0`. -/
private lemma one_add_inv_pow_le_exp {D : ℕ} (hD : 0 < D) :
    (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : 1 + 1 / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := by
    have := Real.add_one_le_exp (1 / (D : ℝ))
    linarith
  calc (1 + 1 / (D : ℝ)) ^ D ≤ (Real.exp (1 / (D : ℝ))) ^ D :=
        pow_le_pow_left₀ (by positivity) h1 D
    _ = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp

theorem prod_abs_le_frame {D : ℕ} (hD : 16 ≤ D) {η y : ℝ} (hη : 0 ≤ η) (hy : |y| ≤ 1) (x : ℕ → ℝ)
    (hx : ∀ c < D, |x c - y| ≤ η) :
    |∏ c ∈ range D, x c| ≤ Real.exp 1 * y ^ 16 + (((D : ℝ) + 1) * η) ^ D := by
  have hA0 : 0 ≤ |y| := abs_nonneg y
  have hD0 : 0 < D := by omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hy16 : 0 ≤ Real.exp 1 * y ^ 16 := by
    have : 0 ≤ y ^ 16 := (Even.pow_nonneg (by decide) y)
    exact mul_nonneg (Real.exp_pos 1).le this
  have hprod := abs_prod_le_pow (D := D) x hx
  have hsecond : 0 ≤ (((D : ℝ) + 1) * η) ^ D :=
    pow_nonneg (mul_nonneg (by positivity) hη) D
  rcases le_or_gt ((D : ℝ) * η) |y| with h | h
  · -- Case D η ≤ |y|: the main term dominates.
    have hη_le : η ≤ |y| / D := by
      rw [le_div_iff₀ hDr]
      linarith
    have h1 : |y| + η ≤ |y| * (1 + 1 / (D : ℝ)) := by
      have : |y| * (1 + 1 / (D : ℝ)) = |y| + |y| / D := by ring
      linarith
    have h2 : (|y| + η) ^ D ≤ (|y| * (1 + 1 / (D : ℝ))) ^ D :=
      pow_le_pow_left₀ (by linarith) h1 D
    have h3 : (|y| * (1 + 1 / (D : ℝ))) ^ D = |y| ^ D * (1 + 1 / (D : ℝ)) ^ D := mul_pow _ _ _
    have h4 : |y| ^ D ≤ |y| ^ 16 := pow_le_pow_of_le_one hA0 hy (by omega)
    have h5 : |y| ^ 16 = y ^ 16 := (Even.pow_abs (by decide) y)
    have h6 : |y| ^ D * (1 + 1 / (D : ℝ)) ^ D ≤ Real.exp 1 * y ^ 16 := by
      rw [← h5]
      have hpos : 0 ≤ (1 + 1 / (D : ℝ)) ^ D := by positivity
      calc |y| ^ D * (1 + 1 / (D : ℝ)) ^ D ≤ |y| ^ 16 * (1 + 1 / (D : ℝ)) ^ D :=
            mul_le_mul_of_nonneg_right h4 hpos
        _ ≤ |y| ^ 16 * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (one_add_inv_pow_le_exp hD0) (pow_nonneg hA0 16)
        _ = Real.exp 1 * |y| ^ 16 := mul_comm _ _
    linarith
  · -- Case |y| < D η: every factor is at most (D+1) η.
    have h1 : |y| + η ≤ ((D : ℝ) + 1) * η := by nlinarith
    have h2 : (|y| + η) ^ D ≤ (((D : ℝ) + 1) * η) ^ D :=
      pow_le_pow_left₀ (by linarith) h1 D
    linarith

end GwExponent.Algebra
