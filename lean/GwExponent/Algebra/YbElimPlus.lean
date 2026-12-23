-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: equal signs, power sums determine an ordered triple (`YbElimPlus`)

Mathematics. If `x₀ < x₂ < x₁` and `y₀ < y₂ < y₁` have the same first three power sums, then `x = y`.
Source: EXTENSION.md sect. B1 ("number of nonsingular preimages"), corrected by the Ye architect: the triple map is
injective on an ordered piece; for three equal signs this is Newton/Vieta.

Proof plan (pure real algebra, about 60 lines).
1. `he2 : x₀x₁ + x₀x₂ + x₁x₂ = y₀y₁ + y₀y₂ + y₁y₂`: from `h1` squared (`have := congrArg (·^2) h1`) and `h2`,
   `nlinarith`/`linear_combination (1/2) * (h1sq) - (1/2) * h2` after `ring_nf`.
2. `he3 : x₀x₁x₂ = y₀y₁y₂`: `6 e₃ = p₁³ - 3 p₁ p₂ + 2 p₃`; `linear_combination` of `h1`, `h2`, `h3`, `he2` (find the
   coefficients with `e₃ = (p₁³ - 3p₁p₂ + 2p₃)/6`).
3. `yb_cubic_eq`: for every `z`, `(z - x₀)(z - x₁)(z - x₂) = (z - y₀)(z - y₁)(z - y₂)`:
   `linear_combination (-z^2) * h1 + z * he2 - he3`.
4. At `z = y₀`: `(y₀ - x₀)(y₀ - x₁)(y₀ - x₂) = 0`. If `y₀ < x₀` all three factors are negative (`x₀ < x₂ < x₁`), so the
   product is negative (`mul_neg_of_neg_of_neg`, `mul_neg_of_pos_of_neg`): contradiction; hence `x₀ ≤ y₀`.
   Symmetrically (`z = x₀`, roles swapped) `y₀ ≤ x₀`. Same at the maxima (`z = y₁`, `z = x₁`: all factors positive).
5. `x₂ = y₂` from `h1` by `linarith`.
-/

namespace GwExponent.Algebra

/-- The monic cubics with the same first three power sums coincide. -/
theorem yb_cubic_eq {x0 x1 x2 y0 y1 y2 : ℝ}
    (h1 : x0 + x1 + x2 = y0 + y1 + y2) (h2 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = y0 ^ 2 + y1 ^ 2 + y2 ^ 2)
    (h3 : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 = y0 ^ 3 + y1 ^ 3 + y2 ^ 3) (z : ℝ) :
    (z - x0) * (z - x1) * (z - x2) = (z - y0) * (z - y1) * (z - y2) := by
  have he2 : x0 * x1 + x0 * x2 + x1 * x2 = y0 * y1 + y0 * y2 + y1 * y2 := by
    linear_combination ((x0 + x1 + x2) + (y0 + y1 + y2)) / 2 * h1 - (1 / 2 : ℝ) * h2
  have he3 : x0 * x1 * x2 = y0 * y1 * y2 := by
    linear_combination (1 / 6 : ℝ) * ((x0 + x1 + x2) ^ 2 + (x0 + x1 + x2) * (y0 + y1 + y2) + (y0 + y1 + y2) ^ 2
      - 3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)) * h1 - (1 / 2 : ℝ) * (x0 + x1 + x2) * h2 + (1 / 3 : ℝ) * h3
  linear_combination (-z ^ 2) * h1 + z * he2 - he3

/-- Equal signs: an ordered triple is determined by its first three power sums. -/
theorem yb_elim_plus {x0 x1 x2 y0 y1 y2 : ℝ} (hx02 : x0 < x2) (hx21 : x2 < x1) (hy02 : y0 < y2)
    (hy21 : y2 < y1)
    (h1 : x0 + x1 + x2 = y0 + y1 + y2) (h2 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = y0 ^ 2 + y1 ^ 2 + y2 ^ 2)
    (h3 : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 = y0 ^ 3 + y1 ^ 3 + y2 ^ 3) :
    x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by
  -- minimum: at z = y0 and z = x0 the cubic identity forces the sign-pattern contradiction
  have hA : x0 ≤ y0 := by
    by_contra hlt
    rw [not_le] at hlt
    have h := yb_cubic_eq h1 h2 h3 y0
    have h0 : (y0 - x0) * (y0 - x1) * (y0 - x2) = 0 := by linear_combination h
    have a : y0 - x0 < 0 := by linarith
    have b : y0 - x1 < 0 := by linarith
    have c : y0 - x2 < 0 := by linarith
    have hneg : (y0 - x0) * (y0 - x1) * (y0 - x2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a b) c
    linarith
  have hB : y0 ≤ x0 := by
    by_contra hlt
    rw [not_le] at hlt
    have h := yb_cubic_eq h1 h2 h3 x0
    have h0 : (x0 - y0) * (x0 - y1) * (x0 - y2) = 0 := by linear_combination -h
    have a : x0 - y0 < 0 := by linarith
    have b : x0 - y1 < 0 := by linarith
    have c : x0 - y2 < 0 := by linarith
    have hneg : (x0 - y0) * (x0 - y1) * (x0 - y2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a b) c
    linarith
  -- maximum: at z = y1 and z = x1 all factors have the same sign
  have hC : y1 ≤ x1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h := yb_cubic_eq h1 h2 h3 y1
    have h0 : (y1 - x0) * (y1 - x1) * (y1 - x2) = 0 := by linear_combination h
    have a : 0 < y1 - x0 := by linarith
    have b : 0 < y1 - x1 := by linarith
    have c : 0 < y1 - x2 := by linarith
    have hpos : 0 < (y1 - x0) * (y1 - x1) * (y1 - x2) := mul_pos (mul_pos a b) c
    linarith
  have hD : x1 ≤ y1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h := yb_cubic_eq h1 h2 h3 x1
    have h0 : (x1 - y0) * (x1 - y1) * (x1 - y2) = 0 := by linear_combination -h
    have a : 0 < x1 - y0 := by linarith
    have b : 0 < x1 - y1 := by linarith
    have c : 0 < x1 - y2 := by linarith
    have hpos : 0 < (x1 - y0) * (x1 - y1) * (x1 - y2) := mul_pos (mul_pos a b) c
    linarith
  have hx0 : x0 = y0 := le_antisymm hA hB
  have hx1 : x1 = y1 := le_antisymm hD hC
  have hx2 : x2 = y2 := by linarith
  exact ⟨hx0, hx1, hx2⟩

end GwExponent.Algebra
