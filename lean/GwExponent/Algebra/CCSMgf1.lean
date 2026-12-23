-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# One-coordinate exponential moment of a colour indicator (package `CCSMgf1`)

For `D ≥ 1`, a colour `c : Fin D`, `|g| ≤ B` and `|λ| D B ≤ 1`:

  `∑_{k : Fin D} exp(λ (D [k = c] - 1) g) ≤ D · exp(λ² D B²)`.

(Uniform colour `k`: the variable `Y = (D [k = c] - 1) g` has mean `0` and second moment `(D-1) g² ≤ D B²`.)
Source: replaces the Hoeffding step of CCSPREAD Prop 3.2 (deviation, see the design report).

Proof plan.
* Put `x_k = λ (D [k = c] - 1) g`. `|x_k| ≤ |λ| (D-1) |g| ≤ |λ| D B ≤ 1` (`abs_mul`, the factor
  `|D [k=c] - 1| ≤ D - 1 ≤ D`: `split_ifs`, `D ≥ 1`).
* `Real.abs_exp_sub_one_sub_id_le` (`|x| ≤ 1 → |exp x - 1 - x| ≤ x²`) gives `exp x_k ≤ 1 + x_k + x_k²`.
* `∑_k x_k = 0`: `Finset.sum_ite_eq'`-style: `∑_k [k = c] = 1` (`Finset.sum_ite_eq'`, `mem_univ`), `card (Fin D) = D`;
  `λ g (D · 1 - D) = 0` (`Finset.mul_sum`, `Finset.sum_sub_distrib`, `Finset.sum_const`, `Fintype.card_fin`).
* `∑_k x_k² = λ² g² ((D-1)² + (D-1)) = λ² g² D (D-1) ≤ λ² D² B²`: split the sum at `c`
  (`Finset.sum_eq_add_sum_diff_singleton` / `Fintype.sum_eq_add_sum_compl`), `g² ≤ B²` (`sq_le_sq'`, `abs_le`).
* `∑ exp ≤ D + λ² D² B² = D (1 + λ² D B²) ≤ D exp(λ² D B²)` (`Real.add_one_le_exp`, `D > 0`).
-/

open Finset

namespace GwExponent.Algebra

/-- The colour factor `D a - 1` for an indicator `a ∈ {0, 1}` has absolute value at most `D` when `D ≥ 1`. -/
private lemma abs_colour_sub_one_le {D : ℝ} (hD : 1 ≤ D) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    |D * a - 1| ≤ D := by
  rcases ha with rfl | rfl
  · rw [show D * 0 - 1 = -1 by ring, abs_neg, abs_one]
    exact hD
  · rw [abs_le]
    constructor <;> linarith

/-- For an indicator `a ∈ {0, 1}`: `(D a - 1)² = (D² - 2D) a + 1`. -/
private lemma colour_sq_eq {D : ℝ} {a : ℝ} (ha : a = 0 ∨ a = 1) :
    (D * a - 1) ^ 2 = (D ^ 2 - 2 * D) * a + 1 := by
  rcases ha with rfl | rfl <;> ring

/-- Pointwise bound for one colour: `exp x ≤ 1 + x + x²` for `|x| ≤ 1`, with `x = s (D a - 1) g` written as an
affine function of the indicator `a`. -/
private lemma exp_colour_le {D : ℝ} (hD : 1 ≤ D) {a g B s : ℝ} (ha : a = 0 ∨ a = 1) (hg : |g| ≤ B)
    (hs : |s| * D * B ≤ 1) :
    Real.exp (s * ((D * a - 1) * g)) ≤
      (1 - s * g + s ^ 2 * g ^ 2) + (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) * a := by
  have hD0 : 0 ≤ D := by linarith
  have hx : |s * ((D * a - 1) * g)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have h1 : |D * a - 1| * |g| ≤ D * B :=
      mul_le_mul (abs_colour_sub_one_le hD ha) hg (abs_nonneg g) hD0
    calc |s| * (|D * a - 1| * |g|) ≤ |s| * (D * B) := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
      _ = |s| * D * B := by ring
      _ ≤ 1 := hs
  have hexp := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le hx)
  have hsq : (s * ((D * a - 1) * g)) ^ 2 = s ^ 2 * g ^ 2 * ((D ^ 2 - 2 * D) * a + 1) := by
    rw [mul_pow, mul_pow, colour_sq_eq ha]
    ring
  have hlin : s * ((D * a - 1) * g) = s * g * D * a - s * g := by ring
  have hrhs : (1 - s * g + s ^ 2 * g ^ 2) + (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) * a =
      1 + (s * g * D * a - s * g) + (s ^ 2 * g ^ 2 * ((D ^ 2 - 2 * D) * a + 1)) := by
    ring
  rw [hrhs, hlin]
  rw [hsq, hlin] at hexp
  linarith

theorem mgf_one {D : ℕ} (hD : 0 < D) (c : Fin D) {g B s : ℝ} (hg : |g| ≤ B) (hs : |s| * D * B ≤ 1) :
    ∑ k : Fin D, Real.exp (s * (((D : ℝ) * (if k = c then 1 else 0) - 1) * g)) ≤
      D * Real.exp (s ^ 2 * D * B ^ 2) := by
  have hD1 : (1 : ℝ) ≤ D := by
    have : (1 : ℕ) ≤ D := hD
    exact_mod_cast this
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hB : 0 ≤ B := le_trans (abs_nonneg g) hg
  -- indicator of `k = c`
  have hind : ∀ k : Fin D, (if k = c then (1 : ℝ) else 0) = 0 ∨ (if k = c then (1 : ℝ) else 0) = 1 := by
    intro k
    split_ifs <;> simp
  -- sum of the affine bounds
  have hsum : ∑ k : Fin D, ((1 - s * g + s ^ 2 * g ^ 2) +
      (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) * (if k = c then (1 : ℝ) else 0)) =
      D * (1 - s * g + s ^ 2 * g ^ 2) + (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
    ring
  calc ∑ k : Fin D, Real.exp (s * (((D : ℝ) * (if k = c then 1 else 0) - 1) * g))
      ≤ ∑ k : Fin D, ((1 - s * g + s ^ 2 * g ^ 2) +
          (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) * (if k = c then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun k _ => exp_colour_le hD1 (hind k) hg hs
    _ = D * (1 - s * g + s ^ 2 * g ^ 2) + (s * g * D + s ^ 2 * g ^ 2 * (D ^ 2 - 2 * D)) := hsum
    _ = D + s ^ 2 * g ^ 2 * (D ^ 2 - D) := by ring
    _ ≤ D + s ^ 2 * B ^ 2 * D ^ 2 := by
        have hg2 : g ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg g, sq_abs g]
        have hDD : (0 : ℝ) ≤ (D : ℝ) ^ 2 - D := by nlinarith
        have h1 : s ^ 2 * g ^ 2 * (D ^ 2 - D) ≤ s ^ 2 * B ^ 2 * (D ^ 2 - D) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 (sq_nonneg s)) hDD
        have h2 : s ^ 2 * B ^ 2 * (D ^ 2 - D) ≤ s ^ 2 * B ^ 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ ≤ D * Real.exp (s ^ 2 * D * B ^ 2) := by
        have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s ^ 2 * D * B ^ 2)) hD0
        nlinarith [h3]

end GwExponent.Algebra
