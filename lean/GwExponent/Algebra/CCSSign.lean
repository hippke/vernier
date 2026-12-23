-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Sign coherence of an even product (package `CCSSign`)

Pure real lemmas behind the lower bound of Thm A (CCSPREAD.md sect. 2).
Let `D` be even, `η ≥ 0`, `|y| ≤ 1` (not needed for (a)), and `|x_c - y| ≤ η` for all `c < D`.
* (a) `prod_ge_neg_two_eta`: `∏_{c<D} x_c ≥ -(2η)^D`.
* (b) `prod_ge_diag`: if `y = 1` and `η ≤ 1`, then `∏_{c<D} x_c ≥ (1-η)^D`.

Proof plan.
* (a) Case 1: all `x_c ≥ 0` (`Finset.prod_nonneg`) — then `∏ ≥ 0 ≥ -(2η)^D` (`pow_nonneg`).
  Case 2: all `x_c ≤ 0`: `∏ x_c = (-1)^D ∏ (-x_c) = ∏ (-x_c) ≥ 0` (`Finset.prod_neg`? use
  `∏ x_c = ∏ ((-1) * (-x_c)) = (-1)^D ∏ (-x_c)` via `Finset.prod_mul_distrib`, `Finset.prod_const`,
  `Finset.card_range`, `Even.neg_one_pow`).
  Case 3: there are `c1, c2 < D` with `x_c1 < 0 < x_c2` (push_neg on the two cases). Then
  `y ≤ x_c1 + η < η` and `y ≥ x_c2 - η > -η`, so `|y| < η` and `|x_c| ≤ |y| + η < 2η` for all `c`
  (`abs_sub_abs_le_abs_sub`, `abs_le`). Then `|∏ x_c| = ∏ |x_c| ≤ (2η)^D` (`Finset.abs_prod`,
  `Finset.prod_le_prod` with `abs_nonneg`, `Finset.prod_const`, `card_range`), and `neg_abs_le`.
* (b) `x_c ≥ 1 - η ≥ 0` (`abs_sub_le_iff`); `Finset.prod_le_prod` (nonneg factors `1 - η`) gives
  `(1-η)^D = ∏ (1-η) ≤ ∏ x_c` (`Finset.prod_const`, `card_range`).
-/

open Finset

namespace GwExponent.Algebra

theorem prod_ge_neg_two_eta {D : ℕ} (hD : Even D) {η y : ℝ} (x : ℕ → ℝ)
    (hx : ∀ c < D, |x c - y| ≤ η) :
    -(2 * η) ^ D ≤ ∏ c ∈ range D, x c := by
  have hpow : 0 ≤ (2 * η) ^ D := hD.pow_nonneg _
  by_cases h1 : ∀ c < D, 0 ≤ x c
  · -- Case 1: all factors nonnegative.
    have : 0 ≤ ∏ c ∈ range D, x c :=
      Finset.prod_nonneg (fun c hc => h1 c (mem_range.mp hc))
    linarith
  by_cases h2 : ∀ c < D, x c ≤ 0
  · -- Case 2: all factors nonpositive; an even number of sign flips makes the product nonnegative.
    have hprod : ∏ c ∈ range D, x c = ∏ c ∈ range D, ((-1 : ℝ) * (-x c)) := by
      simp
    have hnn : 0 ≤ ∏ c ∈ range D, (-x c) :=
      Finset.prod_nonneg (fun c hc => by linarith [h2 c (mem_range.mp hc)])
    have hsplit : ∏ c ∈ range D, ((-1 : ℝ) * (-x c))
        = (-1) ^ D * ∏ c ∈ range D, (-x c) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod, hsplit, hD.neg_one_pow, one_mul]
    linarith
  -- Case 3: there are factors of both signs, so y is within η of 0 and every |x c| ≤ 2η.
  push Not at h1 h2
  obtain ⟨c1, hc1, hneg⟩ := h1
  obtain ⟨c2, hc2, hpos⟩ := h2
  have hy1 : y < η := by
    have := (abs_le.mp (hx c1 hc1)).1
    linarith
  have hy2 : -η < y := by
    have := (abs_le.mp (hx c2 hc2)).2
    linarith
  have hybound : |y| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : ∀ c ∈ range D, |x c| ≤ 2 * η := by
    intro c hc
    have hc' : c < D := mem_range.mp hc
    have h := abs_le.mp (hx c hc')
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hybound, abs_le.mp hybound]
  have habs : |∏ c ∈ range D, x c| ≤ (2 * η) ^ D := by
    rw [Finset.abs_prod]
    calc ∏ c ∈ range D, |x c| ≤ ∏ c ∈ range D, (2 * η) :=
          Finset.prod_le_prod₀ (fun c _ => abs_nonneg _) hbound
      _ = (2 * η) ^ D := by rw [Finset.prod_const, Finset.card_range]
  linarith [neg_abs_le (∏ c ∈ range D, x c)]

theorem prod_ge_diag {D : ℕ} {η : ℝ} (hη1 : η ≤ 1) (x : ℕ → ℝ) (hx : ∀ c < D, |x c - 1| ≤ η) :
    (1 - η) ^ D ≤ ∏ c ∈ range D, x c := by
  have hnn : 0 ≤ 1 - η := by linarith
  have hlow : ∀ c ∈ range D, 1 - η ≤ x c := by
    intro c hc
    have := (abs_le.mp (hx c (mem_range.mp hc))).1
    linarith
  calc (1 - η) ^ D = ∏ c ∈ range D, (1 - η) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ c ∈ range D, x c := Finset.prod_le_prod₀ (fun _ _ => hnn) hlow

end GwExponent.Algebra
