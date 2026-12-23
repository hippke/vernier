-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs
import GwExponent.Algebra.PipeTV

/-!
# Truncating a test at a budget (package `YlTwoDec`)

Source: the replacement, in this part, of STREAMING.md (1) in its expected-communication form ("Expected bits dominate
conditional entropy") by the worst-case form `log |T|` of `Streaming.weak_block`: the transcript is cut after a
budget of `C` messages; the test `f` is sandwiched between `A` = "accepted within the budget" and `A + B`,
`B` = "time-out".

Statement (`yl_two_dec`). For `|μ θ j| ≤ 1`, `A ≤ f ≤ A + B` pointwise:
`gap(f) ≤ gap(A) + gap(B) + E₀ B`, where `gap(g) = mixExpect μ g - expect nullLaw g`.

Proof plan. `prodLaw_isProb` (PipeTV) gives `prodLaw (μ θ) x ≥ 0`, and `nullLaw = prodLaw 0` (`|0| ≤ 1`).
`expect P f ≤ expect P A + expect P B` (`expect`, `Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`, `mul_add`,
`Finset.sum_add_distrib`); average over `θ` (`mixExpect`, `div_le_div_of_nonneg_right`, `Nat.cast_nonneg`; if
`card Θ = 0` both sides are `0 / 0 = 0`, `div_zero`), and `expect nullLaw A ≤ expect nullLaw f`; `linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Monotonicity of `expect` in the test function for a nonnegative weight `P`. -/
private lemma yl_expect_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (P f g : (ι → Bool) → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hfg : ∀ x, f x ≤ g x) : GwExponent.Streaming.expect P f ≤ GwExponent.Streaming.expect P g := by
  unfold GwExponent.Streaming.expect
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hP x))

/-- Subadditivity of `expect` for a nonnegative weight `P` and a sandwich `f ≤ A + B`. -/
private lemma yl_expect_le_add {ι : Type*} [Fintype ι] [DecidableEq ι] (P f A B : (ι → Bool) → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hB : ∀ x, f x ≤ A x + B x) : GwExponent.Streaming.expect P f ≤ GwExponent.Streaming.expect P A + GwExponent.Streaming.expect P B := by
  unfold GwExponent.Streaming.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ => ?_)
  exact (mul_le_mul_of_nonneg_left (hB x) (hP x)).trans (le_of_eq (mul_add _ _ _ ))

theorem yl_two_dec {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] (μ : Θ → ι → ℝ)
    (hμ : ∀ θ j, |μ θ j| ≤ 1) (f A B : (ι → Bool) → ℝ) (hA : ∀ x, A x ≤ f x) (hB : ∀ x, f x ≤ A x + B x) :
    mixExpect μ f - expect nullLaw f ≤
      (mixExpect μ A - expect nullLaw A) + (mixExpect μ B - expect nullLaw B) + expect nullLaw B := by
  -- the fair law and each mixture component are nonnegative (`prodLaw_isProb`)
  have hnull : ∀ x, 0 ≤ nullLaw x := fun x => (nullLaw_isProb (ι := ι)).1 x
  have hcomp : ∀ θ x, 0 ≤ prodLaw (μ θ) x := fun θ x => (prodLaw_isProb (μ θ) (hμ θ)).1 x
  -- pointwise under each component: `E_θ f ≤ E_θ A + E_θ B`
  have hsub : ∀ θ, expect (prodLaw (μ θ)) f ≤ expect (prodLaw (μ θ)) A + expect (prodLaw (μ θ)) B :=
    fun θ => yl_expect_le_add _ _ _ _ (hcomp θ) hB
  -- under the fair law the lower sandwich gives `E₀ A ≤ E₀ f`
  have hnull0 : expect nullLaw A ≤ expect nullLaw f := yl_expect_mono _ _ _ hnull hA
  -- average over the labels
  have hmix : mixExpect μ f ≤ mixExpect μ A + mixExpect μ B := by
    unfold mixExpect
    rw [← add_div, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun θ _ => hsub θ)) (Nat.cast_nonneg _)
  linarith

end GwExponent.Algebra
