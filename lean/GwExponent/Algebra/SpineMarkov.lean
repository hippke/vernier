-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# Markov's inequality in counting form (package `SpineMarkov`)

`#{θ : τ < X θ} ≤ |Θ| · E_θ X / τ` for `X ≥ 0`, `τ > 0`; and the union bound for `Finset.biUnion`.
Source: MLS Lemma 4.1 (i) ("Markov and a union bound").

Proof plan. `markov_card`: `card Θ * eθ X = ∑ X` (if `card Θ = 0` both sides are `0`; `eθ`, `mul_div_cancel₀`);
`τ · card(filter) = ∑_{filter} τ ≤ ∑_{filter} X ≤ ∑ X` (`Finset.card_eq_sum_ones`, `Finset.sum_le_sum`,
`Finset.sum_le_sum_of_subset_of_nonneg`); divide (`le_div_iff₀`). `card_biUnion_le_real`: `Finset.card_biUnion_le`,
cast to `ℝ` (`Nat.cast_sum`), `Finset.sum_le_sum`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ]

/-- The average over `Θ` times the cardinality of `Θ` is the total sum (also when `Θ` is empty). -/
private lemma card_mul_eθ (X : Θ → ℝ) : (Fintype.card Θ : ℝ) * eθ X = ∑ θ, X θ := by
  unfold eθ
  by_cases h : (Fintype.card Θ : ℝ) = 0
  · have h0 : Fintype.card Θ = 0 := by exact_mod_cast h
    have hempty : IsEmpty Θ := Fintype.card_eq_zero_iff.mp h0
    simp
  · exact mul_div_cancel₀ _ h

/-- Markov's inequality in counting form: `#{θ : τ < X θ} ≤ |Θ| · E_θ X / τ` for `X ≥ 0`, `τ > 0`. -/
theorem markov_card (X : Θ → ℝ) (hX : ∀ θ, 0 ≤ X θ) {τ : ℝ} (hτ : 0 < τ) :
    ((univ.filter (fun θ => τ < X θ)).card : ℝ) ≤ Fintype.card Θ * eθ X / τ := by
  have h1 : ((univ.filter (fun θ => τ < X θ)).card : ℝ) * τ ≤ ∑ θ, X θ := by
    calc ((univ.filter (fun θ => τ < X θ)).card : ℝ) * τ
        = ∑ _θ ∈ univ.filter (fun θ => τ < X θ), τ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ θ ∈ univ.filter (fun θ => τ < X θ), X θ :=
          Finset.sum_le_sum (fun θ hθ => (Finset.mem_filter.mp hθ).2.le)
      _ ≤ ∑ θ, X θ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun θ _ _ => hX θ)
  rw [card_mul_eθ X, le_div_iff₀ hτ]
  exact h1

/-- Union bound with real-valued bounds: `#(⋃_{a ∈ s} E a) ≤ ∑_{a ∈ s} B a` if `#(E a) ≤ B a`. -/
theorem card_biUnion_le_real {α : Type*} [DecidableEq Θ] (s : Finset α) (E : α → Finset Θ) (B : α → ℝ)
    (hE : ∀ a ∈ s, ((E a).card : ℝ) ≤ B a) :
    ((s.biUnion E).card : ℝ) ≤ ∑ a ∈ s, B a := by
  have h : (s.biUnion E).card ≤ ∑ a ∈ s, (E a).card := Finset.card_biUnion_le
  calc ((s.biUnion E).card : ℝ) ≤ ((∑ a ∈ s, (E a).card : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∑ a ∈ s, ((E a).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ a ∈ s, B a := Finset.sum_le_sum hE

end GwExponent.Algebra
