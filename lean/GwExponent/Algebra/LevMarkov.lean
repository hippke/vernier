-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Markov's inequality, unions and splitting on a finite label set

Source: LEVELSET.md sect. 2 (steps (iv)-(vi) of Thm A), sect. 4.2 (Markov for each event of Thm 4.2).

Statements (Θ finite, uniform law):
* `lev_eθ_split`: `E φ = E[1_E φ] + E[1_{E^c} φ]`.
* `lev_lmass_filter_le` (Markov): for `X ≥ 0` and `τ > 0`, `P(X ≥ τ) ≤ E X / τ`.
* `lev_lmass_biUnion_le`: `P(⋃_t F_t) ≤ ∑_t P(F_t)`.
* `lev_lmass_nonneg`, `lev_lmass_le_one`, `lev_offE_le_eθ` (for `φ ≥ 0`), `lev_offE_nonneg`, `lev_eθ_nonneg`, `lev_eθ_mono`,
  `lev_eθ_sum` (linearity over a finite sum, `Finset.sum_comm`, `Finset.sum_div`), `lev_eθ_smul` (`Finset.mul_sum`, `mul_div_assoc`).

Plan. Unfold `eθ`, `lmass`, `onE`, `offE`; everything is a finite sum divided by `card Θ`.
If `card Θ = 0` all quantities are `0` (`div_zero`), handle first with `rcases Nat.eq_zero_or_pos`.
* `lev_eθ_split`: `Finset.sum_add_distrib` after `split_ifs` pointwise (`ite_add_ite`-style: for each `θ`,
  `φ θ = (if θ ∈ E then φ θ else 0) + (if θ ∈ E then 0 else φ θ)` by `split_ifs <;> ring`), then `add_div`.
* Markov: `τ · |filter| = ∑_{θ ∈ filter} τ ≤ ∑_{θ ∈ filter} X θ ≤ ∑_θ X θ` (`Finset.sum_le_sum`,
  `Finset.sum_le_sum_of_subset_of_nonneg`), divide by `τ · card Θ` (`div_le_div_iff`, `le_div_iff₀`).
* union: `Finset.card_biUnion_le`, cast with `Nat.cast_le`, `Finset.sum_div`.
* `lev_offE_le_eθ`: pointwise `(if θ ∈ E then 0 else φ θ) ≤ φ θ` and `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem lev_eθ_nonneg {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ := by
    unfold eθ
    exact div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

theorem lev_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
    unfold eθ
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

theorem lev_eθ_split (E : Finset Θ) (φ : Θ → ℝ) : eθ φ = onE E φ + offE E φ := by
    simp only [eθ, onE, offE]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun θ _ => ?_
    split_ifs <;> ring

theorem lev_lmass_nonneg (E : Finset Θ) : 0 ≤ lmass E := by
    unfold lmass
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem lev_lmass_le_one (E : Finset Θ) : lmass E ≤ 1 := by
    unfold lmass
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ E) (Nat.cast_nonneg _)

theorem lev_offE_nonneg (E : Finset Θ) {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ offE E φ := by
    unfold offE
    apply lev_eθ_nonneg
    intro θ
    split_ifs <;> simp [h θ]

theorem lev_offE_le_eθ (E : Finset Θ) {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : offE E φ ≤ eθ φ := by
    unfold offE
    apply lev_eθ_mono
    intro θ
    split_ifs <;> simp [h θ]

theorem lev_lmass_filter_le {X : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ≤ X θ)) ≤ eθ X / τ := by
    set S := univ.filter (fun θ => τ ≤ X θ) with hS
    have hsum : (S.card : ℝ) * τ ≤ ∑ θ, X θ := by
      have h1 : (S.card : ℝ) * τ = ∑ θ ∈ S, τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ θ ∈ S, τ ≤ ∑ θ ∈ S, X θ :=
        Finset.sum_le_sum fun θ hθ => (Finset.mem_filter.mp hθ).2
      have h3 : ∑ θ ∈ S, X θ ≤ ∑ θ, X θ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun θ _ _ => hX θ
      linarith
    unfold lmass eθ
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with hN | hN
    · simp [hN]
    · have hNpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ (Fintype.card Θ : ℝ) := hNpos.le
      rw [div_div, div_le_div_iff₀ hNpos (mul_pos hNpos hτ)]
      calc (S.card : ℝ) * ((Fintype.card Θ : ℝ) * τ)
          = ((S.card : ℝ) * τ) * (Fintype.card Θ : ℝ) := by ring
        _ ≤ (∑ θ, X θ) * (Fintype.card Θ : ℝ) := mul_le_mul_of_nonneg_right hsum hN0

theorem lev_eθ_sum {κ : Type*} (s : Finset κ) (φ : κ → Θ → ℝ) :
    eθ (fun θ => ∑ r ∈ s, φ r θ) = ∑ r ∈ s, eθ (φ r) := by
    simp only [eθ]
    rw [Finset.sum_comm, Finset.sum_div]

theorem lev_eθ_smul (a : ℝ) (φ : Θ → ℝ) : eθ (fun θ => a * φ θ) = a * eθ φ := by
    simp only [eθ]
    rw [← Finset.mul_sum, mul_div_assoc]

theorem lev_lmass_biUnion_le {κ : Type*} (s : Finset κ) (F : κ → Finset Θ) :
    lmass (s.biUnion F) ≤ ∑ t ∈ s, lmass (F t) := by
    unfold lmass
    have hc : ((s.biUnion F).card : ℝ) ≤ ∑ t ∈ s, ((F t).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

end GwExponent.Algebra
