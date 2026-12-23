-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Cauchy-Schwarz on and off a label set; spread forces `K ≥ 1`

Source: LEVELSET.md Thm A, steps (iv), (v); Cor 4.3 proof.

Statements (Θ finite, uniform law):
* `lev_onE_abs_le`: `E[1_E |u|] ≤ √P(E) · √(E u²)`  (step (iv)).
* `lev_offE_abs_le_of_le`: if `|u| ≤ √X √Y` pointwise with `X, Y ≥ 0`, then
  `E[1_{E^c} |u|] ≤ √(E[1_{E^c} X]) · √(E Y)`  (step (v)).
* `lev_offE_abs_le_const`: if `u² ≤ M` on `E^c` (`M ≥ 0`) then `E[1_{E^c}|u|] ≤ √M`.
* `lev_spread_K_ge_one`: if `0 < c`, `0 < σ`, `c σ ≤ E u` and `E u² ≤ K (E u)²` then `1 ≤ K` (and so `0 < K`).
* `lev_eθ_le_eθ_abs`: `E u ≤ E |u|`.

Plan. Unfold `eθ`, `onE`, `offE`, `lmass`. Case `card Θ = 0`: everything is `0`.
* `lev_onE_abs_le`: `1_E |u| = 1_E · |u|`; Cauchy-Schwarz `Finset.inner_mul_le_norm_mul_norm` or
  `Finset.sum_mul_sq_le_sq_mul_sq` gives `(∑ 1_E |u|)² ≤ |E| · ∑ u²`; divide by `card Θ²` and take
  `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`, `Real.sqrt_mul` (`Real.le_sqrt` for the final form).
* `lev_offE_abs_le_of_le`: pointwise `1_{E^c}|u| ≤ (1_{E^c} √X) · √Y`; Cauchy-Schwarz on the sums
  `(∑ a b)² ≤ (∑ a²)(∑ b²)` with `a = 1_{E^c}√X`, `b = √Y` (`Real.sq_sqrt`); `∑ a² = ∑ 1_{E^c} X`.
* `lev_offE_abs_le_const`: pointwise `1_{E^c}|u| ≤ √M` (`Real.abs_le_sqrt`), average `≤ √M` (fraction
  `|E^c|/|Θ| ≤ 1`).
* `lev_spread_K_ge_one`: `E u ≥ c σ > 0`, so `Θ` is nonempty; Jensen `(E u)² ≤ E u²` (Cauchy-Schwarz with
  `1`, `Finset.sum_mul_sq_le_sq_mul_sq`, or `sq_sum_le_card_mul_sum_sq`), hence `(E u)² ≤ K (E u)²` and
  `1 ≤ K` by `le_of_mul_le_mul_right` with `(E u)² > 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `eθ` of a pointwise nonnegative function is nonnegative. -/
private lemma eθ_nonneg_of {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ := by
  unfold eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

theorem lev_eθ_le_eθ_abs (u : Θ → ℝ) : eθ u ≤ eθ (fun θ => |u θ|) := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => le_abs_self (u θ))
    (Nat.cast_nonneg _)

/-- Cauchy-Schwarz on a label set: `(∑_E |u|)² ≤ |E| · ∑_Θ u²`.
(Step (iv) before averaging.) -/
private lemma sum_onE_sq_le (E : Finset Θ) (u : Θ → ℝ) :
    (∑ θ ∈ E, |u θ|) ^ 2 ≤ (E.card : ℝ) * ∑ θ, u θ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun θ => |u θ|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

theorem lev_onE_abs_le (E : Finset Θ) (u : Θ → ℝ) :
    onE E (fun θ => |u θ|) ≤ Real.sqrt (lmass E) * Real.sqrt (eθ (fun θ => u θ ^ 2)) := by
  have hsum : onE E (fun θ => |u θ|) = (∑ θ ∈ E, |u θ|) / (Fintype.card Θ : ℝ) := by
    simp only [onE, eθ, Finset.sum_ite_mem, Finset.univ_inter]
  have hL : 0 ≤ lmass E := by unfold lmass; positivity
  rw [hsum, ← Real.sqrt_mul hL]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  show ((∑ θ ∈ E, |u θ|) / (Fintype.card Θ : ℝ)) ^ 2
      ≤ ((E.card : ℝ) / (Fintype.card Θ : ℝ)) * ((∑ θ, u θ ^ 2) / (Fintype.card Θ : ℝ))
  rw [div_pow, show ((E.card : ℝ) / (Fintype.card Θ : ℝ)) * ((∑ θ, u θ ^ 2) / (Fintype.card Θ : ℝ))
      = ((E.card : ℝ) * ∑ θ, u θ ^ 2) / (Fintype.card Θ : ℝ) ^ 2 by ring]
  exact div_le_div_of_nonneg_right (sum_onE_sq_le E u) (sq_nonneg _)

theorem lev_offE_abs_le_of_le (E : Finset Θ) {u X Y : Θ → ℝ} (hX : ∀ θ, 0 ≤ X θ) (hY : ∀ θ, 0 ≤ Y θ)
    (h : ∀ θ, |u θ| ≤ Real.sqrt (X θ) * Real.sqrt (Y θ)) :
    offE E (fun θ => |u θ|) ≤ Real.sqrt (offE E X) * Real.sqrt (eθ Y) := by
  -- pointwise: `1_{E^c}|u| ≤ a_θ b_θ` with `a = √(1_{E^c} X)`, `b = √Y`
  have hpt : ∀ θ, (if θ ∈ E then 0 else |u θ|)
      ≤ Real.sqrt (if θ ∈ E then 0 else X θ) * Real.sqrt (Y θ) := by
    intro θ
    by_cases hθ : θ ∈ E
    · simp [hθ]
    · rw [if_neg hθ, if_neg hθ]
      exact h θ
  have hsq : ∀ θ, Real.sqrt (if θ ∈ E then 0 else X θ) ^ 2 = if θ ∈ E then 0 else X θ := by
    intro θ
    by_cases hθ : θ ∈ E
    · simp [hθ]
    · simp only [if_neg hθ]
      exact Real.sq_sqrt (hX θ)
  have hsqY : ∀ θ, Real.sqrt (Y θ) ^ 2 = Y θ := fun θ => Real.sq_sqrt (hY θ)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Θ)
    (fun θ => Real.sqrt (if θ ∈ E then 0 else X θ)) (fun θ => Real.sqrt (Y θ))
  simp only [hsq, hsqY] at hCS
  have hL0 : 0 ≤ ∑ θ, (if θ ∈ E then 0 else |u θ|) :=
    Finset.sum_nonneg fun θ _ => by
      by_cases hθ : θ ∈ E
      · simp [hθ]
      · simp [hθ]
  have hLM := Finset.sum_le_sum (fun θ (_ : θ ∈ (univ : Finset Θ)) => hpt θ)
  have hLM2 := mul_self_le_mul_self hL0 hLM
  have hXnn : 0 ≤ offE E X := eθ_nonneg_of fun θ => by
    by_cases hθ : θ ∈ E
    · simp [hθ]
    · simp only [if_neg hθ]; exact hX θ
  rw [← Real.sqrt_mul hXnn]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have hfin : (∑ θ, (if θ ∈ E then 0 else |u θ|)) ^ 2
      ≤ (∑ θ, (if θ ∈ E then 0 else X θ)) * ∑ θ, Y θ := by
    nlinarith [hLM2, hCS]
  show ((∑ θ, (if θ ∈ E then 0 else |u θ|)) / (Fintype.card Θ : ℝ)) ^ 2
      ≤ ((∑ θ, (if θ ∈ E then 0 else X θ)) / (Fintype.card Θ : ℝ))
        * ((∑ θ, Y θ) / (Fintype.card Θ : ℝ))
  rw [div_pow, show ((∑ θ, (if θ ∈ E then 0 else X θ)) / (Fintype.card Θ : ℝ))
      * ((∑ θ, Y θ) / (Fintype.card Θ : ℝ))
      = ((∑ θ, (if θ ∈ E then 0 else X θ)) * ∑ θ, Y θ) / (Fintype.card Θ : ℝ) ^ 2 by ring]
  exact div_le_div_of_nonneg_right hfin (sq_nonneg _)

theorem lev_offE_abs_le_const (E : Finset Θ) {u : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ θ, θ ∉ E → u θ ^ 2 ≤ M) :
    offE E (fun θ => |u θ|) ≤ Real.sqrt M := by
  -- pointwise: `1_{E^c}|u| ≤ √M`, then average over `Θ`
  have hpt : ∀ θ, (if θ ∈ E then 0 else |u θ|) ≤ Real.sqrt M := by
    intro θ
    by_cases hθ : θ ∈ E
    · simp only [if_pos hθ]; exact Real.sqrt_nonneg _
    · simp only [if_neg hθ]; exact Real.abs_le_sqrt (h θ hθ)
  show (∑ θ, (if θ ∈ E then 0 else |u θ|)) / (Fintype.card Θ : ℝ) ≤ Real.sqrt M
  have hS : ∑ θ, (if θ ∈ E then 0 else |u θ|) ≤ (Fintype.card Θ : ℝ) * Real.sqrt M := by
    have h2 := Finset.sum_le_sum (fun θ (_ : θ ∈ (univ : Finset Θ)) => hpt θ)
    simpa using h2
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0, Real.sqrt_nonneg]
  · have hpos' : (0:ℝ) < Fintype.card Θ := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    linarith

/-- Jensen: `(E_θ u)² ≤ E_θ u²`. -/
private lemma sq_eθ_le_eθ_sq (u : Θ → ℝ) (hn : (0:ℝ) < Fintype.card Θ) :
    eθ u ^ 2 ≤ eθ (fun θ => u θ ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Θ) (fun _ => (1:ℝ)) u
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
  show ((∑ θ, u θ) / (Fintype.card Θ : ℝ)) ^ 2 ≤ (∑ θ, u θ ^ 2) / (Fintype.card Θ : ℝ)
  rw [div_pow, div_le_div_iff₀ (pow_pos hn 2) hn]
  nlinarith [mul_le_mul_of_nonneg_right h hn.le]

theorem lev_spread_K_ge_one {u : Θ → ℝ} {c σ K : ℝ} (hc : 0 < c) (hσ : 0 < σ) (h1 : c * σ ≤ eθ u)
    (h2 : eθ (fun θ => u θ ^ 2) ≤ K * eθ u ^ 2) : 1 ≤ K := by
  have hpos : 0 < eθ u := lt_of_lt_of_le (mul_pos hc hσ) h1
  have hn : (0:ℝ) < Fintype.card Θ := by
    by_contra hn
    have h0 : (Fintype.card Θ : ℝ) = 0 :=
      le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
    have : eθ u = 0 := by
      show (∑ θ, u θ) / (Fintype.card Θ : ℝ) = 0
      rw [h0, div_zero]
    linarith
  have hJ := sq_eθ_le_eθ_sq u hn
  by_contra hK
  push_neg at hK
  have hlt : K * eθ u ^ 2 < 1 * eθ u ^ 2 :=
    mul_lt_mul_of_pos_right hK (pow_pos hpos 2)
  linarith

end GwExponent.Algebra
