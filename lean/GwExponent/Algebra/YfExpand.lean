-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs

/-!
# Part Yf, package `YfExpand`: perturbation of a product of unimodular factors (finite algebra)

Source: EXTENSION.md sect. D ("expand `∏(1 + r)`"). Instead of the note's expansion over subsets `S ⊆ Fin k`, one
uses Mathlib's `Finset.norm_prod_one_add_sub_one_le`: `‖∏ (1 + zᵢ) - 1‖ ≤ exp (∑ ‖zᵢ‖) - 1`.

Statements.
* `yf_prod_sub_le`: `‖eᵢ‖ = 1`, `‖rᵢ‖ ≤ δ` ⇒ `‖∏ᵢ eᵢ (1 + rᵢ) - ∏ᵢ eᵢ‖ ≤ exp (k δ) - 1`.
* `yf_expand`: for tensors: `‖∑_J A_J ∏ᵢ e_{i,Jᵢ}(1 + r_{i,Jᵢ}) - ∑_J A_J ∏ᵢ e_{i,Jᵢ}‖ ≤ (∑_J ‖A_J‖)(exp (k δ) - 1)`.
* `yf_scale`: `(√B)^k · ∏ᵢ ((√B)⁻¹ Xᵢ) = ∏ᵢ Xᵢ` for `B > 0` (in `ℂ`).

Plan.
* `yf_prod_sub_le`: `∏ (e (1 + r)) - ∏ e = (∏ e) * (∏ (1 + r) - 1)` (`Finset.prod_mul_distrib`, `mul_sub`, `mul_one`);
  `norm_mul`, `norm_prod`, `he`, `Finset.prod_const_one`, `one_mul`; then
  `Finset.norm_prod_one_add_sub_one_le Finset.univ r` and `Real.exp_le_exp.2` with
  `∑ ‖r i‖ ≤ ∑ δ = k δ` (`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`,
  `nsmul_eq_mul`); `sub_le_sub_right`.
* `yf_expand`: `← Finset.sum_sub_distrib`, `← mul_sub`; `norm_sum_le`, `norm_mul`; `Finset.sum_mul`;
  `Finset.sum_le_sum` with `mul_le_mul_of_nonneg_left (yf_prod_sub_le (fun i => e i (J i)) (fun i => r i (J i)) ..)`.
* `yf_scale`: `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`,
  `← mul_assoc`, `← mul_pow`, `mul_inv_cancel₀` (`(√B : ℂ) ≠ 0` from `Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB).ne'`),
  `one_pow`, `one_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_prod_sub_le {k : ℕ} (e r : Fin k → ℂ) {δ : ℝ} (he : ∀ i, ‖e i‖ = 1)
    (hr : ∀ i, ‖r i‖ ≤ δ) :
    ‖∏ i, (e i * (1 + r i)) - ∏ i, e i‖ ≤ Real.exp (k * δ) - 1 := by
  have h1 : ∏ i, (e i * (1 + r i)) - ∏ i, e i = (∏ i, e i) * ((∏ i, (1 + r i)) - 1) := by
    rw [Finset.prod_mul_distrib]; ring
  have h2 : ‖∏ i, e i‖ = 1 := by
    rw [norm_prod]; simp [he]
  have h3 : ‖(∏ i, (1 + r i)) - 1‖ ≤ Real.exp (k * δ) - 1 := by
    refine (Finset.norm_prod_one_add_sub_one_le Finset.univ r).trans ?_
    have hs : ∑ i ∈ Finset.univ, ‖r i‖ ≤ k * δ := by
      calc ∑ i ∈ Finset.univ, ‖r i‖ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum (fun i _ => hr i)
        _ = k * δ := by simp
    linarith [Real.exp_le_exp.2 hs]
  rw [h1, norm_mul, h2, one_mul]
  exact h3

theorem yf_expand {k n : ℕ} (A : (Fin k → Fin n) → ℂ) (e r : Fin k → Fin n → ℂ) {δ : ℝ}
    (he : ∀ i j, ‖e i j‖ = 1) (hr : ∀ i j, ‖r i j‖ ≤ δ) :
    ‖∑ J : Fin k → Fin n, A J * ∏ i, (e i (J i) * (1 + r i (J i))) -
        ∑ J : Fin k → Fin n, A J * ∏ i, e i (J i)‖ ≤
      (∑ J, ‖A J‖) * (Real.exp (k * δ) - 1) := by
  have hdiff : ∑ J : Fin k → Fin n, A J * ∏ i, (e i (J i) * (1 + r i (J i))) -
      ∑ J : Fin k → Fin n, A J * ∏ i, e i (J i) =
      ∑ J : Fin k → Fin n, A J * ((∏ i, (e i (J i) * (1 + r i (J i)))) - ∏ i, e i (J i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun J _ => by ring)
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro J _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (yf_prod_sub_le (fun i => e i (J i)) (fun i => r i (J i)) (fun i => he i (J i))
      (fun i => hr i (J i))) (norm_nonneg _)

theorem yf_scale {k : ℕ} {B : ℝ} (hB : 0 < B) (X : Fin k → ℂ) :
    (Real.sqrt B : ℂ) ^ k * ∏ i, ((Real.sqrt B : ℂ)⁻¹ * X i) = ∏ i, X i := by
  have hs : (Real.sqrt B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB).ne'
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul]

end GwExponent.Algebra
