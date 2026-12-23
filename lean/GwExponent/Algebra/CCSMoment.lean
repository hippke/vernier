-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Second moment from two-sided pointwise bounds (package `CCSMoment`)

For `r : Θ → ℝ` on a finite nonempty `Θ` with `A ℓ ≤ r(θ) ≤ A U` (`A > 0`, `ℓ > 0`):
`A ℓ ≤ E_θ r` and `E_θ r² ≤ (U/ℓ) (E_θ r)²`.

Source: CCSPREAD.md sect. 2, proof of Cor A ("E r² ≤ (max r)(E r) ≤ …").

Proof plan.
* `A ℓ ≤ eθ r`: `unfold eθ`; `le_div_iff₀` (card > 0, `Fintype.card_pos`); `∑ r ≥ ∑ A ℓ = card · A ℓ`
  (`Finset.sum_le_sum`, `Finset.sum_const`, `nsmul_eq_mul`, `card_univ`).
* `U ≥ ℓ`: pick `θ0` (`Classical.arbitrary`), `A ℓ ≤ r θ0 ≤ A U`, cancel `A > 0` (`le_of_mul_le_mul_left`).
  So `U/ℓ ≥ 1 > 0`... only `0 ≤ U/ℓ` is needed.
* `r² ≤ (A U) r` pointwise (`r ≥ A ℓ > 0`, `mul_le_mul_of_nonneg_right`); averaging (`Finset.sum_le_sum`,
  `Finset.mul_sum`, `div_le_div_of_nonneg_right`): `eθ r² ≤ A U · eθ r`.
* `A U · eθ r = (U/ℓ) · (A ℓ) · eθ r ≤ (U/ℓ) · eθ r · eθ r` (`field_simp`, `mul_le_mul_of_nonneg_left` with
  `A ℓ ≤ eθ r`, `0 ≤ eθ r`); `sq`.
-/

open Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [Fintype Θ]

theorem moment_of_bounds [Nonempty Θ] (r : Θ → ℝ) {A ℓ U : ℝ} (hA : 0 < A) (hℓ : 0 < ℓ)
    (hlo : ∀ θ, A * ℓ ≤ r θ) (hup : ∀ θ, r θ ≤ A * U) :
    A * ℓ ≤ eθ r ∧ eθ (fun θ => r θ ^ 2) ≤ U / ℓ * eθ r ^ 2 := by
  classical
  obtain ⟨θ0⟩ := ‹Nonempty Θ›
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hAℓ : 0 < A * ℓ := mul_pos hA hℓ
  -- `U > 0`: `A ℓ ≤ r θ0 ≤ A U` gives `ℓ ≤ U`, and `ℓ > 0`.
  have hU : 0 < U := by
    have hℓU : ℓ ≤ U := le_of_mul_le_mul_left ((hlo θ0).trans (hup θ0)) hA
    linarith
  -- first claim: `A ℓ ≤ E r`
  have hsumlo : ∑ _θ : Θ, A * ℓ ≤ ∑ θ, r θ := sum_le_sum fun θ _ => hlo θ
  rw [sum_const, card_univ, nsmul_eq_mul] at hsumlo
  have hlo' : A * ℓ ≤ eθ r := by
    unfold eθ
    rw [le_div_iff₀ hn]
    linarith
  -- second claim: `E r² ≤ A U · E r`, from `r θ² ≤ A U · r θ` pointwise
  have hsq : ∑ θ, r θ ^ 2 ≤ A * U * ∑ θ, r θ := by
    rw [mul_sum]
    apply sum_le_sum
    intro θ _
    have hr0 : 0 ≤ r θ := le_trans hAℓ.le (hlo θ)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hup θ) hr0
  have hE2 : eθ (fun θ => r θ ^ 2) ≤ A * U * eθ r := by
    unfold eθ
    rw [← mul_div_assoc]
    gcongr
  -- `A U = (U/ℓ)(A ℓ)`, and `A ℓ ≤ E r` with `U/ℓ ≥ 0`
  have hkey : A * U = U / ℓ * (A * ℓ) := by
    field_simp
  have hU' : 0 ≤ U / ℓ := div_nonneg hU.le hℓ.le
  have he : 0 ≤ eθ r := le_trans hAℓ.le hlo'
  have h3 : (A * ℓ) * eθ r ≤ eθ r * eθ r := mul_le_mul_of_nonneg_right hlo' he
  refine ⟨hlo', ?_⟩
  calc eθ (fun θ => r θ ^ 2) ≤ A * U * eθ r := hE2
    _ = U / ℓ * ((A * ℓ) * eθ r) := by rw [hkey]; ring
    _ ≤ U / ℓ * (eθ r * eθ r) := mul_le_mul_of_nonneg_left h3 hU'
    _ = U / ℓ * eθ r ^ 2 := by ring

end GwExponent.Algebra
