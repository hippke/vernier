-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Low-order frame bound from the one-slot bound (package `LowOrder`)

ORDERED.md (2), generic: if `E_θ ⟨μ_θ, a⟩² ≤ A ‖a‖²` for all `a` and `‖μ_θ‖² ≤ H`, then for every `j ≥ 1`
and all coefficients `c` on words of length `j`: `E_θ (∑_w c_w μ_{θ,w})² ≤ A H^{j-1} ‖c‖²`.
For the chirp (`A = 260 h²/m`, `H = h²`) this is `260 h^{2j}/m ‖c‖²`, i.e. `C h^{2j} n^{-1/3}`… per unit norm,
with no factor exponential in `j`.

Source: ORDERED.md sect. 1, estimate (2) and the paragraph after it.

Proof plan.
1. Split `w : Fin j → ι` (`j = k + 1`) as `Fin.cons i w'` (`Fin.consEquiv`, `Fintype.sum_prod_type'`,
   `Fin.prod_univ_succ`): `∑_w c_w μ_w = ∑_{w'} μ_{w'} · u_{w'}(θ)` with `u_{w'} = ∑ᵢ μᵢ c_{(i,w')}`.
2. Cauchy-Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`): `(…)² ≤ (∑_{w'} μ_{w'}²)(∑_{w'} u_{w'}²)`, and
   `∑_{w'} ∏ₜ μ_{w' t}² = (∑ᵢ μᵢ²)^k ≤ H^k` (`Finset.prod_univ_sum` / `Fintype.prod_sum`, `pow_le_pow_left`).
3. Average over `θ` (`eθ` is monotone and linear: unfold, `Finset.sum_le_sum`, `div_le_div_of_nonneg_right`)
   and apply `OneSlot` to each `a = c_{(·, w')}`; `∑_{w'} ∑ᵢ c_{(i,w')}² = ‖c‖²`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

namespace LowOrder

/-- `eθ` is monotone. -/
private lemma eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` commutes with finite sums. -/
private lemma eθ_sum {κ : Type*} [Fintype κ] (f : κ → Θ → ℝ) :
    eθ (fun θ => ∑ k, f k θ) = ∑ k, eθ (f k) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- `eθ` commutes with scalar multiplication. -/
private lemma eθ_const_mul (a : ℝ) (f : Θ → ℝ) : eθ (fun θ => a * f θ) = a * eθ f := by
  unfold eθ
  rw [← Finset.mul_sum, mul_div_assoc]

omit [Fintype Θ] in
/-- Splitting off the first letter of a word of length `k + 1`. -/
private lemma split_first (μ : Θ → ι → ℝ) (k : ℕ) (c : (Fin (k + 1) → ι) → ℝ) (θ : Θ) :
    ∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)
      = ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) * ∑ i, μ θ i * c (Fin.cons i w') := by
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun w' _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype Θ] in
/-- `∑_{w'} ∏ₜ μ_{w' t}² = (∑ᵢ μᵢ²)^k`. -/
private lemma sum_prod_sq (μ : Θ → ι → ℝ) (k : ℕ) (θ : Θ) :
    ∑ w' : Fin k → ι, (∏ t, μ θ (w' t)) ^ 2 = (∑ i, μ θ i ^ 2) ^ k := by
  classical
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) i => μ θ i ^ 2), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Corrected form of `frame_of_oneSlot`, with the side condition `0 ≤ H`. -/
theorem frame_of_oneSlot_of_nonneg (μ : Θ → ι → ℝ) {A H : ℝ} (hA : OneSlot μ A)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (j : ℕ) (hj : 1 ≤ j) :
    FrameBound μ j (A * H ^ (j - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  intro c
  simp only [Nat.add_sub_cancel]
  set u : (Fin k → ι) → Θ → ℝ := fun w' θ => ∑ i, μ θ i * c (Fin.cons i w') with hu
  have hpt : ∀ θ, (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2
      ≤ H ^ k * ∑ w', u w' θ ^ 2 := by
    intro θ
    rw [split_first]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [sum_prod_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) (hH θ) k)
      (sum_nonneg fun _ _ => sq_nonneg _)
  calc eθ (fun θ => (∑ w : Fin (k + 1) → ι, c w * ∏ t, μ θ (w t)) ^ 2)
      ≤ eθ (fun θ => H ^ k * ∑ w', u w' θ ^ 2) := eθ_mono hpt
    _ = H ^ k * ∑ w', eθ (fun θ => u w' θ ^ 2) := by
        rw [eθ_const_mul, eθ_sum (fun w' θ => u w' θ ^ 2)]
    _ ≤ H ^ k * ∑ w' : Fin k → ι, A * ∑ i, c (Fin.cons i w') ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun w' _ => hA _) (pow_nonneg hH0 k)
    _ = A * H ^ k * ∑ w, c w ^ 2 := by
        rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
          ← Finset.mul_sum]
        simp only [Fin.consEquiv_apply]
        ring

end LowOrder

theorem frame_of_oneSlot (μ : Θ → ι → ℝ) {A H : ℝ} (hA : OneSlot μ A)
    (hH : ∀ θ, ∑ i, μ θ i ^ 2 ≤ H) (hH0 : 0 ≤ H) (j : ℕ) (hj : 1 ≤ j) :
    FrameBound μ j (A * H ^ (j - 1)) := by
  exact LowOrder.frame_of_oneSlot_of_nonneg μ hA hH hH0 j hj

end GwExponent.Algebra
