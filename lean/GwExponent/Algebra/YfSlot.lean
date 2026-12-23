-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfMom

/-!
# Part Yf, package `YfSlot`: the k-dimensional integral of one tail term

Source: EXTENSION.md sect. D (tail of the synthesised kernel); `YfMom` for the one-dimensional integrals.

Statement. `yf_slot`: for centres `τ : Fin k → ℝ`, a slot `i`, `B > 0`, the function
`x ↦ (xᵢ - τᵢ)² ∏_l ‖φ_{τ_l}(x_l)‖` on `ℝᵏ` is integrable with integral `(B^{-1/2})^k m₀^{k-1} (m₂ / B²)`.

Plan.
1. Product form: with `G l : ℝ → ℝ := if l = i then (fun y => (y - τ l)² * ‖ytPhi B (τ l) y‖) else (fun y => ‖ytPhi B (τ l) y‖)`,
   `(x i - τ i)² * ∏ l, ‖φ_l (x l)‖ = ∏ l, G l (x l)`:
   `∏ l, G l (x l) = ∏ l, ((if l = i then (x l - τ l)² else 1) * ‖φ_l (x l)‖)` (`split_ifs`, `one_mul`), then
   `Finset.prod_mul_distrib` and `Finset.prod_ite_eq'` (`∏ l, if l = i then f l else 1 = f i`; the form may need
   `Finset.prod_ite_eq` depending on the side of the equality).
2. Integrability: `Integrable.fintype_prod (fun l => by unfold G; split_ifs; exacts [yf_phi_sq_integrable hB _,
   (ytPhi_integrable hB _).norm])` (`MeasureTheory.Integrable.fintype_prod`; volume on `Fin k → ℝ` is `Measure.pi`).
3. Integral: `integral_fintype_prod_volume_eq_prod`; `∫ G l = (√B)⁻¹ * (if l = i then m₂ / B² else m₀)`
   (`split_ifs`, `yf_phi_sq_integral hB`, `yf_phi_norm_integral hB`); `Finset.prod_mul_distrib`, `Finset.prod_const`,
   `Finset.card_univ`, `Fintype.card_fin`; `∏ l, (if l = i then a else b) = a * b ^ (k - 1)`
   (`Finset.prod_ite`, `Finset.filter_eq'`, `Finset.filter_ne'`, `Finset.prod_singleton`, `Finset.prod_const`,
   `Finset.card_erase_of_mem (Finset.mem_univ i)`, `Finset.card_univ`, `Fintype.card_fin`); `ring`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The weight functions `G l` of the product form. -/
private noncomputable def slotG {k : ℕ} (B : ℝ) (τ : Fin k → ℝ) (i l : Fin k) : ℝ → ℝ :=
  fun y => (if l = i then (y - τ l) ^ 2 else 1) * ‖ytPhi B (τ l) y‖

/-- Product form of the integrand. -/
private lemma slot_prod {k : ℕ} (B : ℝ) (τ : Fin k → ℝ) (i : Fin k) (x : Fin k → ℝ) :
    (x i - τ i) ^ 2 * ∏ l, ‖ytPhi B (τ l) (x l)‖ = ∏ l, slotG B τ i l (x l) := by
  unfold slotG
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
  simp

/-- Integrability of each factor. -/
private lemma slotG_integrable {k : ℕ} {B : ℝ} (hB : 0 < B) (τ : Fin k → ℝ) (i l : Fin k) :
    Integrable (slotG B τ i l) := by
  unfold slotG
  by_cases h : l = i
  · simpa [h] using yf_phi_sq_integrable hB (τ i)
  · simpa [h] using (ytPhi_integrable hB (τ l)).norm

/-- Integral of each factor. -/
private lemma slotG_integral {k : ℕ} {B : ℝ} (hB : 0 < B) (τ : Fin k → ℝ) (i l : Fin k) :
    ∫ y, slotG B τ i l y = (Real.sqrt B)⁻¹ * (if l = i then ytMom 2 / B ^ 2 else ytMom 0) := by
  unfold slotG
  by_cases h : l = i
  · simpa [h] using yf_phi_sq_integral hB (τ i)
  · simpa [h] using yf_phi_norm_integral hB (τ l)

theorem yf_slot {k : ℕ} {B : ℝ} (hB : 0 < B) (τ : Fin k → ℝ) (i : Fin k) :
    Integrable (fun x : Fin k → ℝ => (x i - τ i) ^ 2 * ∏ l, ‖ytPhi B (τ l) (x l)‖) ∧
      ∫ x : Fin k → ℝ, (x i - τ i) ^ 2 * ∏ l, ‖ytPhi B (τ l) (x l)‖ =
        (Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2)) := by
  simp_rw [slot_prod]
  refine ⟨Integrable.fintype_prod (fun l => slotG_integrable hB τ i l), ?_⟩
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [slotG_integral hB]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']
  simp only [Finset.mem_univ, ite_true, Finset.card_singleton, Finset.prod_const,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  ring

end GwExponent.Algebra
