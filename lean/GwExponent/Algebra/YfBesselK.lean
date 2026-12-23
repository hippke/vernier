-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBesselStep

/-!
# Part Yf, package `YfBesselK`: tensor products of Bessel families are Bessel families (any order `k`)

Source: EXTENSION.md sect. D ("the synthesis map is a contraction; so is its k-th tensor power").

Statement. `yf_tensor_bessel`: if every slot `ψ i` (`i : Fin k`) is a measurable Bessel family with bound one on `ℝ`,
then `∫⁻_{ℝᵏ} ‖∑_J A_J ∏ᵢ ψ i (Jᵢ) (xᵢ)‖ₑ² ≤ ofReal (∑_J ‖A_J‖²)` for every complex tensor `A`.

Plan. `intro k; induction k with`
* `zero`: `Fin 0 → Fin n` and `Fin 0 → ℝ` are `Unique`; `Fintype.sum_unique`, `Finset.univ_eq_empty`,
  `Finset.prod_empty`, `mul_one`; the integrand is the constant `‖A default‖ₑ²`; `lintegral_const`, and
  `volume univ = 1` on `Fin 0 → ℝ` (`MeasureTheory.volume_pi`, `Measure.pi_of_empty`, `Measure.dirac_apply_of_mem`/
  `measure_univ` for `dirac`); `ofReal (‖z‖²) = ‖z‖ₑ²` (`ofReal_norm_eq_enorm`, `ENNReal.ofReal_pow`). Equality, then `le_of_eq`.
* `succ k ih`: `intro ψ hψ hB A; exact yf_bessel_step ψ hψ (hB 0) (fun A' => ih (fun i => ψ i.succ)
  (fun i j => hψ _ _) (fun i => hB _) A') A`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_tensor_bessel {n : ℕ} : ∀ (k : ℕ) (ψ : Fin k → Fin n → ℝ → ℂ), (∀ i j, Measurable (ψ i j)) →
    (∀ i (c : Fin n → ℂ), ∫⁻ s : ℝ, ‖∑ j, c j * ψ i j s‖ₑ ^ 2 ≤ ENNReal.ofReal (∑ j, ‖c j‖ ^ 2)) →
    ∀ A : (Fin k → Fin n) → ℂ,
      ∫⁻ x : Fin k → ℝ, ‖∑ J : Fin k → Fin n, A J * ∏ i, ψ i (J i) (x i)‖ₑ ^ 2 ≤
        ENNReal.ofReal (∑ J, ‖A J‖ ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro ψ _ _ A
    have hF : ∀ x : Fin 0 → ℝ, ∑ J : Fin 0 → Fin n, A J * ∏ i, ψ i (J i) (x i) = A default := by
      intro x
      rw [Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
    have hG : ∑ J : Fin 0 → Fin n, ‖A J‖ ^ 2 = ‖A default‖ ^ 2 := by
      rw [Fintype.sum_unique]
    have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [MeasureTheory.Measure.volume_pi_eq_dirac]
      simp
    simp_rw [hF, hG]
    rw [lintegral_const, hvol, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  | succ k ih =>
    intro ψ hψ hB A
    exact yf_bessel_step ψ hψ (hB 0)
      (fun A' => ih (fun i => ψ i.succ) (fun i j => hψ _ _) (fun i c => hB i.succ c) A') A

end GwExponent.Algebra
