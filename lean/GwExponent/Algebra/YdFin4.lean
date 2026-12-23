-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdFin4: Lebesgue integrals on `Fin n → ℝ` as iterated integrals

Statements:
* `yd_lintegral_fin_succ`: `∫ Φ(x) dx` over `Fin (n+1) → ℝ` equals `∫ da ∫ Φ(Fin.cons a y) dy`;
* `yd_lintegral_fin2`: `∫ Φ(x) dx = ∫∫ Φ ![a, b]` over `Fin 2 → ℝ`;
* `yd_lintegral_fin4`: `∫ Φ(x) dx = ∫∫∫∫ Φ ![x₀, x₁, x₂, x₃]` over `Fin 4 → ℝ`.
Used by YdPairCoords (pair coordinates of `yd_four_density`).

Proof plan:
* `yd_lintegral_fin_succ`: `have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0`
  (`Mathlib/MeasureTheory/Constructions/Pi.lean:821`, a `MeasurePreserving` for the measurable equivalence
  `MeasurableEquiv.piFinSuccAbove _ 0 : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ)`, `x ↦ (x 0, Fin.tail x)`).
  Then `∫⁻ x, Φ x = ∫⁻ p, Φ (e.symm p) ∂(volume.prod volume)` by `e.symm.lintegral_comp_emb`
  (or `MeasurePreserving.lintegral_comp_emb` with `MeasurableEquiv.measurableEmbedding`) and
  `lintegral_prod _ (hΦ.comp e.symm.measurable).aemeasurable`; the inverse is `Fin.insertNth 0 a y = Fin.cons a y`
  (`Fin.insertNth_zero'`, `MeasurableEquiv.piFinSuccAbove_symm_apply`). Same pattern as
  `Footprint/OneSided.lean` lines 36-45 and `TripleDensity.lean` lines 128-140.
* `yd_lintegral_fin2`: `(volume_preserving_finTwoArrow ℝ).symm` and `lintegral_prod`, or `yd_lintegral_fin_succ`
  twice with `volume_preserving_funUnique (Fin 1) ℝ`; `![a, b] = Fin.cons a (Fin.cons b Fin.elim0)` by
  `funext i; fin_cases i <;> rfl`.
* `yd_lintegral_fin4`: `yd_lintegral_fin_succ` (n = 3), inside it `yd_lintegral_fin_succ` (n = 2), inside
  `yd_lintegral_fin2`; measurability of the partial functions by `hΦ.comp (by fun_prop)` /
  `Measurable.lintegral_prod_right'`; finally `Fin.cons x0 (Fin.cons x1 ![x2, x3]) = ![x0, x1, x2, x3]` (`rfl`,
  `Matrix.vecCons` is `Fin.cons`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Peeling off the first coordinate of `Fin (n+1) → ℝ`. -/
theorem yd_lintegral_fin_succ (n : ℕ) (Φ : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x = ∫⁻ a, ∫⁻ y : Fin n → ℝ, Φ (Fin.cons a y) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h1 : ∫⁻ x, Φ x
      = ∫⁻ p, Φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p)
          ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod,
      ← e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [h1, lintegral_prod (fun p => Φ _) (hΦ.comp (MeasurableEquiv.measurable _)).aemeasurable]
  congr 1
  funext a
  congr 1
  funext y
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- Lebesgue integral on `Fin 2 → ℝ` as an iterated integral. -/
theorem yd_lintegral_fin2 (Φ : (Fin 2 → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x = ∫⁻ a, ∫⁻ b, Φ ![a, b] := by
  rw [yd_lintegral_fin_succ 1 Φ hΦ]
  congr 1
  funext a
  have e := volume_preserving_funUnique (Fin 1) ℝ
  have h1 : ∫⁻ y : Fin 1 → ℝ, Φ (Fin.cons a y)
      = ∫⁻ b : ℝ, Φ (Fin.cons a ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm b)) := by
    exact (e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun y : Fin 1 → ℝ => Φ (Fin.cons a y))).symm
  rw [h1]
  congr 1
  funext b
  congr 1
  funext i
  fin_cases i <;> simp [MeasurableEquiv.funUnique]

/-- Lebesgue integral on `Fin 4 → ℝ` as an iterated integral. -/
theorem yd_lintegral_fin4 (Φ : (Fin 4 → ℝ) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x = ∫⁻ x0, ∫⁻ x1, ∫⁻ x2, ∫⁻ x3, Φ ![x0, x1, x2, x3] := by
  rw [yd_lintegral_fin_succ 3 Φ hΦ]
  congr 1
  funext x0
  have h3 : Measurable fun y : Fin 3 → ℝ => Φ (Fin.cons x0 y) :=
    hΦ.comp (by fun_prop)
  rw [yd_lintegral_fin_succ 2 _ h3]
  congr 1
  funext x1
  have h2 : Measurable fun y : Fin 2 → ℝ => Φ (Fin.cons x0 (Fin.cons x1 y)) :=
    hΦ.comp (by fun_prop)
  rw [yd_lintegral_fin2 _ h2]
  rfl

end GwExponent.Algebra
