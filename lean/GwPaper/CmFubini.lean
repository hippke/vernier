-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmFubini: iterated lintegral over `Θ = Fin 3 → ℝ` with `a = y 0` innermost (package)

Plan. `MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ)` is measure preserving
(`MeasureTheory.volume_preserving_piFinSuccAbove`), then `lintegral_prod_symm`/`lintegral_prod` (Tonelli,
`Measurable.aemeasurable`) and `MeasureTheory.volume_preserving_finTwoArrow` for `Fin 2 → ℝ ≃ ℝ × ℝ`.
Rewrite `Fin.insertNth 0 a ![b, c] = ![a, b, c]` (`funext`, `Fin.cases`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_lint_iter (f : Θ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ q : ℝ × ℝ, ∫⁻ a : ℝ, f ![a, q.1, q.2] := by
  have h1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h2 := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have hg : Measurable fun p : ℝ × (Fin 2 → ℝ) =>
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p) :=
    hf.comp (MeasurableEquiv.measurable _)
  have step1 : ∫⁻ y, f y = ∫⁻ p : ℝ × (Fin 2 → ℝ),
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p) := by
    rw [h1.lintegral_comp hf]
  have step2 : ∫⁻ p : ℝ × (Fin 2 → ℝ),
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p)
      = ∫⁻ b : Fin 2 → ℝ, ∫⁻ a : ℝ,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (a, b)) := by
    exact lintegral_prod_symm _ hg.aemeasurable
  have hk : Measurable fun b : Fin 2 → ℝ => ∫⁻ a : ℝ,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (a, b)) :=
    hg.lintegral_prod_left'
  have step3 : ∫⁻ b : Fin 2 → ℝ, ∫⁻ a : ℝ,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (a, b))
      = ∫⁻ q : ℝ × ℝ, ∫⁻ a : ℝ,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
        (a, MeasurableEquiv.finTwoArrow.symm q)) := by
    rw [← h2.lintegral_comp hk]
  rw [step1, step2, step3]
  congr 1
  ext q
  congr 1
  ext a
  congr 1
  funext i
  fin_cases i <;> simp [MeasurableEquiv.piFinSuccAbove]

end GwPaper.Cr
