-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: Fubini for the last coordinate (`YbFubini`)

Mathematics. For measurable `f : (Fin (n+1) → ℝ) → [0,∞]`:
  `∫ f = ∫_u ∫_t f(snoc t u) = ∫_t ∫_u f(snoc t u)` (`snoc t u` appends `u` as the last coordinate).

Proof plan.
`yb_measurable_snoc` (about 10 lines): `Fin.snoc p.1 p.2 = Fin.insertNth (Fin.last n) p.2 p.1` (`Fin.insertNth_last'`),
which is `(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm (p.2, p.1)`; measurable as a composite of
`MeasurableEquiv.measurable` and `measurable_snd.prodMk measurable_fst` (or directly `measurable_pi_iff.2`,
`Fin.lastCases` on the index with `measurable_pi_apply`).
`yb_lintegral_snoc` (about 30 lines): `e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)`,
`hmp := measurePreserving_piFinSuccAbove (fun _ => (volume : Measure ℝ)) (Fin.last n)`
(`MeasureTheory/Constructions/Pi.lean:809`; the target measure is `volume.prod (Measure.pi fun j => volume)`,
which is `volume.prod volume` by `volume_pi`). Then
`∫⁻ x, f x = ∫⁻ p, f (e.symm p) ∂(volume.prod volume)` (`hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding`
or `MeasurePreserving.lintegral_comp`), `= ∫⁻ u, ∫⁻ t, f (e.symm (u, t))` (`lintegral_prod _ (hf.comp e.symm.measurable)
.aemeasurable`), and `e.symm (u, t) = Fin.snoc t u` (`MeasurableEquiv.piFinSuccAbove_symm_apply`,
`Fin.insertNthEquiv`, `Fin.insertNth_last'`).
`yb_lintegral_snoc'` (about 10 lines): from `yb_lintegral_snoc` and `lintegral_lintegral_swap`
(`MeasureTheory/Measure/Prod.lean:1106`) with `(hf.comp yb_measurable_snoc).aemeasurable` (after `Function.uncurry`
and `Prod.swap`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The inverse of the last-coordinate splitting equivalence appends the coordinate. -/
private lemma yb_symm_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm p
      = Fin.snoc p.2 p.1 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- `(t, u) ↦ snoc t u` is measurable. -/
theorem yb_measurable_snoc {n : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst : Measurable fun p : (Fin n → ℝ) × ℝ => (p.2, p.1))
  convert h using 1
  ext p : 1
  simp

/-- Fubini, last coordinate outside. -/
theorem yb_lintegral_snoc {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ u : ℝ, ∫⁻ t : Fin n → ℝ, f (Fin.snoc t u) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
      volume (volume.prod volume) := by
    simpa [volume_pi] using measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) (Fin.last n)
  have h1 := (hmp.symm).lintegral_comp hf
  rw [← h1]
  have hm : AEMeasurable (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ)
      (Fin.last n)).symm a)) (volume.prod volume) :=
    (hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm.measurable).aemeasurable
  rw [lintegral_prod _ hm]
  simp [yb_symm_apply]

/-- Fubini, last coordinate inside. -/
theorem yb_lintegral_snoc' {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t : Fin n → ℝ, ∫⁻ u : ℝ, f (Fin.snoc t u) := by
  rw [yb_lintegral_snoc f hf]
  exact lintegral_lintegral_swap ((hf.comp yb_measurable_snoc).comp measurable_swap).aemeasurable

end GwExponent.Algebra
