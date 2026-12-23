-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcStrip`: volume of a two-coordinate strip in the cube

Statements:
* `yc_cube_volume`: `volume ([-T,T]ⁿ) = (2T)ⁿ` for `T ≥ 0`.
* `yc_strip_pair_volume`: for `i ≠ j` in `Fin k`, `T, w ≥ 0`:
  `volume {x ∈ [-T,T]ᵏ : |x i - x j| < w} ≤ 2w (2T)^{k-1}`.

Source: EXTENSION.md B2 ("Their input volume is `O(T^k T^{-20})` by fixing two endpoints and restricting a remaining
coordinate to a short interval"). (product measure on `Fin k → ℝ`).

Proof plan:
* `yc_cube_volume`: `yeCube n T = Set.pi univ (fun _ => Icc (-T) T)`; `Real.volume_pi_Icc`-style:
  `MeasureTheory.volume_pi_pi` / `Measure.pi_pi`, `Real.volume_Icc`, `Finset.prod_const`, `Finset.card_fin`,
  `ENNReal.ofReal_pow` (`T - (-T) = 2T`).
* `yc_strip_pair_volume`: `k ≥ 1` since `i : Fin k`; write `k = n + 1` (`obtain ⟨n, rfl⟩ : ∃ n, k = n + 1`).
  Let `e = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i` and `j = i.succAbove j'` (`Fin.exists_succAbove_eq hij.symm`).
  `measurePreserving_piFinSuccAbove (fun _ => volume) i` (with `volume_pi` : `volume = Measure.pi fun _ => volume`):
  `volume S = (volume.prod volume) (e '' S)`, and `e '' S ⊆ S' := {p : ℝ × (Fin n → ℝ) | p.2 ∈ yeCube n T ∧
  |p.1 - p.2 j'| < w}` (`e x = (x i, fun j => x (i.succAbove j))`; cube coordinates other than `i` stay in `[-T,T]`).
  Use `MeasurePreserving.measure_preimage` with the preimage form `S ⊆ e ⁻¹' S'` and `measure_mono` instead of images.
  `S'` is measurable (`measurableSet_lt`, `MeasurableSet.preimage`). `Measure.prod_apply_symm`: `(μ.prod ν) S' =
  ∫⁻ y, μ {t | (t, y) ∈ S'} ∂ν`; the slice is `Ioo (y j' - w) (y j' + w)` (volume `2w`, `Real.volume_Ioo`) if
  `y ∈ cube` and `∅` otherwise: bound by `(yeCube n T).indicator (fun _ => ofReal (2w)) y`, `lintegral_indicator_const`,
  `yc_cube_volume`. Finally `ofReal (2w) * ofReal ((2T)^n) = ofReal (2w (2T)^n)` (`ENNReal.ofReal_mul`), `n = k - 1`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_cube_volume (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (yeCube n T) = ENNReal.ofReal ((2 * T) ^ n) := by
  unfold yeCube
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]
  congr 2
  ring

/-- The slice of the strip region in the first coordinate has volume at most `2w`
(or is empty outside the cube). -/
private lemma yc_strip_slice {n : ℕ} (T w : ℝ) (j' : Fin n) (y : Fin n → ℝ) :
    volume ((fun t : ℝ => (t, y)) ⁻¹'
      {p : ℝ × (Fin n → ℝ) | p.2 ∈ yeCube n T ∧ |p.1 - p.2 j'| < w})
      ≤ (yeCube n T).indicator (fun _ => ENNReal.ofReal (2 * w)) y := by
  by_cases hy : y ∈ yeCube n T
  · rw [Set.indicator_of_mem hy]
    have : (fun t : ℝ => (t, y)) ⁻¹'
        {p : ℝ × (Fin n → ℝ) | p.2 ∈ yeCube n T ∧ |p.1 - p.2 j'| < w}
        = Set.Ioo (y j' - w) (y j' + w) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hy, true_and, Set.mem_Ioo, abs_lt]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [this, Real.volume_Ioo]
    apply le_of_eq
    congr 1
    ring
  · rw [Set.indicator_of_notMem hy]
    have : (fun t : ℝ => (t, y)) ⁻¹'
        {p : ℝ × (Fin n → ℝ) | p.2 ∈ yeCube n T ∧ |p.1 - p.2 j'| < w} = ∅ := by
      ext t
      simp [hy]
    rw [this]
    simp

theorem yc_strip_pair_volume {k : ℕ} {i j : Fin k} (hij : i ≠ j) {T w : ℝ} (hT : 0 ≤ T) (hw : 0 ≤ w) :
    volume {x : Fin k → ℝ | x ∈ yeCube k T ∧ |x i - x j| < w} ≤ ENNReal.ofReal (2 * w * (2 * T) ^ (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.pos; omega⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  set S' : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.2 ∈ yeCube n T ∧ |p.1 - p.2 j'| < w} with hS'
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i
  have hS'm : MeasurableSet S' := by
    refine MeasurableSet.inter (s₁ := Prod.snd ⁻¹' yeCube n T)
      (s₂ := {p : ℝ × (Fin n → ℝ) | |p.1 - p.2 j'| < w}) ?_ ?_
    · exact (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).preimage
        measurable_snd
    · exact measurableSet_lt (by fun_prop) measurable_const
  have hcm : MeasurableSet (yeCube n T) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hsub : {x : Fin (n + 1) → ℝ | x ∈ yeCube (n + 1) T ∧ |x i - x (i.succAbove j')| < w}
      ⊆ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' S' := by
    intro x hx
    obtain ⟨hxc, hxw⟩ := hx
    refine ⟨?_, ?_⟩
    · intro l _
      exact hxc _ (Set.mem_univ _)
    · exact hxw
  calc volume {x : Fin (n + 1) → ℝ | x ∈ yeCube (n + 1) T ∧ |x i - x (i.succAbove j')| < w}
      ≤ volume ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' S') := measure_mono hsub
    _ = ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) S' := by
        rw [volume_pi]
        exact hmp.measure_preimage hS'm.nullMeasurableSet
    _ = ∫⁻ y, volume ((fun t : ℝ => (t, y)) ⁻¹' S') ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
        Measure.prod_apply_symm hS'm
    _ ≤ ∫⁻ y, (yeCube n T).indicator (fun _ => ENNReal.ofReal (2 * w)) y
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
        lintegral_mono (fun y => yc_strip_slice T w j' y)
    _ = ENNReal.ofReal (2 * w) * volume (yeCube n T) := by
        rw [lintegral_indicator_const hcm]
        simp [volume_pi]
    _ = ENNReal.ofReal (2 * w * (2 * T) ^ (n + 1 - 1)) := by
        rw [yc_cube_volume n hT, ← ENNReal.ofReal_mul (by linarith)]
        simp

end GwExponent.Algebra
