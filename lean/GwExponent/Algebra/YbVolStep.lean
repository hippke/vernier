-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbFubini
import GwExponent.Algebra.YbSlice

/-!
# Yb: one more coordinate multiplies the piece volume by at most `4δR` (`YbVolStep`)

Mathematics. `|yePiece 0 1 2 R c δ ⊆ ℝ^{n+4}| ≤ 4δR · |yePiece 0 1 2 R c δ ⊆ ℝ^{n+3}|`: for `snoc t u` in the piece,
`t` is in the smaller piece and `u ∈ [t 0, t 0 + 2δR] ∪ [t 1 - 2δR, t 1]` (`yb_piece_snoc`), a set of measure `≤ 4δR`.
(EXTENSION.md B1: "all but the endpoints lie in two intervals of length `O(d)`".)

Proof plan (about 50 lines).
1. `volume P' = ∫⁻ x, P'.indicator 1 x` (`lintegral_indicator_one`), `yb_lintegral_snoc' (n := n + 3)`.
2. For fixed `t`: inner integral `= volume {u | snoc t u ∈ P'}` (`lintegral_indicator_one` after rewriting the
   indicator as a function of `u`) `≤ P.indicator (fun _ => ofReal (4δR)) t`: if `t ∉ P` the section is empty
   (`yb_piece_snoc`); otherwise it is contained in `Icc (t 0) (t 0 + 2δR) ∪ Icc (t 1 - 2δR) (t 1)` (`yb_piece_snoc`,
   `min_le_iff`), `measure_union_le`, `Real.volume_Icc`, `ENNReal.ofReal_add`.
3. `lintegral_mono`, `lintegral_indicator_const (yb_measurableSet_yePiece ..)`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Volume step: `|piece_{n+4}| ≤ 4δR · |piece_{n+3}|`. -/
theorem yb_volume_step {n : ℕ} {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    volume (yePiece (0 : Fin (n + 4)) 1 2 R c δ) ≤
      ENNReal.ofReal (4 * δ * R) * volume (yePiece (0 : Fin (n + 3)) 1 2 R c δ) := by
  have hP' := yb_measurableSet_yePiece (0 : Fin (n + 4)) 1 2 R c δ
  have hP := yb_measurableSet_yePiece (0 : Fin (n + 3)) 1 2 R c δ
  rw [← lintegral_indicator_one hP', yb_lintegral_snoc' _ (measurable_one.indicator hP')]
  calc ∫⁻ t : Fin (n + 3) → ℝ, ∫⁻ u : ℝ,
        (yePiece (0 : Fin (n + 4)) 1 2 R c δ).indicator 1 (Fin.snoc t u : Fin (n + 4) → ℝ)
      ≤ ∫⁻ t, (yePiece (0 : Fin (n + 3)) 1 2 R c δ).indicator
          (fun _ => ENNReal.ofReal (4 * δ * R)) t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ yePiece (0 : Fin (n + 3)) 1 2 R c δ
        · rw [Set.indicator_of_mem ht]
          have hsub : ∀ u : ℝ, (Fin.snoc t u : Fin (n + 4) → ℝ) ∈ yePiece 0 1 2 R c δ →
              u ∈ Set.Icc (t 0) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1) := by
            intro u hu
            obtain ⟨-, h0, h1, h2⟩ := yb_piece_snoc hu
            rcases min_le_iff.1 h2 with h | h
            · exact Or.inl ⟨h0, by linarith⟩
            · exact Or.inr ⟨by linarith, h1⟩
          have hmeas : Measurable fun u : ℝ => (Fin.snoc t u : Fin (n + 4) → ℝ) :=
            yb_measurable_snoc.comp (measurable_const.prodMk measurable_id)
          have : ∫⁻ u : ℝ, (yePiece (0 : Fin (n + 4)) 1 2 R c δ).indicator 1
                (Fin.snoc t u : Fin (n + 4) → ℝ)
              = volume ((fun u : ℝ => (Fin.snoc t u : Fin (n + 4) → ℝ)) ⁻¹'
                  yePiece (0 : Fin (n + 4)) 1 2 R c δ) := by
            rw [← lintegral_indicator_one (hmeas hP')]
            rfl
          rw [this]
          calc _ ≤ volume (Set.Icc (t 0) (t 0 + 2 * δ * R) ∪ Set.Icc (t 1 - 2 * δ * R) (t 1)) :=
                measure_mono fun u hu => hsub u hu
            _ ≤ volume (Set.Icc (t 0) (t 0 + 2 * δ * R)) + volume (Set.Icc (t 1 - 2 * δ * R) (t 1)) :=
                measure_union_le _ _
            _ = ENNReal.ofReal (4 * δ * R) := by
                have hd : 0 ≤ 2 * δ * R := by positivity
                rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 1
                ring
        · rw [Set.indicator_of_notMem ht]
          have : ∀ u : ℝ, (Fin.snoc t u : Fin (n + 4) → ℝ) ∉ yePiece 0 1 2 R c δ :=
            fun u hu => ht (yb_piece_snoc hu).1
          simp [Set.indicator_of_notMem (this _)]
    _ = _ := by
        rw [lintegral_indicator_const hP, mul_comm]

end GwExponent.Algebra
