-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: average over a cell partition (Theorem S, E_cells)

Sub-part Tg (group Ct), package `TgCellAvg`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Theorem S ("the expectation over n1 x n2 = 16 x 16 equal cells of the uniform (f - f_k, fd - fd_j)"); `twins.law_tail_bound` (cell weights), `cert.PowerCertifier.stage_miss` (tail_bound mode).

## Statement
If `g ≥ B_i` on each of finitely many disjoint measurable cells `C_i`, then `Σ_i P(C_i) B_i ≤ ∫⁻ g dP`.

## Proof plan
`∫⁻ g ≥ ∫⁻ over ⋃ C_i` (`setLIntegral_le_lintegral`), `lintegral_iUnion` (`hCm`, `hdisj`) /
`MeasureTheory.lintegral_biUnion_finset`, then on each cell `setLIntegral_mono`-type
`∫⁻_{C_i} B_i ≤ ∫⁻_{C_i} g` (`setLIntegral_mono'`) and `setLIntegral_const`, `mul_comm`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_cell_avg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (C : Fin n → Set Ω)
    (hCm : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (g : Ω → ℝ≥0∞) (B : Fin n → ℝ≥0∞) (hg : ∀ i, ∀ ω ∈ C i, B i ≤ g ω) :
    ∑ i, P (C i) * B i ≤ ∫⁻ ω, g ω ∂P := by
  calc ∑ i, P (C i) * B i
      ≤ ∑ i, ∫⁻ ω in C i, g ω ∂P := by
        apply Finset.sum_le_sum
        intro i _
        calc P (C i) * B i = B i * P (C i) := mul_comm _ _
          _ = ∫⁻ _ in C i, B i ∂P := (setLIntegral_const (C i) (B i)).symm
          _ ≤ ∫⁻ ω in C i, g ω ∂P := setLIntegral_mono' (hCm i) (fun ω hω => hg i ω hω)
    _ = ∫⁻ ω in ⋃ i ∈ (Finset.univ : Finset (Fin n)), C i, g ω ∂P :=
        (lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun i _ => hCm i) g).symm
    _ ≤ ∫⁻ ω, g ω ∂P := setLIntegral_le_lintegral _ _

end GwPaper.Ct
