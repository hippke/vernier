-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwReach.G2Mixture
import GwReach.OffbinSeg

/-!
# The per-segment off-bin law `offbin_seg/3` inside a mixture over lattice-offset cells

The mixture law (N2 law v6) averages the detection probability over the executor's per-box lattice shift: the source-child offset is
uniform on its cell, and with disjoint measurable cells `A c` and a per-cell lower bound of the conditional pass
probability, `∑ c, ρ (A c) * p c ≤ ∫⁻ o, P o ∂ρ` (`GwReach.mixture_lower`). The per-segment off-bin law supplies the
per-cell bound: for every offset `o` in cell `c` the stage statistic has a finite distribution `(q o, T o)`, the per-cell
Chernoff tail bounds `L c j` hold for every `o ∈ A c` (the per-segment worst case taken over the cell's narrower offset
interval), and the layer-cake staircase built from them is a lower bound of `E f (T o)`
(`GwReach.OffbinSeg.stair_lower_of_le`). `offbin_seg_mixture` composes the two: the mixture over the cells of the
per-cell staircases is a lower bound of the shift-averaged detection probability (mixture AFTER the per-segment
Chernoff step). Standard axioms only.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwReach.OffbinSegMix

/-- The layer-cake staircase value of tail lower bounds `L` on the grid `x` for the level-to-power map `f`. -/
noncomputable def stair (f : ℝ → ℝ) {m : ℕ} (x : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) : ℝ :=
  f (x 0) * L 0 + ∑ j : Fin m, (f (x j.succ) - f (x j.castSucc)) * L j.succ

/-- **Mixture of per-segment staircases.** Cells `A c` of the offset space (disjoint, measurable); for each offset `o`
the stage statistic has the finite law `(q o, T o)` and the detection probability `P o ≥ E f (T o)`; per cell `c` the
tail lower bounds `L c j` hold for every `o ∈ A c`. Then the `ρ`-weighted sum of the per-cell staircases is at most
the detection probability averaged over the offset law `ρ`. -/
theorem offbin_seg_mixture {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} (s : Finset ι) (ρ : Measure Ω)
    (A : ι → Set Ω) (hA : ∀ c ∈ s, MeasurableSet (A c)) (hdisj : (s : Set ι).PairwiseDisjoint A)
    {κ : Type*} [Fintype κ] (q : Ω → κ → ℝ) (hq : ∀ o k, 0 ≤ q o k) (T : Ω → κ → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ y, 0 ≤ f y) {m : ℕ} (x : Fin (m + 1) → ℝ) (hx : StrictMono x)
    (L : ι → Fin (m + 1) → ℝ)
    (hL : ∀ c ∈ s, ∀ o ∈ A c, ∀ j, L c j ≤ ∑ k ∈ univ.filter (fun k => x j ≤ T o k), q o k)
    (P : Ω → ℝ≥0∞) (hP : ∀ o, ENNReal.ofReal (∑ k, q o k * f (T o k)) ≤ P o) :
    ∑ c ∈ s, ρ (A c) * ENNReal.ofReal (stair f x (L c)) ≤ ∫⁻ o, P o ∂ρ := by
  refine GwReach.mixture_lower s ρ A hA hdisj P (fun c => ENNReal.ofReal (stair f x (L c))) ?_
  intro c hc o ho
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hP o)
  exact GwReach.OffbinSeg.stair_lower_of_le (q o) (hq o) (T o) f hf hf0 x hx (L c) (hL c hc o ho)

end GwReach.OffbinSegMix
