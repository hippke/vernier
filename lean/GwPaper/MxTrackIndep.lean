-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxTrackIndep — independence along a track from independence across segments

**Statement.** If the segment vectors `ω ↦ (X g j ω)_j`, `g = 0..N`, are independent (cells WITHIN a segment
may be arbitrarily correlated), then for every fixed track `t` the statistics `X g (t g)` along it are
independent, and so are the two-cell maxima `max (X g c) (X g c')`.

**Proof plan.** `iIndepFun.comp hind (fun g (x : Fin n → ℝ) => x (t g)) (fun g => measurable_pi_apply _)`,
and for the maxima `fun g x => max (x c) (x c')` (`(measurable_pi_apply c).max (measurable_pi_apply c')`).
The composed functions are definitionally the stated ones (`Function.comp`; use `convert ... using 1` or
`funext`).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem mx_track_indep {n N : ℕ} (X : ℕ → Fin n → Ω → ℝ)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P)
    (t : Fin (N + 1) → Fin n) :
    iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) => X g (t g) ω) P := by
  exact hind.comp (fun g (x : Fin n → ℝ) => x (t g)) (fun _ => measurable_pi_apply _)

theorem mx_max_indep {n N : ℕ} (X : ℕ → Fin n → Ω → ℝ)
    (hind : iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) (j : Fin n) => X g j ω) P) (c c' : Fin n) :
    iIndepFun (fun (g : Fin (N + 1)) (ω : Ω) => max (X g c ω) (X g c' ω)) P := by
  exact hind.comp (fun _ (x : Fin n → ℝ) => max (x c) (x c'))
    (fun _ => (measurable_pi_apply c).max (measurable_pi_apply c'))

end GwPaper.Mx
