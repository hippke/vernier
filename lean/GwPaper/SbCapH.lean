-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapG

/-!
# SbCapH: the radial profile `sbCapH y = ell λ 0 + ∫_0^y sbCapG` of the smoothed cap

Source: the design notes of part Sb step 4 (`H_η(y) = ell λ 0 + ∫_0^y H_η'`).

## Proof plan
* `sbCapH_hasDerivAt`: `((sbCapG_continuous lam s η R ht).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _`
  (`unfold sbCapH`).
* `sbCapH_zero`: `intervalIntegral.integral_same`, `add_zero`, `sbEll_zero`.
* `sbCapH_monoOn`: `monotoneOn_of_deriv_nonneg (convex_Ici 0)`; continuity and differentiability from
  `sbCapH_hasDerivAt`; `deriv = sbCapG ≥ 0` on `interior (Ici 0) = Ioi 0` (`interior_Ici`, `sbCapG_nonneg`).
* `sbCapH_ge`: `sbCapH_zero ▸ sbCapH_monoOn .. (left_mem_Ici) hy hy`.
* `sbCapH_far`: `is_const_of_deriv_eq_zero` is global; use instead
  `Convex.image_sub_le_mul_sub_of_deriv_le` and `Convex.mul_sub_le_image_sub_of_le_deriv` with `C = 0`
  on `Ici (R+1)` (derivative `sbCapG = 0` there by `sbCapG_far`), or directly
  `intervalIntegral.integral_add_adjacent_intervals` + `intervalIntegral.integral_congr` to `0` on `[R+1, y]`
  (`integral_zero`); continuity gives interval integrability (`Continuous.intervalIntegrable`).
* `sbCapH_le_far`: if `y ≤ R+1`: `sbCapH_monoOn` (both in `Ici 0`); else `sbCapH_far` (equality).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapH_hasDerivAt (lam s η R : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (sbCapH lam t s η R) (sbCapG lam t s η R y) y := by
  unfold sbCapH
  exact ((sbCapG_continuous lam s η R ht).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _

theorem sbCapH_zero (lam t s η R : ℝ) : sbCapH lam t s η R 0 = Real.exp (-lam / 2) := by
  unfold sbCapH
  rw [intervalIntegral.integral_same, add_zero, sbEll_zero]

theorem sbCapH_monoOn {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) :
    MonotoneOn (sbCapH lam t s η R) (Set.Ici 0) := by
  have hcont : Continuous (sbCapH lam t s η R) :=
    continuous_iff_continuousAt.2 fun y => (sbCapH_hasDerivAt lam s η R ht y).continuousAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn ?_ ?_
  · intro y _
    exact (sbCapH_hasDerivAt lam s η R ht y).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(sbCapH_hasDerivAt lam s η R ht x).deriv]
    exact sbCapG_nonneg hlam ht hs (Set.mem_Ioi.1 hx).le

theorem sbCapH_ge {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    Real.exp (-lam / 2) ≤ sbCapH lam t s η R y := by
  have h := sbCapH_monoOn (η := η) (R := R) hlam ht hs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  rw [sbCapH_zero] at h
  exact h

theorem sbCapH_far {lam t s η R y : ℝ} (ht : 0 < t) (hη : 0 < η) (hR : t ≤ R) (hy : R + 1 ≤ y) :
    sbCapH lam t s η R y = sbCapH lam t s η R (R + 1) := by
  unfold sbCapH
  have hzero : ∫ u in (R + 1)..y, sbCapG lam t s η R u = ∫ u in (R + 1)..y, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hy] at hx
    exact sbCapG_far ht hη hR hx.1
  have hcont : Continuous (sbCapG lam t s η R) := sbCapG_continuous lam s η R ht
  have h1 : IntervalIntegrable (sbCapG lam t s η R) MeasureTheory.volume 0 (R + 1) :=
    hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (sbCapG lam t s η R) MeasureTheory.volume (R + 1) y :=
    hcont.intervalIntegrable _ _
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_zero] at hzero
  congr 1
  linarith [hadj, hzero]

theorem sbCapH_le_far {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hR : t ≤ R) (hy : 0 ≤ y) : sbCapH lam t s η R y ≤ sbCapH lam t s η R (R + 1) := by
  have hR1 : (0 : ℝ) ≤ R + 1 := by linarith
  rcases le_total y (R + 1) with h | h
  · exact sbCapH_monoOn hlam ht hs (Set.mem_Ici.2 hy) (Set.mem_Ici.2 hR1) h
  · exact (sbCapH_far (lam := lam) ht hη hR h).le

end GwPaper.Sg
