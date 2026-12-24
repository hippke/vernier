-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapH
import GwPaper.SbCapProfDeriv

/-!
# SbCapFeas: the smoothed cap lies below the cap profile: `sbCapH ≤ capProf` on `[0, ∞)`

Source: the design notes of part Sb step 4 (`0 ≤ H_η' ≤ capProfD ⇒ H_η ≤ capProf`).

## Proof plan
Let `F y := capProf λ t s y - sbCapH λ t s η R y`; `F 0 = ell λ 0 - e^{-λ/2} = 0` (`if_pos ht.le`,
`sbCapH_zero`, `sbEll_zero`).
* On `[0, t]`: `monotoneOn_of_deriv_nonneg (convex_Icc 0 t)`: continuity
  (`(sbCapProf_continuousOn_Iic ..).mono Icc_subset_Iic_self` and `sbCapH_hasDerivAt` continuity);
  for `y ∈ interior (Icc 0 t) = Ioo 0 t` (`interior_Icc`): `HasDerivAt F (sbEll1 λ y - sbCapG .. y) y`
  (`(sbCapProf_hasDerivAt_lt lam s hy.2).sub (sbCapH_hasDerivAt ..)`), and
  `sbCapG ≤ capProfD = sbEll1` (`sbCapG_le_D`, `capProfD` `if_pos`, `sbEll_deriv`), so `deriv F y ≥ 0`.
  Hence `0 = F 0 ≤ F y` for `y ∈ [0, t]`.
* On `[t, ∞)`: same with `convex_Ici t`, `sbCapProf_continuousOn_Ici`, `sbCapProf_hasDerivAt_gt`,
  `sbCapG_le_D` (`capProfD` `if_neg`); `F t ≤ F y`.
* Combine: for `y ≤ t` first part; for `y > t`, `0 ≤ F t ≤ F y`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapH_le_capProf {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s)
    (hη : 0 < η) (hy : 0 ≤ y) : sbCapH lam t s η R y ≤ capProf lam t s y := by
  have hHc : Continuous (sbCapH lam t s η R) :=
    continuous_iff_continuousAt.2 fun y => (sbCapH_hasDerivAt lam s η R ht y).continuousAt
  -- first piece
  have h1 : MonotoneOn (fun y => capProf lam t s y - sbCapH lam t s η R y) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact ((sbCapProf_continuousOn_Iic lam t s).mono Set.Icc_subset_Iic_self).sub hHc.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (((sbCapProf_hasDerivAt_lt lam s hx.2).sub
        (sbCapH_hasDerivAt lam s η R ht x)).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y => capProf lam t s y - sbCapH lam t s η R y)
          (sbEll1 lam x - sbCapG lam t s η R x) x :=
        (sbCapProf_hasDerivAt_lt lam s hx.2).sub (sbCapH_hasDerivAt lam s η R ht x)
      rw [hd.deriv]
      have := sbCapG_le_D (R := R) hlam ht hs hη hx.1
      unfold capProfD at this
      rw [if_pos hx.2.le, sbEll_deriv] at this
      linarith
  have hF0 : capProf lam t s 0 - sbCapH lam t s η R 0 = 0 := by
    rw [sbCapH_zero, sbCapProf_eqOn_inner lam t s (Set.mem_Iic.2 ht.le), sbEll_zero]
    ring
  have hFt : 0 ≤ capProf lam t s t - sbCapH lam t s η R t := by
    have := h1 (Set.left_mem_Icc.2 ht.le) (Set.right_mem_Icc.2 ht.le) ht.le
    simp only at this
    linarith
  rcases le_or_gt y t with hyt | hyt
  · have := h1 (Set.left_mem_Icc.2 ht.le) ⟨hy, hyt⟩ hy
    simp only at this
    linarith
  · have h2 : MonotoneOn (fun y => capProf lam t s y - sbCapH lam t s η R y) (Set.Ici t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t) ?_ ?_ ?_
      · exact (sbCapProf_continuousOn_Ici lam s ht).sub hHc.continuousOn
      · intro x hx
        rw [interior_Ici] at hx
        exact (((sbCapProf_hasDerivAt_gt lam s ht hx).sub
          (sbCapH_hasDerivAt lam s η R ht x)).differentiableAt).differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hd : HasDerivAt (fun y => capProf lam t s y - sbCapH lam t s η R y)
            (s * (x + 2) / (2 * x ^ 2) - sbCapG lam t s η R x) x :=
          (sbCapProf_hasDerivAt_gt lam s ht hx).sub (sbCapH_hasDerivAt lam s η R ht x)
        rw [hd.deriv]
        have := sbCapG_le_D (R := R) hlam ht hs hη (ht.trans hx)
        unfold capProfD at this
        rw [if_neg (not_le.2 hx)] at this
        linarith
    have := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hyt.le) hyt.le
    simp only at this
    linarith

end GwPaper.Sg
