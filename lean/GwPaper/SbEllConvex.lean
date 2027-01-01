-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbEll

/-!
# SbEllConvex: `ell lam` is non-decreasing and convex on `[0, ∞)` (tangent-line inequality)

Source: the U4 smooth-cap notes, sect. 3 ("Λ₄ is convex in y (power series in y with positive
coefficients)").

## Proof plan
* `sbEll_tangent`: let `F y := ell lam y - ell lam t - sbEll1 lam t * (y - t)`. `HasDerivAt F
  (sbEll1 lam y - sbEll1 lam t) y` (`sbEll_hasDerivAt`, `hasDerivAt_id`, `HasDerivAt.sub`, `.const_mul`).
  `monotoneOn_of_deriv_nonneg (convex_Ici t)` with continuity from differentiability, derivative
  `≥ 0` on `interior (Ici t) = Ioi t` by `sbEll1_mono hlam ht`. Then `F t = 0 ≤ F y`; `linarith`.
* `sbEll_monoOn`: `monotoneOn_of_deriv_nonneg (convex_Ici 0)`, `deriv (ell lam) = sbEll1 lam`
  (`sbEll_deriv`), `sbEll1_nonneg` on `interior (Ici 0) = Ioi 0` (`interior_Ici`).
* `sbEll_strictMonoOn`: `strictMonoOn_of_deriv_pos (convex_Ici 0)` with `sbEll1_pos`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbEll_tangent {lam t y : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hty : t ≤ y) :
    ell lam t + sbEll1 lam t * (y - t) ≤ ell lam y := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun z => ell lam z - ell lam t - sbEll1 lam t * (z - t))
      (sbEll1 lam z - sbEll1 lam t) z := by
    intro z
    have h1 := (sbEll_hasDerivAt lam z).sub_const (ell lam t)
    have h2 := ((hasDerivAt_id z).sub_const t).const_mul (sbEll1 lam t)
    have h3 := h1.sub h2
    rw [mul_one] at h3
    exact h3
  have hmono : MonotoneOn (fun z => ell lam z - ell lam t - sbEll1 lam t * (z - t)) (Set.Ici t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t)
    · exact fun z _ => (hderiv z).continuousAt.continuousWithinAt
    · exact fun z _ => (hderiv z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(hderiv z).deriv]
      have hzt : t ≤ z := (Set.mem_Ioi.mp hz).le
      linarith [sbEll1_mono hlam ht hzt]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hty) hty
  dsimp only at h
  linarith

theorem sbEll_monoOn {lam : ℝ} (hlam : 0 ≤ lam) : MonotoneOn (ell lam) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact (sbEll_continuous lam).continuousOn
  · exact fun z _ => (sbEll_hasDerivAt lam z).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    rw [(sbEll_hasDerivAt lam z).deriv]
    exact sbEll1_nonneg hlam (Set.mem_Ioi.mp hz).le

theorem sbEll_strictMonoOn {lam : ℝ} (hlam : 0 < lam) : StrictMonoOn (ell lam) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (sbEll_continuous lam).continuousOn
  · intro z hz
    rw [interior_Ici] at hz
    rw [(sbEll_hasDerivAt lam z).deriv]
    exact sbEll1_pos hlam (Set.mem_Ioi.mp hz).le

end GwPaper.Sg
