-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapProf

/-!
# SbCapProfDeriv: `capProf` piecewise: equal to `ell` on `(-∞, t]`, to `ell t + s obsF t` on `[t, ∞)`;
continuity on both pieces and derivatives off the kink

Source: SgDefs (`capProf`, `capProfD`).

## Proof plan
* `sbCapProf_eqOn_inner`: `fun y hy => if_pos hy`.
* `sbCapProf_eqOn_outer`: for `y ≥ t`: if `y = t`, `if_pos le_rfl` and `sbObsF_self ht` (`mul_zero, add_zero`);
  else `if_neg`.
* `sbCapProf_continuousOn_Iic`: `(sbEll_continuous lam).continuousOn.congr sbCapProf_eqOn_inner`.
* `sbCapProf_continuousOn_Ici`: `ContinuousOn.congr` with `continuousOn_const.add (continuousOn_const.mul
  ((sbObsF_continuousOn ht).mono (Ici t ⊆ Ioi 0)))` and `sbCapProf_eqOn_outer ht`.
* `sbCapProf_hasDerivAt_lt`: `(sbEll_hasDerivAt lam y).congr_of_eventuallyEq` with
  `capProf =ᶠ[𝓝 y] ell` (`Iio_mem_nhds hy`, `eventually_of_mem`, `if_pos (le_of_lt _)`).
* `sbCapProf_hasDerivAt_gt`: `((sbObsF_hasDerivAt ht (ht.trans hy)).const_mul s).const_add (ell lam t)`,
  then `congr_of_eventuallyEq` with `Ioi_mem_nhds hy` (`if_neg (not_le.2 _)`); derivative value
  `s * ((y+2)/(2y²)) = s * (y+2)/(2y²)` by `mul_div_assoc`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real Filter Topology
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapProf_eqOn_inner (lam t s : ℝ) : Set.EqOn (capProf lam t s) (ell lam) (Set.Iic t) := by
  intro y hy
  unfold capProf
  exact if_pos (Set.mem_Iic.mp hy)

theorem sbCapProf_eqOn_outer (lam s : ℝ) {t : ℝ} (ht : 0 < t) :
    Set.EqOn (capProf lam t s) (fun y => ell lam t + s * obsF t y) (Set.Ici t) := by
  intro y hy
  have hty : t ≤ y := Set.mem_Ici.mp hy
  rcases eq_or_lt_of_le hty with h | h
  · subst h
    simp [capProf, sbObsF_self ht]
  · have h2 : ¬ y ≤ t := not_le.2 h
    simp only [capProf, if_neg h2]

theorem sbCapProf_continuousOn_Iic (lam t s : ℝ) : ContinuousOn (capProf lam t s) (Set.Iic t) := by
  exact (sbEll_continuous lam).continuousOn.congr (sbCapProf_eqOn_inner lam t s)

theorem sbCapProf_continuousOn_Ici (lam s : ℝ) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (capProf lam t s) (Set.Ici t) := by
  refine ContinuousOn.congr ?_ (sbCapProf_eqOn_outer lam s ht)
  have hsub : Set.Ici t ⊆ Set.Ioi 0 := fun y hy =>
    Set.mem_Ioi.mpr (lt_of_lt_of_le ht (Set.mem_Ici.mp hy))
  exact continuousOn_const.add
    (continuousOn_const.mul ((sbObsF_continuousOn ht).mono hsub))

theorem sbCapProf_hasDerivAt_lt (lam s : ℝ) {t y : ℝ} (hy : y < t) :
    HasDerivAt (capProf lam t s) (sbEll1 lam y) y := by
  refine (sbEll_hasDerivAt lam y).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hy] with x hx
  unfold capProf
  exact if_pos (le_of_lt (Set.mem_Iio.mp hx))

theorem sbCapProf_hasDerivAt_gt (lam s : ℝ) {t y : ℝ} (ht : 0 < t) (hy : t < y) :
    HasDerivAt (capProf lam t s) (s * (y + 2) / (2 * y ^ 2)) y := by
  have h1 := ((sbObsF_hasDerivAt ht (ht.trans hy)).const_mul s).const_add (ell lam t)
  have h2 : HasDerivAt (capProf lam t s) (s * ((y + 2) / (2 * y ^ 2))) y := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with x hx
    unfold capProf
    exact if_neg (not_le.2 (Set.mem_Ioi.mp hx))
  rw [mul_div_assoc]
  exact h2

end GwPaper.Sg
