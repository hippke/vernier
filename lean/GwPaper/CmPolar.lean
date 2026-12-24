-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmPolar: cube-face polar coordinates (package)

`cmFaceMap i s (t, v₁, v₂)` has `y_i = ±t`, `y_{oth j} = t v_j`; it is injective on `t > 0` and its derivative at `w` has
determinant `± w 0 ^ 2` (rows: `(±1, 0, 0)`, `(v₁, t, 0)`, `(v₂, 0, t)` up to the permutation of the coordinates).
Plan. `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` (Lebesgue measure on `Fin 3 → ℝ`) with
`A ⊆ cmFaceDom` measurable, `HasFDerivWithinAt` from the explicit linear map (`hasFDerivAt_pi`, polynomial coordinates),
injectivity on `{w 0 > 0}` (`w 0 = ±y_i`, `w j = y_{oth j}/w 0`), determinant via `Matrix.det_fin_three` after
`LinearMap.det_toLin'` (case split on `i`: three cases, `fin_cases i`, each a `3×3` determinant, `ring`/`simp`).
`|det| = w 0 ^ 2` on `w 0 > 0`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private def cmD (i : Fin 3) (s : Bool) (w : Θ) : Θ →L[ℝ] Θ :=
  ContinuousLinearMap.pi fun k => if k = i then cmSg s • ContinuousLinearMap.proj 0 else
    w 0 • ContinuousLinearMap.proj (if k = cmOth i 0 then 1 else 2) +
      w (if k = cmOth i 0 then 1 else 2) • ContinuousLinearMap.proj 0

private lemma cm_hasFDerivAt (i : Fin 3) (s : Bool) (w : Θ) :
    HasFDerivAt (cmFaceMap i s) (cmD i s w) w := by
  unfold cmFaceMap cmD
  rw [hasFDerivAt_pi]
  intro k
  by_cases hk : k = i
  · simp only [hk, ite_true]
    exact (hasFDerivAt_apply 0 w).const_mul (cmSg s)
  · simp only [hk, ite_false]
    by_cases hk2 : k = cmOth i 0
    · simp only [hk2, ite_true]
      exact (hasFDerivAt_apply (𝕜 := ℝ) 0 w).mul (hasFDerivAt_apply 1 w)
    · simp only [hk2, ite_false]
      exact (hasFDerivAt_apply (𝕜 := ℝ) 0 w).mul (hasFDerivAt_apply 2 w)

private lemma cm_det (i : Fin 3) (s : Bool) (w : Θ) : |(cmD i s w).det| = w 0 ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  fin_cases i <;> cases s <;> simp [LinearMap.toMatrix'_apply, cmD, cmOth, cmSg, Fin.succAbove] <;> ring

private lemma cm_inj (i : Fin 3) (s : Bool) : InjOn (cmFaceMap i s) {w | 0 < w 0} := by
  intro w hw w' hw' h
  have h0 : cmOth i 0 ≠ i := Fin.succAbove_ne i 0
  have h1 : cmOth i 1 ≠ i := Fin.succAbove_ne i 1
  have h01 : cmOth i 1 ≠ cmOth i 0 := fun e => by
    have := Fin.succAbove_right_injective e; exact absurd this (by decide)
  have hi := congrFun h i
  have ha := congrFun h (cmOth i 0)
  have hb := congrFun h (cmOth i 1)
  simp only [cmFaceMap, ite_true, h0, h1, h01, ite_false] at hi ha hb
  have hc : cmSg s ≠ 0 := by unfold cmSg; split_ifs <;> norm_num
  have e0 : w 0 = w' 0 := mul_left_cancel₀ hc hi
  have hw0 : w 0 ≠ 0 := ne_of_gt hw
  rw [← e0] at ha hb
  have e1 := mul_left_cancel₀ hw0 ha
  have e2 := mul_left_cancel₀ hw0 hb
  funext k; fin_cases k
  · exact e0
  · exact e1
  · exact e2

theorem cm_polar (i : Fin 3) (s : Bool) (A : Set Θ) (hA : MeasurableSet A) (hAD : A ⊆ cmFaceDom) (f : Θ → ℝ≥0∞) :
    ∫⁻ y in cmFaceMap i s '' A, f y = ∫⁻ w in A, ENNReal.ofReal (w 0 ^ 2) * f (cmFaceMap i s w) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (fun w _ => (cm_hasFDerivAt i s w).hasFDerivWithinAt)
    ((cm_inj i s).mono fun w hw => (hAD hw).1) f]
  simp only [cm_det]

end GwPaper.Cr
