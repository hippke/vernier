-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: derivative and Jacobian of the triple map (`YbVand`)

Mathematics. `ybG3 ε` has derivative `ybDG ε t = toLin' (ybJ ε t)` with `ybJ j i = εᵢ (1, tᵢ, tᵢ²/2)ⱼ`, and
`det = ε₀ε₁ε₂ · (t₁ - t₀)(t₂ - t₀)(t₂ - t₁) / 2`, so `|det| = |V(t)|/2` (EXTENSION.md B1: "the absolute Jacobian on that
triple is half its Vandermonde product").

Proof plan.
`yb_hasFDerivAt_G3` (about 60 lines): `rw [hasFDerivAt_pi]` (`Analysis/Calculus/FDeriv/Prod.lean:396`), `intro j`,
`fin_cases j`. In each case the coordinate is `fun t => ∑ i, yeSgn (ε i) * (t i ^ n / c)` (`simp [ybG3]`); build its
derivative with `HasFDerivAt.sum` (or expand `Fin.sum_univ_three`), `hasFDerivAt_apply i t`
(`(ContinuousLinearMap.proj i)`), `HasFDerivAt.pow`, `.div_const`, `.const_mul`; then identify the linear maps with
`ContinuousLinearMap.ext fun v => ?_` and `simp [ybDG, ybJ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
Fin.sum_univ_three]; ring`. (Alternative: `HasFDerivAt` of `∑` via `hasFDerivAt_pi'` after rewriting `ybG3` as a
`fun t j => ...`.)
`yb_det_DG` (about 15 lines): `ContinuousLinearMap.det`, `LinearMap.det_toContinuousLinearMap` (simp),
`LinearMap.det_toLin'`, `Matrix.det_fin_three`, `simp [ybJ, ybVand]`, `ring`.
`yb_abs_det_DG` (about 10 lines): `rw [yb_det_DG]`, `abs_mul`, `abs_div`; `|yeSgn b| = 1` (`cases b <;> simp [yeSgn]`).
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- `|yeSgn b| = 1`. -/
theorem yb_abs_yeSgn (b : Bool) : |yeSgn b| = 1 := by
  cases b <;> simp [yeSgn]

/-- The derivative of the triple map. -/
theorem yb_hasFDerivAt_G3 (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : HasFDerivAt (ybG3 ε) (ybDG ε t) t := by
  rw [hasFDerivAt_pi']
  intro j
  have h1 : ∀ i, HasFDerivAt (fun t : Fin 3 → ℝ => t i) (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) t :=
    fun i => hasFDerivAt_apply i t
  have h2 : ∀ (i : Fin 3) (n : ℕ), HasFDerivAt (fun t : Fin 3 → ℝ => t i ^ n)
      (((n : ℝ) * t i ^ (n - 1)) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) t :=
    fun i n => by simpa [nsmul_eq_mul] using (h1 i).pow n
  have key : ∀ (n : ℕ) (c : ℝ), HasFDerivAt (fun t : Fin 3 → ℝ => ∑ i, yeSgn (ε i) * (t i ^ n / c))
      (∑ i, (yeSgn (ε i) * ((n : ℝ) * t i ^ (n - 1) / c)) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) t := by
    intro n c
    have hs := HasFDerivAt.sum (u := Finset.univ)
      (fun i _ => (h2 i n).const_mul (yeSgn (ε i) / c))
    convert hs using 1
    · ext t; simp [mul_div_assoc, div_mul_eq_mul_div]
    · refine Finset.sum_congr rfl fun i _ => ?_
      ext v
      simp [mul_div_assoc]
      ring
  fin_cases j
  · have := key 1 1
    convert this using 1
    · ext t; simp [ybG3]
    · ext v
      simp [ybDG, ybJ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have := key 2 2
    convert this using 1
    · ext t; simp [ybG3]
    · ext v
      simp [ybDG, ybJ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have := key 3 6
    convert this using 1
    · ext t; simp [ybG3]
    · ext v
      simp [ybDG, ybJ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

/-- The Jacobian determinant is `ε₀ε₁ε₂ · V(t)/2`. -/
theorem yb_det_DG (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) :
    (ybDG ε t).det = yeSgn (ε 0) * yeSgn (ε 1) * yeSgn (ε 2) * ybVand t / 2 := by
  have : (ybDG ε t).det = (ybJ ε t).det := by
    simp [ybDG, ContinuousLinearMap.det, LinearMap.det_toLin']
  rw [this, Matrix.det_fin_three]
  simp [ybJ, ybVand]
  ring

/-- `|det| = |V(t)|/2`. -/
theorem yb_abs_det_DG (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : |(ybDG ε t).det| = |ybVand t| / 2 := by
  rw [yb_det_DG, abs_div, abs_mul, abs_mul, abs_mul, yb_abs_yeSgn, yb_abs_yeSgn, yb_abs_yeSgn]
  simp

end GwExponent.Algebra
