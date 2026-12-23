-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Yb: definitions (local densities of the k-fold signed sums, sect. B1)

Designer: Yb (r54_arch, 2026-12-23). Source: `EXTENSION.md` sect. B1, interface
`YbMain.lean` (frozen by the Ye architect).

All definitions are complete (no `sorry`).

* `ybG3 ε t` is the triple map `t ↦ ∑ᵢ εᵢ p(tᵢ)` written in coordinates `Fin 3 → ℝ` (domain and codomain the same space,
  as the area formula `lintegral_image_eq_lintegral_abs_det_fderiv_mul` needs); `yeF ε t = ybE (ybG3 ε t)` (`YbTransfer`).
* `ybJ ε t` is its Jacobian matrix (row `j` = output coordinate, column `i` = input): `ybJ j i = εᵢ tᵢ^j / j!`;
  `ybDG ε t` the corresponding continuous linear map. `ybVand t = (t₁ - t₀)(t₂ - t₀)(t₂ - t₁)`; `det = ε₀ε₁ε₂ V / 2`.
* `ybE : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ`, `v ↦ (v 0, v 1, v 2)` (measure preserving, `YbTransfer`).
* `ybSlab c L α β y h = {(u, v) ∈ [c, c+L]² : |y - α u - β v| ≤ h}` (a strip in a square), and `ybStrip ε R c δ y` the
  union of the five slabs that contain the free pair `(x₃, x₄)` of a `k = 5` configuration with first output
  coordinate `y` (`YbStripCover`): the diagonal band `|u - v| ≤ 2δR` and four strips of half-width `6δR` with
  coefficients the group sign sums (index `2 = m` and the free indices assigned to the endpoint `0 = a` or `1 = b`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The triple map `t ↦ ∑ᵢ εᵢ p(tᵢ)` in coordinates `Fin 3 → ℝ`. -/
noncomputable def ybG3 (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![∑ i, yeSgn (ε i) * t i, ∑ i, yeSgn (ε i) * (t i ^ 2 / 2), ∑ i, yeSgn (ε i) * (t i ^ 3 / 6)]

/-- The Jacobian matrix of `ybG3 ε` at `t`: entry `(j, i)` is `εᵢ · (1, tᵢ, tᵢ²/2)ⱼ`. -/
noncomputable def ybJ (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => yeSgn (ε i) * ![1, t i, t i ^ 2 / 2] j

/-- The derivative of `ybG3 ε` at `t` as a continuous linear map. -/
noncomputable def ybDG (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (ybJ ε t))

/-- The Vandermonde product `(t₁ - t₀)(t₂ - t₀)(t₂ - t₁)`. -/
def ybVand (t : Fin 3 → ℝ) : ℝ := (t 1 - t 0) * (t 2 - t 0) * (t 2 - t 1)

/-- The coordinate equivalence `(Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ`, `v ↦ (v 0, v 1, v 2)`. -/
noncomputable def ybE : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

/-- The slab `{(u, v) ∈ [c, c+L]² : |y - α u - β v| ≤ h}`. -/
def ybSlab (c L α β y h : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Set.Icc c (c + L) ∧ q.2 ∈ Set.Icc c (c + L) ∧ |y - α * q.1 - β * q.2| ≤ h}

/-- The five slabs of the `k = 5` strip argument at first output coordinate `y`. -/
noncomputable def ybStrip (ε : Fin 5 → Bool) (R c δ y : ℝ) : Set (ℝ × ℝ) :=
  ybSlab c (3 * R) 1 (-1) 0 (2 * δ * R) ∪
  ybSlab c (3 * R) (yeSgn (ε 0) + yeSgn (ε 2) + yeSgn (ε 3)) (yeSgn (ε 1) + yeSgn (ε 4)) y (6 * δ * R) ∪
  ybSlab c (3 * R) (yeSgn (ε 0) + yeSgn (ε 3)) (yeSgn (ε 1) + yeSgn (ε 2) + yeSgn (ε 4)) y (6 * δ * R) ∪
  ybSlab c (3 * R) (yeSgn (ε 1) + yeSgn (ε 2) + yeSgn (ε 3)) (yeSgn (ε 0) + yeSgn (ε 4)) y (6 * δ * R) ∪
  ybSlab c (3 * R) (yeSgn (ε 1) + yeSgn (ε 3)) (yeSgn (ε 0) + yeSgn (ε 2) + yeSgn (ε 4)) y (6 * δ * R)

end GwExponent.Algebra
