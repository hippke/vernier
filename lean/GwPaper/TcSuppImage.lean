-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcEllSum

/-!
# TcSuppImage: support form of `R · ball` implies membership (package of sub-part Tc, group Ct)

Statement `tc_supp_image`: for `det R ≠ 0`, if `⟨a, w⟩² ≤ aᵀ R Rᵀ a` for all `a`, then `v = R⁻¹ w` has
`sqn v ≤ 1` (so `w = R v` lies in the image of the closed unit ball). No positive-definiteness hypothesis is needed.
Used by `TcEllCount`.

Proof plan (25-45 lines). Put `v = R⁻¹ *ᵥ w` and test with `a = (R⁻¹)ᵀ *ᵥ v`.
1. `R *ᵥ v = w` (`Matrix.mulVec_mulVec`, `Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hR)`, `Matrix.one_mulVec`).
2. `∑ i, a i * w i = a ⬝ᵥ w = v ⬝ᵥ (R⁻¹ *ᵥ w) = v ⬝ᵥ v = sqn v` (`Matrix.dotProduct_mulVec`,
   `Matrix.vecMul_transpose`, `dotProduct_comm`; `sqn`, `dotProduct`, `sq`).
3. `qform (R * Rᵀ) a = (Rᵀ *ᵥ a) ⬝ᵥ (Rᵀ *ᵥ a)` (`tc_qform_eq_dot`, `Matrix.mulVec_mulVec`,
   `Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`) and `Rᵀ *ᵥ a = (Rᵀ * (R⁻¹)ᵀ) *ᵥ v = (R⁻¹ * R)ᵀ *ᵥ v = v`
   (`Matrix.transpose_mul`, `Matrix.nonsing_inv_mul`, `Matrix.transpose_one`), so it equals `sqn v`.
4. `hw a` gives `sqn v ^ 2 ≤ sqn v`; with `0 ≤ sqn v` (`Finset.sum_nonneg`, `sq_nonneg`) conclude `sqn v ≤ 1`
   (`nlinarith`).
-/

open Matrix

namespace GwPaper.Ct

theorem tc_supp_image (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.det ≠ 0) (w : Fin 3 → ℝ)
    (hw : ∀ a : Fin 3 → ℝ, (∑ i, a i * w i) ^ 2 ≤ qform (R * R.transpose) a) :
    sqn (R⁻¹ *ᵥ w) ≤ 1 ∧ R *ᵥ (R⁻¹ *ᵥ w) = w := by
  have hU : IsUnit R.det := isUnit_iff_ne_zero.2 hR
  have h1 : R *ᵥ (R⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  refine ⟨?_, h1⟩
  set v : Fin 3 → ℝ := R⁻¹ *ᵥ w with hv
  have hsq : sqn v = v ⬝ᵥ v := by
    simp [sqn, dotProduct, sq]
  set a : Fin 3 → ℝ := (R⁻¹)ᵀ *ᵥ v with ha
  have h2 : (∑ i, a i * w i) = v ⬝ᵥ v := by
    have : (∑ i, a i * w i) = a ⬝ᵥ w := rfl
    rw [this, ha, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← hv]
  have hRa : R.transpose *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU,
      Matrix.transpose_one, Matrix.one_mulVec]
  have h3 : qform (R * R.transpose) a = v ⬝ᵥ v := by
    rw [tc_qform_eq_dot, ← Matrix.mulVec_mulVec, hRa, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hRa]
  have h4 := hw a
  rw [h2, h3] at h4
  have h5 : 0 ≤ v ⬝ᵥ v := by
    rw [← hsq]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hsq]
  nlinarith

end GwPaper.Ct
