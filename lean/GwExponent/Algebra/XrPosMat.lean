-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrSpecMat

/-!
# `A⁺` and `(A⁺)²` versus the product-layer quantities (package `XrPosMat`)

Source: design of part Xr (matrix layer). With `λ = hA.eigenvalues`, `b = hA.eigenvectorBasis`,
`m = (⟨bᵢ, s⟩)ᵢ` (the signal in the eigenbasis):

* `xr_posMat_qf`: `sᵀA⁺s = xrD λ m`;  `xr_posMat_frob2`: `‖A⁺‖_F² = xrF2 λ`.
* `xr_posSqMat_qf`: `sᵀ(A⁺)²s = xrW λ m`;  `xr_posSqMat_frob2`: `‖(A⁺)²‖_F² = xrF4 λ`.
* `xr_posMat_psd`, `xr_posSqMat_psd`: both are positive semidefinite.

Proof plan. Unfold `xrPosMat`, `xrPosSqMat`; `xrSpecMat_qf`, `xrSpecMat_frob2`, `xrSpecMat_posSemidef`
(`le_max_right`, `sq_nonneg`/`pow_nonneg`); `xrD`, `xrW`, `xrF2`, `xrF4` termwise (`pow_mul`/`← pow_mul`, `ring`).
-/

namespace GwExponent.Algebra

variable {d : ℕ}

theorem xr_posMat_qf (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (s : Sp d) :
    qf (xrPosMat A hA) s = xrD hA.eigenvalues (fun i => inner ℝ (hA.eigenvectorBasis i) s) := by
  rw [xrPosMat, xrSpecMat_qf]
  unfold xrD
  rfl

theorem xr_posMat_frob2 (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    frob2 (xrPosMat A hA) = xrF2 hA.eigenvalues := by
  rw [xrPosMat, xrSpecMat_frob2]
  unfold xrF2
  rfl

theorem xr_posSqMat_qf (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (s : Sp d) :
    qf (xrPosSqMat A hA) s = xrW hA.eigenvalues (fun i => inner ℝ (hA.eigenvectorBasis i) s) := by
  rw [xrPosSqMat, xrSpecMat_qf]
  unfold xrW
  rfl

theorem xr_posSqMat_frob2 (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    frob2 (xrPosSqMat A hA) = xrF4 hA.eigenvalues := by
  rw [xrPosSqMat, xrSpecMat_frob2]
  unfold xrF4
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem xr_posMat_psd (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (xrPosMat A hA).PosSemidef := by
  rw [xrPosMat]
  exact xrSpecMat_posSemidef _ _ fun i => le_max_right _ _

theorem xr_posSqMat_psd (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (xrPosSqMat A hA).PosSemidef := by
  rw [xrPosSqMat]
  exact xrSpecMat_posSemidef _ _ fun i => sq_nonneg _

end GwExponent.Algebra
