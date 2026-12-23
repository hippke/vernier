-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# Hadamard's inequality `|det A| ≤ ∏_i |row_i A|`

Statement: for a real `d × d` matrix `A`, `|det A| ≤ ∏_i rowNormR A i`.

Proof plan (about 60-100 lines), via Mathlib's oriented volume form
(`Mathlib/Analysis/InnerProductSpace/Orientation.lean`).
* `E := EuclideanSpace ℝ (Fin d)`, `Fact (finrank ℝ E = d)` from `finrank_euclideanSpace_fin`.
  `b := EuclideanSpace.basisFun (Fin d) ℝ` (an `OrthonormalBasis`), `o := b.toBasis.orientation`.
* Rows as vectors: `v i := (WithLp.equiv 2 (Fin d → ℝ)).symm (A i)` (or `(EuclideanSpace.equiv _ _).symm`).
* `Orientation.abs_volumeForm_apply_le o v : |o.volumeForm v| ≤ ∏ i, ‖v i‖`.
* `Orientation.volumeForm_robust' o b v : |o.volumeForm v| = |b.toBasis.det v|`.
* `Basis.det_apply`: `b.toBasis.det v = det (b.toBasis.toMatrix v)`; `Basis.toMatrix_apply` and
  `EuclideanSpace.basisFun_repr` give `b.toBasis.toMatrix v = Aᵀ`; `Matrix.det_transpose`.
* `‖v i‖ = rowNormR A i`: `EuclideanSpace.norm_eq` (`‖x‖ = √(∑ ‖x j‖²)`), `Real.norm_eq_abs`, `sq_abs`.
* Case `d = 0` is covered by the same lemmas (or directly: `det = 1`, empty product `1`).
-/

open Finset Matrix

namespace GwExponent.Algebra

/-- Hadamard's inequality: the absolute determinant of a real matrix is at most the product of the
Euclidean norms of its rows. Proved via the oriented volume form of `EuclideanSpace ℝ (Fin d)`:
the volume form is bounded by the product of the vector norms, and it equals the determinant of the
coordinate matrix (the transpose of `A`) in an orthonormal basis, up to sign. -/
theorem abs_det_le_prod_rowNormR {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    |A.det| ≤ ∏ i, rowNormR A i := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let o := b.toBasis.orientation
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i => (WithLp.equiv 2 (Fin d → ℝ)).symm (A i)
  have h1 := o.abs_volumeForm_apply_le v
  have h2 := o.volumeForm_robust' b v
  have hmat : b.toBasis.toMatrix v = Aᵀ := by
    ext i j
    simp [Module.Basis.toMatrix_apply, v, b]
  have hdet : |b.toBasis.det v| = |A.det| := by
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]
  have hnorm : ∀ i, ‖v i‖ = rowNormR A i := by
    intro i
    rw [EuclideanSpace.norm_eq, rowNormR]
    simp [v, Real.norm_eq_abs, sq_abs]
  calc |A.det| = |b.toBasis.det v| := hdet.symm
    _ = |o.volumeForm v| := h2.symm
    _ ≤ ∏ i, ‖v i‖ := h1
    _ = ∏ i, rowNormR A i := by simp only [hnorm]

end GwExponent.Algebra
