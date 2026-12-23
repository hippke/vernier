-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdHadamard
import GwExponent.Algebra.SpkOpNorm

/-!
# rows versus the spectral norm; `|det E| ≤ ‖E‖^d`

Statements.
* `rowNormR_nonneg`.
* `rowNormR_le_specNorm`: `|row_i E| ≤ ‖E‖` (spectral norm of `cmat E`).
* `abs_det_le_specNorm_pow`: `|det E| ≤ ‖E‖^d` (SHARED.md Thm D (a): `‖Λ^j E‖_op ≤ ‖E‖_op^j`, here for `j = d`).

Proof plan (about 80 lines).
* `rowNormR_nonneg`: `Real.sqrt_nonneg`.
* `rowNormR_le_specNorm`: let `X = cmat E` and `x = Pi.single i 1`. Then `(Xᴴ *ᵥ x) j = conj (X i j) = E i j`
  (`Matrix.mulVec_single`, `conjTranspose_apply`, `cmat`, `Complex.conj_ofReal`), so
  `cnsq (Xᴴ *ᵥ x) = ∑_j E i j ^ 2` (`Complex.norm_real`, `Real.norm_eq_abs`, `sq_abs`) and `cnsq x = 1`.
  `cnsq_mulVec_le Xᴴ x` and `specNorm_conjTranspose` give `∑_j E i j^2 ≤ ‖E‖^2`; take square roots
  (`Real.sqrt_le_sqrt`, `Real.sqrt_sq (specNorm_nonneg _)`).
* `abs_det_le_specNorm_pow`: `abs_det_le_prod_rowNormR`, then `Finset.prod_le_pow_card`-style
  (`Finset.prod_le_prod` with `rowNormR_nonneg` and `rowNormR_le_specNorm`, `Finset.prod_const`, `card_fin`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A row Euclidean norm is nonnegative (square root). -/
theorem rowNormR_nonneg (M : Matrix n n ℝ) (i : n) : 0 ≤ rowNormR M i := by
  exact Real.sqrt_nonneg _

/-- The squared Euclidean norm of the complex vector `(cmat E)ᴴ *ᵥ e_i` is the squared row norm of `E`. -/
private theorem cnsq_conjTranspose_single (E : Matrix n n ℝ) (i : n) :
    cnsq ((cmat E)ᴴ *ᵥ Pi.single i (1 : ℂ)) = ∑ j, E i j ^ 2 := by
  have hv : (cmat E)ᴴ *ᵥ Pi.single i (1 : ℂ) = fun j => ((E i j : ℝ) : ℂ) := by
    ext j
    simp [cmat, Matrix.conjTranspose_apply]
  unfold cnsq
  rw [hv]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Each row of a real matrix has Euclidean norm at most its spectral norm: `|row_i E| ≤ ‖E‖`. -/
theorem rowNormR_le_specNorm (E : Matrix n n ℝ) (i : n) : rowNormR E i ≤ specNorm (cmat E) := by
  have hx : cnsq (Pi.single i (1 : ℂ)) = 1 := by
    unfold cnsq
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have h2 := cnsq_mulVec_le (cmat E)ᴴ (Pi.single i (1 : ℂ))
  rw [specNorm_conjTranspose, cnsq_conjTranspose_single, hx, mul_one] at h2
  have h3 : rowNormR E i = Real.sqrt (∑ j, E i j ^ 2) := rfl
  rw [h3]
  calc Real.sqrt (∑ j, E i j ^ 2) ≤ Real.sqrt (specNorm (cmat E) ^ 2) := Real.sqrt_le_sqrt h2
    _ = specNorm (cmat E) := Real.sqrt_sq (specNorm_nonneg _)

/-- `|det E| ≤ ‖E‖^d`: Hadamard's inequality plus the row bound, `d` factors of `‖E‖`. -/
theorem abs_det_le_specNorm_pow {d : ℕ} (E : Matrix (Fin d) (Fin d) ℝ) :
    |E.det| ≤ specNorm (cmat E) ^ d := by
  calc |E.det| ≤ ∏ i, rowNormR E i := abs_det_le_prod_rowNormR E
    _ ≤ ∏ _i : Fin d, specNorm (cmat E) :=
        Finset.prod_le_prod₀ (fun i _ => rowNormR_nonneg E i) (fun i _ => rowNormR_le_specNorm E i)
    _ = specNorm (cmat E) ^ d := by simp

end GwExponent.Algebra
