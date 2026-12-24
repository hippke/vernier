-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkRcov: algebra of `Rcov` and of the phase rotation `ckRot`

`Rcov` is the real 4x4 form of multiplication by a complex number on `ℂ²`: multiplicative, `Rcov 1 = 1`,
transpose = conjugate, `Rcov z * (Rcov z)ᵀ = |z|² · 1`, `y · Rcov z y = Re z · |y|²`; `ckRot θ` is orthogonal, so 2F is
invariant. Source: CrDefs (`Rcov`), U6 Lemma R'1 (complex structure).

## Plan
* `ck_Rcov_mul`, `ck_Rcov_transpose`, `ck_Rcov_mul_transpose`, `ck_Rcov_add`, `ck_Rcov_real`: `ext i j; fin_cases i <;> fin_cases j <;>
  simp [Rcov, Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring`.
* `ck_Rcov_quad`: expand `Matrix.mulVec`, `dotProduct`, `Fin.sum_univ_four`, `ring`.
* `ck_rot_orth`: `ck_Rcov_transpose`, `ck_Rcov_mul`, `Complex.mul_conj`, `Complex.normSq_eq_abs`/`Complex.norm_exp_ofReal_mul_I`
  (`|e^{ix}| = 1`), `ck_Rcov_real 1`.
* `ck_twoF_rot`: `twoF y = y ⬝ᵥ y`; `(O y) ⬝ᵥ (O y) = y ⬝ᵥ (Oᵀ O y)` (`Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`), `ck_rot_orth`.
Expected 60-120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_Rcov_mul (z w : ℂ) : Rcov z * Rcov w = Rcov (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rcov, Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

theorem ck_Rcov_add (z w : ℂ) : Rcov (z + w) = Rcov z + Rcov w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rcov] <;> ring

theorem ck_Rcov_transpose (z : ℂ) : (Rcov z)ᵀ = Rcov (starRingEnd ℂ z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rcov]

theorem ck_Rcov_real (x : ℝ) : Rcov (x : ℂ) = x • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rcov]

theorem ck_Rcov_mul_transpose (z : ℂ) : Rcov z * (Rcov z)ᵀ = Complex.normSq z • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [ck_Rcov_transpose, ck_Rcov_mul, Complex.mul_conj, ck_Rcov_real]

theorem ck_Rcov_quad (z : ℂ) (y : V4) : ∑ c, y c * (Rcov z).mulVec y c = z.re * twoF y := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Rcov, twoF]
  ring

/-- `|e^{i x}|² = 1` and `conj(e^{i x}) e^{i x} = 1` for real `x`. -/
private theorem ck_unit_conj (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  have h1 : Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h2 := (mul_comm (starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))))
    (Complex.exp (Complex.I * (x : ℂ)))).trans (Complex.mul_conj (Complex.exp (Complex.I * (x : ℂ))))
  rw [h1] at h2
  rw [h2]
  simp

theorem ck_rot_orth (θ : Θ) : (ckRot θ)ᵀ * ckRot θ = 1 := by
  unfold ckRot
  rw [ck_Rcov_transpose, ck_Rcov_mul, ck_unit_conj]
  have := ck_Rcov_real 1
  simpa using this

theorem ck_twoF_rot (θ : Θ) (y : V4) : twoF ((ckRot θ).mulVec y) = twoF y := by
  have key : ∀ v : V4, twoF v = v ⬝ᵥ v := fun v => by simp [twoF, dotProduct, sq]
  rw [key, key, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ck_rot_orth, Matrix.vecMul_one]

end GwPaper.Cr
