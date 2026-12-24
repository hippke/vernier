-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpU2: the U(2) symmetry of Cr's field model

`suMat a` (`OpDefs`) is the real form of the SU(2) matrix with first column `a`. For `|a| = 1` it is orthogonal,
commutes with every `Cr.Rcov g` (complex scalar multiplication on `ℂ²`), and maps `e₀` to `a`. Consequently rotating the
amplitude by `U = suMat a` is the same as rotating the noise field by `Uᵀ` (`op_obs1_rot`): the 2F field is unchanged.
Numerical check.

## Proof plan
* `op_suMat_orth`: `ext i j; fin_cases i <;> fin_cases j <;> simp [suMat, Matrix.mul_apply, Fin.sum_univ_four,
  Matrix.transpose_apply]` then `linarith [ha]` / `ring_nf` with `ha : ∑ i, a i ^ 2 = 1` expanded by `Fin.sum_univ_four`.
* `op_suMat_orth'`: `Matrix.mul_eq_one_comm.mp` of `op_suMat_orth`.
* `op_suMat_comm`: `ext i j; fin_cases i <;> fin_cases j <;> simp [suMat, Cr.Rcov, Matrix.mul_apply, Fin.sum_univ_four]
  <;> ring`.
* `op_suMat_e0`: `funext i; fin_cases i <;> simp [suMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]`.
* `op_twoF_orth`: `twoF (U.mulVec w) = w ⬝ᵥ (Uᵀ * U).mulVec w` (`Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`) `= twoF w`;
  or by `fin_cases`-free algebra with `Fin.sum_univ_four` and `nlinarith` is NOT recommended: use the matrix identity.
* `op_obs1_rot`: `funext θ`; `Cr.obs1`, `Cr.sigMean`: `Rcov g *ᵥ (U *ᵥ B) = U *ᵥ (Rcov g *ᵥ B)` (`Matrix.mulVec_mulVec`,
  `op_suMat_comm`), `X + U *ᵥ v = U *ᵥ (Uᵀ *ᵥ X + v)` (`Matrix.mulVec_add`, `Matrix.mulVec_mulVec`, `op_suMat_orth'`,
  `Matrix.one_mulVec`), then `op_twoF_orth`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal Matrix

namespace GwPaper.Op

theorem op_suMat_orth {a : V4} (ha : ∑ i, a i ^ 2 = 1) : (suMat a)ᵀ * suMat a = 1 := by
  have h := ha
  simp only [Fin.sum_univ_four] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination h

theorem op_suMat_orth' {a : V4} (ha : ∑ i, a i ^ 2 = 1) : suMat a * (suMat a)ᵀ = 1 := by
  exact mul_eq_one_comm.mp (op_suMat_orth ha)

theorem op_suMat_comm (a : V4) (g : ℂ) : suMat a * Cr.Rcov g = Cr.Rcov g * suMat a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suMat, Cr.Rcov, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem op_suMat_e0 (a : V4) (r : ℝ) : (suMat a).mulVec (r • (Pi.single (0 : Fin 4) (1 : ℝ) : V4)) = r • a := by
  funext i
  fin_cases i <;> simp [suMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem op_twoF_orth {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1) (w : V4) :
    Cr.twoF (U.mulVec w) = Cr.twoF w := by
  have key : ∀ y : V4, Cr.twoF y = y ⬝ᵥ y := fun y => by
    unfold Cr.twoF dotProduct
    exact Finset.sum_congr rfl fun i _ => sq (y i)
  rw [key, key, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- Rotating the amplitude by `U = suMat a` = rotating the noise field by `Uᵀ`. -/
theorem op_obs1_rot {Ω : Type*} (X : Cr.Θ → Ω → Cr.V4) {a : V4} (ha : ∑ i, a i ^ 2 = 1) (θ₀ : Cr.Θ) (B : V4)
    (ω : Ω) :
    Cr.obs1 X θ₀ ((suMat a).mulVec B) ω =
      Cr.obs1 (fun θ ω' => (suMat a)ᵀ.mulVec (X θ ω')) θ₀ B ω := by
  have hU : (suMat a)ᵀ * suMat a = 1 := op_suMat_orth ha
  have hU' : suMat a * (suMat a)ᵀ = 1 := op_suMat_orth' ha
  funext θ
  simp only [Cr.obs1, Set.indicator]
  split_ifs with hθ
  · have hR := op_suMat_comm a (Cr.gam (θ₀ - θ))
    have hsig : Cr.sigMean θ₀ ((suMat a).mulVec B) θ = (suMat a).mulVec (Cr.sigMean θ₀ B θ) := by
      unfold Cr.sigMean
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hR]
    have hsum : X θ ω + (suMat a).mulVec (Cr.sigMean θ₀ B θ) =
        (suMat a).mulVec ((suMat a)ᵀ.mulVec (X θ ω) + Cr.sigMean θ₀ B θ) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    rw [hsig, hsum, op_twoF_orth hU]
  · rfl

end GwPaper.Op
