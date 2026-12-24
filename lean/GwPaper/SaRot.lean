-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaRot: algebra of the block rotation `rotMat`

Statements:
* `sa_rotMat_orth`: the columns of `rotMat φ` are orthonormal:
  `∑_a rotMat φ a i * rotMat φ a i' = δ_{ii'}`.
* `sa_rot_cpx1`, `sa_rot_cpx2`: complex form of `w ↦ (∑_a w_a rotMat φ a i)_i = rotMat φᵀ w`:
  components `(0, 1)` form `e^{-iφ} (w₀ + i w₁)`, components `(2, 3)` form `e^{-iφ} (w₂ + i w₃)`.
* `sa_sumsq_four`: `∑_{i<4} X_i² = |X₀ + i X₁|² + |X₂ + i X₃|²`.
Source: `SgDefs.rotMat` (row `a`, column `i`; block-diagonal rotation by `φ`).

## Proof plan
* `sa_rotMat_orth`: `fin_cases i <;> fin_cases i' <;> simp [rotMat, Fin.sum_univ_four]`, then the
  remaining goals are `cos² + sin² = 1` (`Real.cos_sq_add_sin_sq`, `Real.sin_sq_add_cos_sq`) or
  `cos·(-sin) + sin·cos = 0` (`ring`). If `simp [rotMat]` does not reduce the `match` on
  `(⟨2, _⟩ : Fin 4).val`, use `show` with the explicit values or `rfl`-lemmas
  `rotMat φ 0 0 = cos φ` etc. proved by `rfl`/`simp [rotMat]` first.
* `sa_rot_cpx1`, `sa_rot_cpx2`: `Complex.ext`; `simp [Fin.sum_univ_four, rotMat, saZ1, saZ2,
  Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]`; note
  `exp(-(φ:ℂ) I) = cos φ - i sin φ` (`Complex.exp_mul_I`, `Complex.ofReal_cos`, `Complex.ofReal_sin`,
  `Complex.cos_neg`, `Complex.sin_neg`, or `← Complex.ofReal_neg` and `Complex.exp_ofReal_mul_I_re/im`);
  then `ring`. Check: `∑_a w_a R_{a0} = w₀ cos + w₁ sin`, `∑_a w_a R_{a1} = -w₀ sin + w₁ cos`, and
  `(cos - i sin)(w₀ + i w₁) = (w₀ cos + w₁ sin) + i (w₁ cos - w₀ sin)`.
* `sa_sumsq_four`: `Fin.sum_univ_four`, `Complex.normSq_add_mul_I`, `ring`.
-/

noncomputable section

open Complex Finset

namespace GwPaper.Sg

theorem sa_rotMat_orth (φ : ℝ) (i i' : Fin 4) :
    ∑ a, rotMat φ a i * rotMat φ a i' = if i = i' then 1 else 0 := by
  have hc := Real.cos_sq_add_sin_sq φ
  have hs := Real.sin_sq_add_cos_sq φ
  fin_cases i <;> fin_cases i' <;> simp [rotMat, Fin.sum_univ_four] <;> linarith [hc, hs]

theorem sa_rot_cpx1 (φ : ℝ) (w : Fin 4 → ℝ) :
    ((∑ a, w a * rotMat φ a 0 : ℝ) : ℂ) + ((∑ a, w a * rotMat φ a 1 : ℝ) : ℂ) * I =
      Complex.exp (-(φ : ℂ) * I) * saZ1 w := by
  have hE : Complex.exp (-(φ : ℂ) * I) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
    rw [show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hE]
  simp only [saZ1, Fin.sum_univ_four, rotMat]
  push_cast
  apply Complex.ext <;> simp <;> ring

theorem sa_rot_cpx2 (φ : ℝ) (w : Fin 4 → ℝ) :
    ((∑ a, w a * rotMat φ a 2 : ℝ) : ℂ) + ((∑ a, w a * rotMat φ a 3 : ℝ) : ℂ) * I =
      Complex.exp (-(φ : ℂ) * I) * saZ2 w := by
  have hE : Complex.exp (-(φ : ℂ) * I) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
    rw [show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hE]
  simp only [saZ2, Fin.sum_univ_four, rotMat]
  push_cast
  apply Complex.ext <;> simp <;> ring

theorem sa_sumsq_four (X : Fin 4 → ℝ) :
    ∑ i, X i ^ 2 = Complex.normSq ((X 0 : ℂ) + (X 1 : ℂ) * I) +
      Complex.normSq ((X 2 : ℂ) + (X 3 : ℂ) * I) := by
  simp only [Fin.sum_univ_four, Complex.normSq_add_mul_I]
  ring

end GwPaper.Sg
