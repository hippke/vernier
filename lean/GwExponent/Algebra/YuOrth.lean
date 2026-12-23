-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuOrth`: the real isometry `U` and the orthonormal template pair

Source: THEOREM.md sect. 8 (one rank-two power test per template). Model: `gwSignal` (Footprint/Defs.lean), the
real-linear isometry `U : ℂ^n → ℝ^d` with `‖U z‖² = ∑ⱼ |zⱼ|²`.

Statements.
* `yu_sum_sq`: `∑ₐ vₐ² = ‖v‖²` in `Sp d`; `yu_sum_mul`: `∑ₐ vₐ wₐ = ⟪v, w⟫`.
* `yu_U_inner`: `⟪U z, U w⟫ = ∑ⱼ Re(conj zⱼ · wⱼ)` (polarisation of `hU`).
* `yu_template_norm`: `∑ⱼ |eⱼ|² = 1` for the template `e = yuTemplate t lam` (`n > 0`).
* `yu_template_orth`: with `v = U e`, `w = U (i e)`: `∑ vₐ² = 1`, `∑ wₐ² = 1`, `∑ vₐ wₐ = 0` (the hypotheses of
  `yuPairMat_frob`).

Proof plan.
* `yu_sum_sq`: `EuclideanSpace.norm_sq_eq` (or `EuclideanSpace.norm_eq` + `Real.sq_sqrt`), `Real.norm_eq_abs`, `sq_abs`.
* `yu_sum_mul`: `PiLp.inner_apply`, `RCLike.inner_apply`, `conj_trivial`, `mul_comm` (as `inner_left_toLp` in
  Stability/Tails.lean: `simp [PiLp.inner_apply, mul_comm]`).
* `yu_U_inner`: `norm_add_sq_real : ‖x + y‖² = ‖x‖² + 2⟪x,y⟫ + ‖y‖²` with `x = U z`, `y = U w`, `map_add`, so
  `⟪Uz, Uw⟫ = (‖U(z+w)‖² - ‖Uz‖² - ‖Uw‖²)/2`; rewrite each with `hU`; pointwise
  `‖a + b‖² = ‖a‖² + ‖b‖² + 2 Re(conj a · b)` (`Complex.sq_norm`, `Complex.normSq_add`,
  `Complex.normSq_apply`, `Complex.mul_re`, `Complex.conj_re`, `Complex.conj_im`; or expand in re/im with `ring`);
  `Finset.sum_add_distrib`, `Finset.mul_sum`; `linarith`.
* `yu_template_norm`: `‖eⱼ‖ = (√n)⁻¹` (`norm_mul`, `Complex.norm_real`, `Complex.norm_exp_ofReal_mul_I` after
  rewriting `2πi x = (2πx) i`, or `Complex.norm_exp` with real part `0`); so `‖eⱼ‖² = 1/n` (`Real.sq_sqrt`,
  `inv_pow`); `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`, `field_simp` (`n ≠ 0`).
* `yu_template_orth`: first two by `yu_sum_sq`, `hU`, `yu_template_norm` (for `i e` use `norm_mul`, `Complex.norm_I`).
  Third: `yu_sum_mul`, `yu_U_inner`; each summand `Re(conj eⱼ · (i eⱼ)) = Re(i |eⱼ|²) = 0`
  (`Complex.mul_conj`-type: `conj a * (I * a) = I * (normSq a : ℂ)`; `Complex.mul_re`, `Complex.I_re`, `Complex.I_im`,
  `Complex.ofReal_re`, `Complex.ofReal_im`; or `simp [Complex.mul_re, Complex.mul_im]; ring`); `Finset.sum_const_zero`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace GwExponent.Algebra

open GwExponent

variable {n d : ℕ}

/-- Squared Euclidean norm in `Sp d` as the sum of squared coordinates. -/
private theorem yu_norm_sq_eq (v : Sp d) : ‖v‖ ^ 2 = ∑ a, v a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Polarisation of the squared modulus: `‖a + b‖² = ‖a‖² + ‖b‖² + 2 Re(conj a · b)`. -/
private theorem yu_norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The template phase factor `exp(2πi x)` has modulus one for real `x`. -/
private theorem yu_exp_norm (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- `Re(conj a · (i a)) = 0`: multiplying by `i` rotates a complex number by a right angle. -/
private theorem yu_re_conj_mul_I (a : ℂ) : (conj a * (Complex.I * a)).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Every template coordinate has squared modulus `1 / n`. -/
private theorem yu_template_sq_norm (t : Fin n → ℝ) (lam : ℝ × ℝ × ℝ) (j : Fin n) :
    ‖yuTemplate t lam j‖ ^ 2 = 1 / (n : ℝ) := by
  unfold yuTemplate
  rw [norm_mul, yu_exp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    one_div]

/-- Sum of squared coordinates of `v : Sp d` is `‖v‖²`. -/
theorem yu_sum_sq (v : Sp d) : ∑ a, v a ^ 2 = ‖v‖ ^ 2 := by
  rw [yu_norm_sq_eq]

/-- The coordinate sum of a product is the real inner product. -/
theorem yu_sum_mul (v w : Sp d) : ∑ a, v a * w a = inner ℝ v w := by
  simp [PiLp.inner_apply, mul_comm]

/-- Polarisation of the isometry: `⟪U z, U w⟫ = ∑ⱼ Re(conj zⱼ · wⱼ)`. -/
theorem yu_U_inner (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (z w : Fin n → ℂ) : inner ℝ (U z) (U w) = ∑ j, (conj (z j) * w j).re := by
  have h1 := norm_add_sq_real (U z) (U w)
  have h2 : U z + U w = U (z + w) := (map_add U z w).symm
  have h3 : ‖U (z + w)‖ ^ 2 = ∑ j, ‖(z + w) j‖ ^ 2 := hU (z + w)
  have h4 : ∑ j, ‖(z + w) j‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 + ∑ j, ‖w j‖ ^ 2 + 2 * ∑ j, (conj (z j) * w j).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    exact yu_norm_add_sq (z j) (w j)
  rw [h2, h3, h4, hU z, hU w] at h1
  linarith

/-- The template `e` is a unit vector: `∑ⱼ |eⱼ|² = 1`. -/
theorem yu_template_norm (hn : 0 < n) (t : Fin n → ℝ) (lam : ℝ × ℝ × ℝ) :
    ∑ j, ‖yuTemplate t lam j‖ ^ 2 = 1 := by
  simp only [yu_template_sq_norm]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The real and imaginary-rotated images `v = U e`, `w = U (i e)` of a unit template are orthonormal. -/
theorem yu_template_orth (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) (lam : ℝ × ℝ × ℝ) :
    (∑ a, (U (yuTemplate t lam)) a ^ 2 = 1) ∧
      (∑ a, (U (fun j => Complex.I * yuTemplate t lam j)) a ^ 2 = 1) ∧
      (∑ a, (U (yuTemplate t lam)) a * (U (fun j => Complex.I * yuTemplate t lam j)) a = 0) := by
  have hnorm := yu_template_norm hn t lam
  have hI : ∀ j, ‖Complex.I * yuTemplate t lam j‖ ^ 2 = ‖yuTemplate t lam j‖ ^ 2 := by
    intro j
    rw [norm_mul, Complex.norm_I, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [yu_sum_sq, hU, hnorm]
  · rw [yu_sum_sq, hU]
    simp only [hI]
    exact hnorm
  · rw [yu_sum_mul, yu_U_inner U hU]
    simp only [yu_re_conj_mul_I, Finset.sum_const_zero]

end GwExponent.Algebra
