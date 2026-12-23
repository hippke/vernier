-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgMBessel

/-!
# Yg package: the Frobenius norm of the complex coefficient tensors

Statements:
* `yg_orthonormal`: for a real-linear isometry `U : ℂⁿ → ℝ^d` the vectors `U eⱼ`, `U (i eⱼ)` are orthonormal.
* `yg_coef_sq_le`: `|ygCoef U Tm ε J|² ≤ ∑_τ Tm(U b_{τ₁ J₁}, …)²` (Cauchy-Schwarz over the `2^l` choices of `τ`,
  `|ygC| = 1`, `(1/4)^l 2^l ≤ 1`).
* `yg_frob_coef_le`: `yeFrob (ygCoef U Tm ε) ≤ mfrob2 Tm` for every pattern `ε`.
Source:, plan item 4 (`∑_ε ‖A^ε‖_F² ≤ mfrob2 T`; we prove the per-pattern bound, which is what the
assembly uses; the exact value is `2^{-l} ∑_{J,τ} Tm(…)²`). `Footprint/Discrete.lean` (`inner_U_eq`,
`orthonormal_family`, private: copy-adapt). Difficulty: medium.

Proof plan.
* `yg_orthonormal`: polarisation `⟪U z, U w⟫ = ∑ⱼ (Re zⱼ Re wⱼ + Im zⱼ Im wⱼ)` (copy `inner_U_eq`: `norm_add_sq_real`,
  `map_add`, `hU` three times, `Complex.sq_norm`, `Complex.normSq_apply`, `linarith`); then `orthonormal_iff_ite`, cases on
  the two `Bool`s and on `j = j'` (copy `orthonormal_family` with `ygBasis` for `zfam`:
  `simp [ygBasis, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im, Complex.I_re, Complex.I_im, eq_comm]`).
* `yg_coef_sq_le`: `‖(1/2)^l · S‖² = (1/4)^l ‖S‖²` (`norm_mul`, `norm_pow`, `mul_pow`); `‖S‖ ≤ ∑_τ |Tm(…)|` (`norm_sum_le`,
  `norm_mul`, `Complex.norm_real`, `norm_prod`, `‖ygC τ e‖ = 1` by cases: `Complex.norm_I`, `norm_neg`, `norm_one`);
  `(∑_τ |x_τ|)² ≤ 2^l ∑_τ x_τ²` (`sq_sum_le_card_mul_sum_sq`, `Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_fin`,
  `sq_abs`); `(1/4)^l 2^l = (1/2)^l ≤ 1` (`pow_le_one₀`).
* `yg_frob_coef_le`: unfold `yeFrob`; `Finset.sum_le_sum` with `yg_coef_sq_le`; reindex `∑_J ∑_τ` as `∑_{r : Fin l → Fin n × Bool}`
  (`Fintype.sum_prod_type'` and `(Equiv.arrowProdEquivProdArrow _ _ _).sum_comp`, `r i = (J i, τ i)`), and apply
  `yg_mbessel (fun p : Fin n × Bool => U (ygBasis n p.2 p.1)) (yg_orthonormal U hU) l Tm`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Polarisation for a real-linear isometry `ℂⁿ → ℝ^d`. -/
private lemma yg_inner_U_eq {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (z w : Fin n → ℂ) :
    inner ℝ (U z) (U w) = ∑ j, ((z j).re * (w j).re + (z j).im * (w j).im) := by
  have h2 : ‖U (z + w)‖ ^ 2 = ‖U z‖ ^ 2 + 2 * inner ℝ (U z) (U w) + ‖U w‖ ^ 2 := by
    rw [map_add, norm_add_sq_real]
  rw [hU, hU, hU] at h2
  have key : ∑ j, ‖(z + w) j‖ ^ 2 - ∑ j, ‖z j‖ ^ 2 - ∑ j, ‖w j‖ ^ 2
      = 2 * ∑ j, ((z j).re * (w j).re + (z j).im * (w j).im) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  linarith

/-- The images of the real basis `eⱼ, i eⱼ` under a real-linear isometry are orthonormal. -/
theorem yg_orthonormal {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) :
    Orthonormal ℝ (fun p : Fin n × Bool => U (ygBasis n p.2 p.1)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, τ⟩ ⟨j', τ'⟩
  rw [yg_inner_U_eq U hU]
  cases τ <;> cases τ' <;>
    by_cases h : j = j' <;> subst_vars <;>
    simp [ygBasis, Pi.single_apply, apply_ite Complex.re, apply_ite Complex.im, Complex.I_re, Complex.I_im, eq_comm]
/-- The coefficients `ygC` have modulus one. -/
private lemma yg_norm_ygC (τ e : Bool) : ‖ygC τ e‖ = 1 := by
  cases τ <;> cases e <;> simp [ygC]

/-- Cauchy-Schwarz bound for one entry of the coefficient tensor. -/
theorem yg_coef_sq_le {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (ε : Fin l → Bool) (J : Fin l → Fin n) :
    ‖ygCoef U Tm ε J‖ ^ 2 ≤ ∑ τ : Fin l → Bool, (Tm (fun i => U (ygBasis n (τ i) (J i)))) ^ 2 := by
  set x : (Fin l → Bool) → ℝ := fun τ => Tm (fun i => U (ygBasis n (τ i) (J i))) with hx
  have h1 : ‖∑ τ : Fin l → Bool, ((x τ : ℝ) : ℂ) * ∏ i, ygC (τ i) (ε i)‖ ≤ ∑ τ, |x τ| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul, Complex.norm_real, norm_prod]
    simp [yg_norm_ygC]
  have h2 : (∑ τ, |x τ|) ^ 2 ≤ 2 ^ l * ∑ τ, x τ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l → Bool))) (f := fun τ => |x τ|)
    simpa [Fintype.card_fun, Fintype.card_bool, sq_abs] using this
  have h3 : ‖ygCoef U Tm ε J‖ = (1 / 2) ^ l * ‖∑ τ : Fin l → Bool, ((x τ : ℝ) : ℂ) * ∏ i, ygC (τ i) (ε i)‖ := by
    unfold ygCoef
    rw [norm_mul, norm_pow]
    simp only [norm_div, norm_one, Complex.norm_ofNat, hx]
  rw [h3, mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
  have h4 : ‖∑ τ : Fin l → Bool, ((x τ : ℝ) : ℂ) * ∏ i, ygC (τ i) (ε i)‖ ^ 2 ≤ 2 ^ l * ∑ τ, x τ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have h5 : (0:ℝ) ≤ ∑ τ, x τ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ((1 / 2 : ℝ) ^ 2) ^ l * 2 ^ l ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ <;> norm_num
  calc ((1 / 2 : ℝ) ^ 2) ^ l * ‖_‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ 2) ^ l * (2 ^ l * ∑ τ, x τ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (((1 / 2 : ℝ) ^ 2) ^ l * 2 ^ l) * ∑ τ, x τ ^ 2 := by ring
    _ ≤ 1 * ∑ τ, x τ ^ 2 := mul_le_mul_of_nonneg_right h6 h5
    _ = _ := one_mul _
/-- The Frobenius norm of each complex coefficient tensor is at most `mfrob2 Tm`. -/
theorem yg_frob_coef_le {n d l : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (ε : Fin l → Bool) :
    yeFrob (ygCoef U Tm ε) ≤ mfrob2 Tm := by
  unfold yeFrob
  calc ∑ J : Fin l → Fin n, ‖ygCoef U Tm ε J‖ ^ 2
      ≤ ∑ J : Fin l → Fin n, ∑ τ : Fin l → Bool, (Tm (fun i => U (ygBasis n (τ i) (J i)))) ^ 2 :=
        Finset.sum_le_sum fun J _ => yg_coef_sq_le U Tm ε J
    _ = ∑ r : Fin l → Fin n × Bool,
          (Tm (fun i => (fun p : Fin n × Bool => U (ygBasis n p.2 p.1)) (r i))) ^ 2 := by
        rw [← Fintype.sum_prod_type'
          (f := fun (J : Fin l → Fin n) (τ : Fin l → Bool) =>
            (Tm (fun i => U (ygBasis n (τ i) (J i)))) ^ 2)]
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin l) (fun _ => Fin n) (fun _ => Bool))
          (fun x : (Fin l → Fin n) × (Fin l → Bool) =>
            (Tm (fun i => U (ygBasis n (x.2 i) (x.1 i)))) ^ 2)).symm
    _ ≤ mfrob2 Tm := yg_mbessel _ (yg_orthonormal U hU) l Tm
end GwExponent.Algebra
