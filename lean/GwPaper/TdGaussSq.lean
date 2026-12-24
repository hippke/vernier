-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdGaussSq: characteristic function of `Σ_{k<N} (X_k + a_k)²` for independent standard Gaussians

With `w = 1 - 2 t i` and `gFac t = (2π)^{-1/2} (π/(1/2 - i t))^{1/2}` (GwQ4/Gauss.lean):
* `td_gFac_sq`: `gFac t ^ 2 = w⁻¹` (the square removes the branch of the square root);
* `td_charFun_sumsq`: `charFun (law of Σ_k (X_k + a_k)²) t = gFac t ^ N · exp((Σ a_k²/2)(w⁻¹ - 1))`, any `N`;
* `td_charFun_sumsq_even`: for `N = 2d`, `= (w^d)⁻¹ · exp((Σ a_k²/2)(w⁻¹ - 1))`.

Source: `GwQ1.gFac_pow_four`, `GwQ1.charFun_sumsq` (the case `N = 4`); the one-coordinate factor
`GwQ1.integral_gaussian_sq_shift` is already general.

Proof plan.
* `td_gFac_sq`: as `gFac_pow_four`: `hs : ((√(2π) : ℝ) : ℂ)^2 = 2π` (`← Complex.ofReal_pow, Real.sq_sqrt`),
  `hc : (z ^ (1/2 : ℂ))^2 = z` (`Complex.cpow_ofNat_inv_pow z 2` with `← one_div`), `gFac t ^ 2 = (s^2)⁻¹ · (c)^2`
  (`unfold GwQ1.gFac; ring`), then `rw [hs, hc]`, `field_simp` with `π ≠ 0`, `1/2 - t i ≠ 0`, `w ≠ 0`
  (`GwQ1.w_ne_zero t`), and `ring` (`(2π)⁻¹ · π/(1/2 - ti) = 1/(1 - 2ti)`).
* `td_charFun_sumsq`: copy `GwQ1.charFun_sumsq` with `Fin N` in place of `Fin 4`: `charFun_apply_real`,
  `integral_map`, `Complex.exp_sum` (the exponential of the sum is the product), `integral_fintype_prod_eq_prod`,
  `GwQ1.integral_gaussian_sq_shift`, `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`,
  `Fintype.card_fin`, `← Complex.exp_sum`; stop before `gFac_pow_four` (keep `gFac t ^ N`).
* `td_charFun_sumsq_even`: `rw [td_charFun_sumsq, pow_mul, td_gFac_sq, inv_pow]`.
-/

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_gFac_sq (t : ℝ) : GwQ1.gFac t ^ 2 = (1 - 2 * (t : ℂ) * I)⁻¹ := by
  have hs : (((√(2 * π) : ℝ) : ℂ)) ^ 2 = 2 * (π : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc : (((π : ℂ) / (1 / 2 - (t : ℂ) * I)) ^ (1 / 2 : ℂ)) ^ 2 = (π : ℂ) / (1 / 2 - (t : ℂ) * I) := by
    have := Complex.cpow_ofNat_inv_pow ((π : ℂ) / (1 / 2 - (t : ℂ) * I)) 2
    rwa [← one_div] at this
  have h4 : GwQ1.gFac t ^ 2 = (((√(2 * π) : ℝ) : ℂ) ^ 2)⁻¹ *
      (((π : ℂ) / (1 / 2 - (t : ℂ) * I)) ^ (1 / 2 : ℂ)) ^ 2 := by
    unfold GwQ1.gFac; ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : 1 - 2 * (t : ℂ) * I ≠ 0 := GwQ1.w_ne_zero t
  have hv : 1 / 2 - (t : ℂ) * I ≠ 0 := by
    intro h; apply hw; linear_combination 2 * h
  rw [h4, hs, hc]
  field_simp

theorem td_charFun_sumsq (N : ℕ) (a : Fin N → ℝ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin N => gaussianReal 0 1).map
      (fun x => ∑ k, (x k + a k) ^ 2)) t =
      GwQ1.gFac t ^ N * cexp (((∑ k, a k ^ 2 : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  have hmeas : Measurable fun x : Fin N → ℝ => ∑ k, (x k + a k) ^ 2 := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hprod : ∀ x : Fin N → ℝ, cexp ((t : ℂ) * ((∑ k, (x k + a k) ^ 2 : ℝ) : ℂ) * I) =
      ∏ k, cexp ((t : ℂ) * (((x k + a k) ^ 2 : ℝ) : ℂ) * I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (fun k (y : ℝ) => cexp ((t : ℂ) * (((y + a k) ^ 2 : ℝ) : ℂ) * I))]
  simp_rw [GwQ1.integral_gaussian_sq_shift]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.sum_div, Finset.sum_mul]

theorem td_charFun_sumsq_even (d : ℕ) (a : Fin (2 * d) → ℝ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin (2 * d) => gaussianReal 0 1).map
      (fun x => ∑ k, (x k + a k) ^ 2)) t =
      ((1 - 2 * (t : ℂ) * I) ^ d)⁻¹ *
        cexp (((∑ k, a k ^ 2 : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  rw [td_charFun_sumsq, pow_mul, td_gFac_sq, inv_pow]

end GwPaper.Ct
