-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGauss1D

/-!
# CcNcxLaplace: Laplace transform of `|v + s W|²` for `W ~ N(0, I₄)` (package)

For `v : ℝ⁴`, reals `a, s` with `1 + a s² > 0`:
* `cc_ncx_integrable`: `w ↦ exp(-a |v + s w|²/2)` is integrable under `eta4`;
* `cc_ncx_laplace`: `E exp(-a |v + s W|²/2) = exp(-a |v|²/(2(1 + a s²))) / (1 + a s²)²`.
(`twoF y = |y|² = Σ_i y_i²`.) This is the non-central chi-square (4 d.o.f.) Laplace transform.

## Proof plan
1. Pointwise `exp(-a twoF(v + s•w)/2) = Π_i exp(-a (v i + s * w i)²/2)` (`twoF`, `Finset.mul_sum`, `Finset.sum_div`,
   `Real.exp_sum`, `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`).
2. `eta4 = Measure.pi (fun _ => gaussianReal 0 1)` (unfold). `integral_fintype_prod_eq_prod` (Mathlib
   `MeasureTheory/Integral/Pi.lean`) turns the integral of the product into `Π_i E exp(-a (v i + s W)²/2)`;
   `CcGauss1D.cc_gauss1d` for each factor.
3. Algebra: `Π_i exp(-a v_i²/(2c)) / √c = exp(-a Σ v_i²/(2c)) / (√c)^4` (`Finset.prod_div_distrib`, `Real.exp_sum`,
   `Finset.prod_const`, `Finset.card_fin`), `(√c)^4 = c²` (`Real.sq_sqrt`, `pow_mul`), `c = 1 + a s² > 0`.
4. Integrability: `Integrable.fintype_prod` (Mathlib `MeasureTheory.Integrable.fintype_prod` in
   `MeasureTheory/Integral/Pi.lean`, for `Measure.pi` of probability measures) with factors from
   `CcGauss1D.cc_gauss1d_integrable`, then `Integrable.congr` with step 1.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_ncx_integrable (a s : ℝ) (v : V4) (h : 0 < 1 + a * s ^ 2) :
    Integrable (fun w : V4 => Real.exp (-a * twoF (v + s • w) / 2)) eta4 := by
  have hfun : (fun w : V4 => Real.exp (-a * twoF (v + s • w) / 2)) =
      fun w => ∏ i : Fin 4, (fun x : ℝ => Real.exp (-a * (v i + s * x) ^ 2 / 2)) (w i) := by
    funext w
    have hsum : -a * twoF (v + s • w) / 2 = ∑ i : Fin 4, -a * (v i + s * w i) ^ 2 / 2 := by
      unfold twoF
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Real.exp_sum]
  rw [hfun]
  unfold eta4
  exact MeasureTheory.Integrable.fintype_prod (f := fun (i : Fin 4) (x : ℝ) =>
      Real.exp (-a * (v i + s * x) ^ 2 / 2)) (μ := fun _ : Fin 4 => gaussianReal 0 1)
    (fun i => cc_gauss1d_integrable a s (v i) h)

theorem cc_ncx_laplace (a s : ℝ) (v : V4) (h : 0 < 1 + a * s ^ 2) :
    ∫ w, Real.exp (-a * twoF (v + s • w) / 2) ∂eta4 =
      Real.exp (-a * twoF v / (2 * (1 + a * s ^ 2))) / (1 + a * s ^ 2) ^ 2 := by
  have hfun : (fun w : V4 => Real.exp (-a * twoF (v + s • w) / 2)) =
      fun w => ∏ i : Fin 4, (fun x : ℝ => Real.exp (-a * (v i + s * x) ^ 2 / 2)) (w i) := by
    funext w
    have hsum : -a * twoF (v + s • w) / 2 = ∑ i : Fin 4, -a * (v i + s * w i) ^ 2 / 2 := by
      unfold twoF
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, Real.exp_sum]
  rw [hfun]
  unfold eta4
  calc ∫ w, ∏ i : Fin 4, (fun x : ℝ => Real.exp (-a * (v i + s * x) ^ 2 / 2)) (w i)
        ∂(Measure.pi fun _ : Fin 4 => gaussianReal 0 1)
      = ∏ i : Fin 4, ∫ x, Real.exp (-a * (v i + s * x) ^ 2 / 2) ∂(gaussianReal 0 1) :=
        integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (-a * (v i + s * x) ^ 2 / 2))
    _ = ∏ i : Fin 4, Real.exp (-a * v i ^ 2 / (2 * (1 + a * s ^ 2))) / Real.sqrt (1 + a * s ^ 2) :=
        Finset.prod_congr rfl fun i _ => cc_gauss1d a s (v i) h
    _ = Real.exp (-a * twoF v / (2 * (1 + a * s ^ 2))) / (1 + a * s ^ 2) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        have hs : ∑ i : Fin 4, -a * v i ^ 2 / (2 * (1 + a * s ^ 2)) =
            -a * twoF v / (2 * (1 + a * s ^ 2)) := by
          unfold twoF
          rw [Finset.mul_sum, Finset.sum_div]
        have h4 : Real.sqrt (1 + a * s ^ 2) ^ 4 = (1 + a * s ^ 2) ^ 2 := by
          have : Real.sqrt (1 + a * s ^ 2) ^ 4 = (Real.sqrt (1 + a * s ^ 2) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt h.le]
        rw [hs, h4]

end GwPaper.Cr
