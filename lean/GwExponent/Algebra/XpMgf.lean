-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs
import GwExponent.Stability.QuadMGF

/-!
# Part Xp: chi-square moment generating function on the coordinate space (package `XpMgf`)

Source: `TREESHARED.md` Lemma TIL proof (`E₀ l^λ`), `CROSSCORR.md` sect. 2 Step 2 (`χ²₁` mgf).

For `cₖ < 1/2`: `∫ ∏ₖ exp(cₖ (yₖ² - 1)) dN(0, I) = ∏ₖ exp(-(cₖ + ½ log(1 - 2cₖ)))`.

* `xp_integrable_expSq1` (one coordinate): `Integrable (z ↦ exp(c (z² - 1))) (gaussianReal 0 1)`.
  Plan: `GwExponent.QuadMGF.gauss_mgf1 c c hc` computes `∫ exp(c z² - c) = exp(…) > 0`; a function whose Bochner
  integral is nonzero is integrable: `MeasureTheory.Integrable.of_integral_ne_zero` (rewrite `c (z²-1) = c z² - c`
  with `ring_nf`/`funext`). (Alternative: `integrable_exp_neg_mul_sq` against the density.)
* `xp_integrable_expSq`: `Integrable.fintype_prod` (MeasureTheory/Integral/Pi.lean) with the previous lemma.
* `xp_integral_expSq`: `integral_fintype_prod_eq_prod` (with `f k z = exp(c k * (z² - 1))`), then
  `QuadMGF.gauss_mgf1` for each factor.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem xp_integrable_expSq1 {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun z : ℝ => Real.exp (c * (z ^ 2 - 1))) (gaussianReal 0 1) := by
  have hc' : c < 1 / 2 := hc
  have h := QuadMGF.gauss_mgf1 c c hc'
  refine Integrable.of_integral_ne_zero ?_
  have e : (fun z : ℝ => Real.exp (c * (z ^ 2 - 1))) = fun z => Real.exp (c * z ^ 2 - c) := by
    funext z; ring_nf
  rw [e, h]
  exact (Real.exp_pos _).ne'

theorem xp_integrable_expSq {K : Type*} [Fintype K] (c : K → ℝ) (hc : ∀ k, c k < 1 / 2) :
    Integrable (fun y : K → ℝ => ∏ k, Real.exp (c k * (y k ^ 2 - 1))) (xpStdPi K) := by
  exact Integrable.fintype_prod (f := fun k z => Real.exp (c k * (z ^ 2 - 1)))
    (fun k => xp_integrable_expSq1 (hc k))

theorem xp_integral_expSq {K : Type*} [Fintype K] (c : K → ℝ) (hc : ∀ k, c k < 1 / 2) :
    ∫ y, ∏ k, Real.exp (c k * (y k ^ 2 - 1)) ∂(xpStdPi K) =
      ∏ k, Real.exp (-(c k + (1 / 2) * Real.log (1 - 2 * c k))) := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : K => gaussianReal 0 1)
    (fun k z => Real.exp (c k * (z ^ 2 - 1)))
  unfold xpStdPi
  rw [h]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  have e : (fun z : ℝ => Real.exp (c k * (z ^ 2 - 1))) = fun z => Real.exp (c k * z ^ 2 - c k) := by
    funext z; ring_nf
  rw [e]
  exact QuadMGF.gauss_mgf1 (c k) (c k) (hc k)

end GwExponent.Algebra
