-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDens1
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Part Xp: likelihood ratio of `N(m, I_K)` against `N(0, I_K)` (package `XpDensPi`)

Source: `CROSSCORR.md` sect. 2 Step 2 (likelihood ratio of independent coordinates).

* `xp_shiftPi_eq_withDensity`: `N(m, I) = N(0, I).withDensity (ofReal ∘ xpLR m)`.
  Plan: `Measure.pi_eq` (the right side is a measure on `K → ℝ`; check it on boxes `Set.univ.pi s`):
  `withDensity_apply _ (MeasurableSet.univ_pi hs)`, rewrite the restricted lintegral as
  `∫⁻ y, ∏ k, (s k).indicator (fun t => ofReal (exp (m k * t - m k ^ 2 / 2))) (y k) ∂(xpStdPi K)`
  (`lintegral_indicator`, `Set.indicator` of a box = product of indicators: `Set.indicator_univ_pi`-style, prove by
  `by_cases` / `Finset.prod_eq_zero`), `ENNReal.ofReal_prod_of_nonneg` to split `ofReal (∏ …)`. Then the coordinate
  projections are independent under `Measure.pi` (`ProbabilityTheory.iIndepFun_pi`), so
  `ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun` (Probability/Independence/Integration.lean) gives
  the product of one-dimensional lintegrals, each equal to `(gaussianReal (m k) 1) (s k)` by
  `xp_gaussianReal_shift_eq` and `withDensity_apply`. `SigmaFinite`: all measures are probability measures.
* `xp_integrable_LR`: `Integrable (xpLR m) (xpStdPi K)`: `Integrable.fintype_prod` with `xp_integrable_exp_lin`.
* `xp_integral_shiftPi`: `∫ G dN(m, I) = ∫ G · xpLR m dN(0, I)` for bounded measurable `G`.
  Plan: rewrite with `xp_shiftPi_eq_withDensity`, then `integral_withDensity_eq_integral_toReal_smul` (or the `ofReal`
  variant `integral_withDensity_eq_integral_smul` after `ENNReal.ofReal` ↦ `NNReal` via `Real.toNNReal`), with
  `ENNReal.toReal_ofReal (xpLR nonneg)`, `smul_eq_mul`, `mul_comm`. Measurability of the density: `by fun_prop`
  (`xpLR` is a finite product of continuous functions; `unfold xpLR`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The likelihood ratio is nonnegative. -/
private lemma xpLR_nonneg {K : Type*} [Fintype K] (m y : K → ℝ) : 0 ≤ xpLR m y :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

/-- The likelihood ratio is measurable. -/
private lemma xpLR_measurable {K : Type*} [Fintype K] (m : K → ℝ) : Measurable (xpLR m) := by
  unfold xpLR
  fun_prop

theorem xp_shiftPi_eq_withDensity {K : Type*} [Fintype K] (m : K → ℝ) :
    xpShiftPi m = (xpStdPi K).withDensity (fun y => ENNReal.ofReal (xpLR m y)) := by
  have h : ∀ y : K → ℝ, ENNReal.ofReal (xpLR m y)
      = ∏ k, ENNReal.ofReal (Real.exp (m k * y k - m k ^ 2 / 2)) := fun y =>
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le
  simp_rw [h]
  unfold xpShiftPi xpStdPi
  have hpi := TauCeti.pi_withDensity (fun _ : K => gaussianReal 0 1)
    (f := fun k (t : ℝ) => ENNReal.ofReal (Real.exp (m k * t - m k ^ 2 / 2))) (fun k => by fun_prop)
  rw [← hpi]
  congr 1
  funext k
  exact xp_gaussianReal_shift_eq (m k)

theorem xp_integrable_LR {K : Type*} [Fintype K] (m : K → ℝ) :
    Integrable (xpLR m) (xpStdPi K) := by
  unfold xpLR xpStdPi
  exact Integrable.fintype_prod (f := fun k (t : ℝ) => Real.exp (m k * t - m k ^ 2 / 2))
    fun k => xp_integrable_exp_lin (m k)

theorem xp_integral_shiftPi {K : Type*} [Fintype K] (m : K → ℝ) (G : (K → ℝ) → ℝ)
    (hG : Measurable G) (hGb : ∀ y, |G y| ≤ 1) :
    ∫ y, G y ∂(xpShiftPi m) = ∫ y, G y * xpLR m y ∂(xpStdPi K) := by
  rw [xp_shiftPi_eq_withDensity]
  change ∫ y, G y ∂((xpStdPi K).withDensity (ENNReal.ofReal ∘ xpLR m)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (xpLR_measurable m))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (xpLR_nonneg m y), smul_eq_mul]
  ring

end GwExponent.Algebra
