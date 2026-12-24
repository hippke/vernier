-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGamBasic

/-!
# Cb: basic consequences of `IsMIQField`

Joint measurability of `(θ, ω) ↦ X θ ω`, continuity of paths, Gaussian laws of points and pairs, and the
covariance at equal points (`Rcov (gam 0) = I₄`). These discharge the hypotheses of `cc_radial_moments`
and `cc_pair_cov_le` for `U = X θ`, `U' = X θ'`.

## Proof plan
* `cbTwoF_nonneg`: `Finset.sum_nonneg` + `sq_nonneg`. `cbTwoF_continuous`: `continuous_finset_sum` +
  `continuous_apply` + `pow` (`fun_prop`).
* `cbField_continuous`: `(hX.smooth ω).continuous`.
* `cbField_meas_uncurry`: Mathlib `measurable_uncurry_of_continuous_of_measurable`
  (`hu_cont : ∀ ω, Continuous fun θ => X θ ω` from `cbField_continuous`, `h : ∀ θ, Measurable (X θ)` = `hX.meas`);
  `Θ = Fin 3 → ℝ` is metrizable, second countable, Borel; `V4` is a Borel metrizable space.
  Check the argument order of `Function.uncurry X : Θ × Ω → V4` against the lemma (it uncurries `u : ι → α → β`
  to `ι × α → β`, which matches).
* `cbField_gauss`: `hX.gaussian.hasGaussianLaw_eval θ`.
* `cbField_pair_gauss`: `hX.gaussian.hasGaussianLaw_prodMk` (Mathlib, IsGaussianProcess/Basic.lean).
* `cbField_cov_self`: `hX.cov θ θ i j`, `sub_self`, `cbGam_zero`, then `fin_cases i <;> fin_cases j <;>
  simp [Rcov]` (`Complex.one_re`, `Complex.one_im`).
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbTwoF_nonneg (y : V4) : 0 ≤ twoF y := by
  unfold twoF
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem cbTwoF_continuous : Continuous twoF := by
  unfold twoF
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cbField_continuous (hX : IsMIQField P X) (ω : Ω) : Continuous fun θ => X θ ω := by
  exact (hX.smooth ω).continuous

theorem cbField_meas_uncurry (hX : IsMIQField P X) : Measurable (Function.uncurry X) := by
  exact measurable_uncurry_of_continuous_of_measurable (fun ω => cbField_continuous hX ω) hX.meas

theorem cbField_gauss (hX : IsMIQField P X) (θ : Θ) : HasGaussianLaw (X θ) P := by
  exact hX.gaussian.hasGaussianLaw_eval θ

theorem cbField_pair_gauss (hX : IsMIQField P X) (θ θ' : Θ) :
    HasGaussianLaw (fun ω => (X θ ω, X θ' ω)) P := by
  exact hX.gaussian.hasGaussianLaw_prodMk

theorem cbField_cov_self (hX : IsMIQField P X) (θ : Θ) (i j : Fin 4) :
    ∫ ω, X θ ω i * X θ ω j ∂P = if i = j then 1 else 0 := by
  have h1 : Rcov (gam (θ - θ)) = 1 := by
    rw [sub_self, cbGam_zero]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Rcov]
  rw [hX.cov θ θ i j, h1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end GwPaper.Cr
