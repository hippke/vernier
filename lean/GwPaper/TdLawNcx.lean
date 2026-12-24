-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdGaussSq
import GwPaper.TdNcxCharFun

/-!
# TdLawNcx: `‖Z + m‖²` for `Z` standard Gaussian in `ℝ^{2d}` has law `ncxD d ‖m‖²`

* `td_law_sumsq` (coordinates): the law of `Σ_{k<2d} (X_k + a_k)²`, `X_k` iid `N(0,1)`, `Σ a_k² = λ`, is `ncxD d λ`;
* `td_law_norm_sq`: `(stdGaussian ℝ^{2d}).map (z ↦ ‖z + m‖²) = ncxD d λ` for `‖m‖² = λ`.

Source: `GwQ1.law_sumsq_eq_ncx2`, `GwQ1.law_norm_sq_add_eq_ncx2` (GwQ4/Gauss.lean), the case `d = 2`; copy.

Proof plan.
* `td_law_sumsq`: `haveI := td_ncxD_prob d lam`; the pushforward is a probability measure
  (`Measure.isProbabilityMeasure_map` with `hmeas.aemeasurable`, `hmeas` by `fun_prop`);
  `Measure.ext_of_charFun`; `funext t`; `rw [td_charFun_sumsq_even, td_charFun_ncxD d hd, hlam]`.
* `td_law_norm_sq`: `rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]`; the composite is
  `fun x => Σ_k (x k + m k)^2` (`funext x; simp [EuclideanSpace.real_norm_sq_eq]`); then `td_law_sumsq d hd
  (fun k => m k) lam (by rw [← hm, EuclideanSpace.real_norm_sq_eq])`.
-/

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_law_sumsq (d : ℕ) (hd : 1 ≤ d) (a : Fin (2 * d) → ℝ) (lam : ℝ≥0)
    (hlam : ∑ k, a k ^ 2 = lam) :
    (Measure.pi fun _ : Fin (2 * d) => gaussianReal 0 1).map (fun x => ∑ k, (x k + a k) ^ 2) =
      ncxD d lam := by
  have hmeas : Measurable fun x : Fin (2 * d) → ℝ => ∑ k, (x k + a k) ^ 2 := by fun_prop
  have := td_ncxD_prob d lam
  apply Measure.ext_of_charFun
  funext t
  rw [td_charFun_sumsq_even, td_charFun_ncxD d hd, hlam]

theorem td_law_norm_sq (d : ℕ) (hd : 1 ≤ d) (m : EuclideanSpace ℝ (Fin (2 * d))) (lam : ℝ≥0)
    (hm : ‖m‖ ^ 2 = lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin (2 * d)))).map (fun z => ‖z + m‖ ^ 2) = ncxD d lam := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun z : EuclideanSpace ℝ (Fin (2 * d)) => ‖z + m‖ ^ 2) ∘ (WithLp.toLp 2)) =
      fun x : Fin (2 * d) → ℝ => ∑ k, (x k + m k) ^ 2 := by
    funext x
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]
  exact td_law_sumsq d hd (fun k => m k) lam (by rw [← hm, EuclideanSpace.real_norm_sq_eq])

end GwPaper.Ct
