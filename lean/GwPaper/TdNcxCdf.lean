-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdNcxProb

/-!
# TdNcxCdf: the CDF of `ncxD d λ` is the series `ncCdf`

`ncxD d λ (-∞, x) = ofReal (1 - Σ' j poisW (λ/2) j · chiSf (d-1+j) x)` for `x ≥ 0` (no condition on `d`).

Proof plan (pattern: `GwQ1.ncx2_Ioi`). Let `μ = (lam : ℝ) / 2 ≥ 0`, `p j = poisW μ j`, `S j = chiSf (d-1+j) x`.
1. `rw [ncxD, Measure.sum_apply _ measurableSet_Iio]`; each term: `Measure.smul_apply`, `td_chi2_Iio_eq _ x hx`,
   `smul_eq_mul`, `← ENNReal.ofReal_mul (GwQ1.poisW_nonneg hμ j)`: the term is `ofReal (p j * (1 - S j))`.
2. `← ENNReal.ofReal_tsum_of_nonneg` (nonneg: `mul_nonneg (poisW_nonneg) (sub_nonneg.2 (td_chiSf_le_one ..))`;
   summable: `((GwQ1.summable_poisW μ).sub (td_summable_ncTerms d lam x lam.2 hx))` after `mul_sub`, `mul_one`).
3. `congr 1`: `Σ' (p j - p j * S j) = Σ' p j - Σ' p j * S j` (`Summable.tsum_sub`) `= 1 - Σ' ...` (`GwQ1.tsum_poisW`);
   `unfold ncCdf`.

* `td_ncCdf_eq_tsum` (for Tf's numerics): `ncCdf d λ x = Σ' j poisW (λ/2) j · (1 - chiSf (d-1+j) x)`, a series of
  NONNEGATIVE terms. At the instance's large non-centralities (`λ` up to ~1050, `ncCdf` down to ~1e-99) the form
  `1 - Σ'` cancels catastrophically (50-digit evaluation returns negative values below 1e-49);
certified upper bounds should use this form (terms `p_j · P(Gamma(d+j) ≤ x/2)`,
  the latter decreasing in `j`, tail bounded by the Poisson tail times the last term). Plan: `unfold ncCdf`;
  `mul_sub, mul_one`, `Summable.tsum_sub (GwQ1.summable_poisW _) (td_summable_ncTerms d lam x hlam hx)`,
  `GwQ1.tsum_poisW`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ncCdf_eq_tsum (d : ℕ) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    ncCdf d lam x = ∑' j : ℕ, GwQ1.poisW (lam / 2) j * (1 - GwQ1.chiSf (d - 1 + j) x) := by
  have hsum := td_summable_ncTerms d lam x hlam hx
  unfold ncCdf
  simp only [mul_sub, mul_one]
  rw [Summable.tsum_sub (GwQ1.summable_poisW _) hsum, GwQ1.tsum_poisW]

theorem td_ncxD_Iio_eq (d : ℕ) (lam : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) :
    ncxD d lam (Set.Iio x) = ENNReal.ofReal (ncCdf d lam x) := by
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hnn : ∀ j : ℕ, 0 ≤ GwQ1.poisW ((lam : ℝ) / 2) j * (1 - GwQ1.chiSf (d - 1 + j) x) :=
    fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (sub_nonneg.2 (td_chiSf_le_one _ x hx))
  have hsum : Summable (fun j : ℕ => GwQ1.poisW ((lam : ℝ) / 2) j * (1 - GwQ1.chiSf (d - 1 + j) x)) := by
    refine ((GwQ1.summable_poisW ((lam : ℝ) / 2)).sub (td_summable_ncTerms d lam x lam.2 hx)).congr
      (fun j => ?_)
    ring
  rw [ncxD, Measure.sum_apply _ measurableSet_Iio, td_ncCdf_eq_tsum d lam x lam.2 hx,
    ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  refine tsum_congr fun j => ?_
  rw [smul_apply, td_chi2_Iio_eq (d - 1 + j) x hx, smul_eq_mul,
    ENNReal.ofReal_mul (GwQ1.poisW_nonneg hμ j)]

end GwPaper.Ct
