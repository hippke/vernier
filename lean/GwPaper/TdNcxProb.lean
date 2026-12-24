-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdChiTail

/-!
# TdNcxProb: `ncxD d λ` is a probability measure; `ncxD 2 = ncx2`; the CDF series is summable, in `[0,1]`

`ncxD d λ = Σ_j ofReal (poisW (λ/2) j) • chi2 (d - 1 + j)` (CtDefs), `ncCdf d λ x = 1 - Σ' j poisW (λ/2) j ·
chiSf (d-1+j) x`.

Proof plan.
* `td_ncxD_prob`: copy the instance `IsProbabilityMeasure (GwQ1.ncx2 lam)` (GwQ1/Noncentral.lean): `constructor`,
  `rw [ncxD, Measure.sum_apply _ MeasurableSet.univ]`, `simp only [smul_apply, measure_univ, smul_eq_mul,
  mul_one]`, `← ENNReal.ofReal_tsum_of_nonneg (GwQ1.poisW_nonneg hμ) (GwQ1.summable_poisW _)`, `GwQ1.tsum_poisW`,
  `ENNReal.ofReal_one` (`hμ : 0 ≤ (lam : ℝ) / 2` by `positivity`). Downstream files use it as
  `haveI := td_ncxD_prob d lam` (it is a theorem, not an instance, so that the statement stays frozen).
* `td_ncxD_two_eq`: `unfold ncxD GwQ1.ncx2`; `congr 1; funext j`; `2 - 1 + j = j + 1` by `omega`
  (`show (2 - 1 + j) = j + 1 by omega ▸ rfl` or `rw [show 2 - 1 + j = j + 1 by omega]`).
* `td_summable_ncTerms`: as `GwQ1.summable_tail_terms`: `(GwQ1.summable_poisW _).of_nonneg_of_le` with
  `0 ≤ poisW · chiSf` (`GwQ1.poisW_nonneg`, `GwQ1.chiSf_nonneg _ hx`) and `poisW · chiSf ≤ poisW`
  (`td_chiSf_le_one`, `mul_le_of_le_one_right`).
* `td_ncCdf_bounds`: let `T = Σ' j, poisW (lam/2) j * chiSf (d-1+j) x`. `0 ≤ T` by `tsum_nonneg`; `T ≤ Σ' poisW = 1` by
  `Summable.tsum_le_tsum` (`td_summable_ncTerms`, `GwQ1.summable_poisW`) and `GwQ1.tsum_poisW`; then
  `ncCdf = 1 - T` (`unfold ncCdf`) and `constructor <;> linarith`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ncxD_prob (d : ℕ) (lam : ℝ≥0) : IsProbabilityMeasure (ncxD d lam) := by
  constructor
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  rw [ncxD, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (GwQ1.poisW_nonneg hμ) (GwQ1.summable_poisW _),
    GwQ1.tsum_poisW, ENNReal.ofReal_one]

theorem td_ncxD_two_eq (lam : ℝ≥0) : ncxD 2 lam = GwQ1.ncx2 lam := by
  have h : ∀ j : ℕ, 2 - 1 + j = j + 1 := fun j => by omega
  unfold ncxD GwQ1.ncx2
  simp only [h]

theorem td_summable_ncTerms (d : ℕ) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    Summable (fun j : ℕ => GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x) := by
  have hμ : 0 ≤ lam / 2 := div_nonneg hlam (by norm_num)
  refine (GwQ1.summable_poisW (lam / 2)).of_nonneg_of_le
    (fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (GwQ1.chiSf_nonneg _ hx)) (fun j => ?_)
  calc GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x
      ≤ GwQ1.poisW (lam / 2) j * 1 :=
        mul_le_mul_of_nonneg_left (td_chiSf_le_one _ x hx) (GwQ1.poisW_nonneg hμ j)
    _ = GwQ1.poisW (lam / 2) j := mul_one _

theorem td_ncCdf_bounds (d : ℕ) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ ncCdf d lam x ∧ ncCdf d lam x ≤ 1 := by
  have hμ : 0 ≤ lam / 2 := div_nonneg hlam (by norm_num)
  have hT0 : 0 ≤ ∑' j : ℕ, GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x :=
    tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (GwQ1.chiSf_nonneg _ hx)
  have hT1 : ∑' j : ℕ, GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x ≤ 1 := by
    have h := Summable.tsum_le_tsum (fun j => ?_) (td_summable_ncTerms d lam x hlam hx)
      (GwQ1.summable_poisW (lam / 2))
    · rwa [GwQ1.tsum_poisW] at h
    · calc GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x
          ≤ GwQ1.poisW (lam / 2) j * 1 :=
            mul_le_mul_of_nonneg_left (td_chiSf_le_one _ x hx) (GwQ1.poisW_nonneg hμ j)
        _ = GwQ1.poisW (lam / 2) j := mul_one _
  unfold ncCdf
  constructor <;> linarith

end GwPaper.Ct
