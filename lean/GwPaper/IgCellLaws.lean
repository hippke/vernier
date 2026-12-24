-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgDefs

/-!
# Sub-part Ig, package IgCellLaws: one-cell facts for the exact global power of the max test

* `ig_Qtail_nonneg`, `ig_Qtail_le_one`: `0 ≤ Q(t;λ) ≤ 1` (`Q = GwQ1.Qtail`, the tail `P(ncx2 λ > t)`).
* `ig_ncx2_Iic`: `ncx2 λ (Iic t) = ofReal (1 - Q(t;λ))`.
* `ig_chi2_Iic`: `chi2 1 (Iic t) = ofReal (1 - chiSf 1 t)`.
* `ig_Bnd_le_one`: `Bnd J t λ ≤ 1`.
* `ig_keep_nonneg`, `ig_keep_le_one`: `0 ≤ igKeep N t ≤ 1`.

## Proof plan
* `ig_Qtail_nonneg`: `unfold GwQ1.Qtail; exact tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg (by positivity) j)
  (GwQ1.chiSf_nonneg _ ht)`.
* `ig_Qtail_le_one`: `have h := GwQ1.ncx2_Ioi lam ht` and `prob_le_one (μ := GwQ1.ncx2 lam) (s := Set.Ioi t)`;
  rewrite to `ENNReal.ofReal (Qtail t lam) ≤ 1`, then `ENNReal.ofReal_le_one.1`.
* `ig_ncx2_Iic`: `rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, GwQ1.ncx2_Ioi lam ht,
  ENNReal.ofReal_sub _ (ig_Qtail_nonneg ht lam.2), ENNReal.ofReal_one]` (pattern: `hI` inside
  `GwQ1.maxTest_size_exact`, `GwQ1/MaxTest.lean`).
* `ig_chi2_Iic`: exactly `hI` of `GwQ1.maxTest_size_exact` (`GwQ1.chi2_Ioi 1 ht`, `GwQ1.chiSf_nonneg 1 ht`).
* `ig_Bnd_le_one`: `(GwQ1.Bnd_le_Qtail J ht lam.2).trans (ig_Qtail_le_one lam ht)`.
* `ig_keep_nonneg`, `ig_keep_le_one`: `unfold igKeep`; with `h1 := GwQ1.chiSf_le_one 1 ht`, `h0 := GwQ1.chiSf_nonneg 1 ht`:
  `pow_nonneg (by linarith) _` and `pow_le_one₀ (by linarith) (by linarith)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ig_Qtail_nonneg {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ GwQ1.Qtail t lam := by
  unfold GwQ1.Qtail
  exact tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg (by linarith) j) (GwQ1.chiSf_nonneg _ ht)

theorem ig_Qtail_le_one (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : GwQ1.Qtail t lam ≤ 1 := by
  have h := GwQ1.ncx2_Ioi lam ht
  have h1 : GwQ1.ncx2 lam (Set.Ioi t) ≤ 1 := prob_le_one
  rw [h] at h1
  exact ENNReal.ofReal_le_one.1 h1

theorem ig_ncx2_Iic (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.ncx2 lam (Set.Iic t) = ENNReal.ofReal (1 - GwQ1.Qtail t lam) := by
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, GwQ1.ncx2_Ioi lam ht,
    ENNReal.ofReal_sub _ (ig_Qtail_nonneg ht (NNReal.coe_nonneg lam)), ENNReal.ofReal_one]

theorem ig_chi2_Iic {t : ℝ} (ht : 0 ≤ t) :
    GwQ1.chi2 1 (Set.Iic t) = ENNReal.ofReal (1 - GwQ1.chiSf 1 t) := by
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, GwQ1.chi2_Ioi 1 ht,
    ENNReal.ofReal_sub _ (GwQ1.chiSf_nonneg 1 ht), ENNReal.ofReal_one]

theorem ig_Bnd_le_one (J : ℕ) (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : GwQ1.Bnd J t lam ≤ 1 := by
  exact (GwQ1.Bnd_le_Qtail J ht lam.2).trans (ig_Qtail_le_one lam ht)

theorem ig_keep_nonneg (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ igKeep N t := by
  have h1 := GwQ1.chiSf_le_one 1 ht
  unfold igKeep
  exact pow_nonneg (by linarith) _

theorem ig_keep_le_one (N : ℕ) {t : ℝ} (ht : 0 ≤ t) : igKeep N t ≤ 1 := by
  have h1 := GwQ1.chiSf_le_one 1 ht
  have h0 := GwQ1.chiSf_nonneg 1 ht
  unfold igKeep
  exact pow_le_one₀ (by linarith) (by linarith)

end GwPaper.Ik
