-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs

/-!
# IbCdf: truncated lower bound of the non-central CDF (package)

`Qtail t λ = Σ_j p_j(λ/2) chiSf (j+1) t` and `Σ_j p_j = 1` (`GwQ1.tsum_poisW`), so
`1 - Qtail t λ = Σ_j p_j(λ/2) (1 - chiSf (j+1) t)`, a series of nonnegative terms (`chiSf ≤ 1` for `t ≥ 0`).
* `ib_one_sub_chiSf_nonneg`: `0 ≤ 1 - chiSf n t` (`t ≥ 0`);
* `ib_summable_cdf_terms`: the terms are summable;
* `ib_one_sub_Qtail`: the series identity;
* `ib_cdfLo_le'`: `cdfLo λ t J ≤ 1 - Qtail t λ` (= `IbMain.ib_cdfLo_le`);
* `ib_Qtail_le'`: `Qtail t λ ≤ 1 - cdfLo λ t J` (= `IbMain.ib_Qtail_le`).

## Proof plan
1. `ib_one_sub_chiSf_nonneg`: `sub_nonneg.2 (GwQ1.chiSf_le_one n ht)`.
2. `ib_summable_cdf_terms`: `(GwQ1.summable_poisW (lam/2)).of_nonneg_of_le` with the bound
   `p_j (1 - S) ≤ p_j` (`mul_le_of_le_one_right (poisW_nonneg _ _)`, `1 - S ≤ 1` from `chiSf_nonneg`).
3. `ib_one_sub_Qtail`: `unfold GwQ1.Qtail`; `simp_rw [mul_sub, mul_one]`;
   `(GwQ1.summable_poisW _).tsum_sub (GwQ1.summable_tail_terms ht hlam)` (`Summable.tsum_sub`), `GwQ1.tsum_poisW`.
4. `ib_cdfLo_le'`: `unfold cdfLo; rw [ib_one_sub_Qtail hlam ht]`;
   `Summable.sum_le_tsum (range J) (fun j _ => term_nonneg) (ib_summable_cdf_terms hlam ht)`.
5. `ib_Qtail_le'`: `linarith [ib_cdfLo_le' hlam ht J]`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_one_sub_chiSf_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - GwQ1.chiSf n t := by
  exact sub_nonneg.2 (GwQ1.chiSf_le_one n ht)

theorem ib_summable_cdf_terms {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => GwQ1.poisW (lam / 2) j * (1 - GwQ1.chiSf (j + 1) t)) := by
  have hμ : 0 ≤ lam / 2 := by linarith
  refine (GwQ1.summable_poisW (lam / 2)).of_nonneg_of_le
    (fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (ib_one_sub_chiSf_nonneg (j + 1) ht)) (fun j => ?_)
  have h1 : 1 - GwQ1.chiSf (j + 1) t ≤ 1 := by linarith [GwQ1.chiSf_nonneg (j + 1) ht]
  exact mul_le_of_le_one_right (GwQ1.poisW_nonneg hμ j) h1

theorem ib_one_sub_Qtail {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    1 - GwQ1.Qtail t lam = ∑' j : ℕ, GwQ1.poisW (lam / 2) j * (1 - GwQ1.chiSf (j + 1) t) := by
  unfold GwQ1.Qtail
  have e : (fun j : ℕ => GwQ1.poisW (lam / 2) j * (1 - GwQ1.chiSf (j + 1) t)) =
      fun j : ℕ => GwQ1.poisW (lam / 2) j - GwQ1.poisW (lam / 2) j * GwQ1.chiSf (j + 1) t := by
    funext j; ring
  rw [e, (GwQ1.summable_poisW (lam / 2)).tsum_sub (GwQ1.summable_tail_terms ht hlam), GwQ1.tsum_poisW]

theorem ib_cdfLo_le' {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (J : ℕ) :
    cdfLo lam t J ≤ 1 - GwQ1.Qtail t lam := by
  have hμ : 0 ≤ lam / 2 := by linarith
  unfold cdfLo
  rw [ib_one_sub_Qtail hlam ht]
  exact Summable.sum_le_tsum (range J)
    (fun j _ => mul_nonneg (GwQ1.poisW_nonneg hμ j) (ib_one_sub_chiSf_nonneg (j + 1) ht))
    (ib_summable_cdf_terms hlam ht)

theorem ib_Qtail_le' {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (J : ℕ) :
    GwQ1.Qtail t lam ≤ 1 - cdfLo lam t J := by
  linarith [ib_cdfLo_le' hlam ht J]

end GwPaper.Ik
