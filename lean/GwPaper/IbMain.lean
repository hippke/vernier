-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IbAssemble

/-!
# Ib (group Ik): explicit finite bounds for the capped-bound ingredients

Interface of sub-part Ib (frozen; proofs in `GwPaper/Ib*.lean`, see the design notes of part Ib).
For the one-cell likelihood ratio `Λ = ncx2LR λ` of `ncx2 λ` against `chi4`:
* `ib_lr_series`: `Λ(y) = e^{-λ/2} Σ_j (λy/4)^j/(j!(j+1)!)` for `y ≥ 0`;
* `ib_lr_bounds`: `lrLo λ t J ≤ Λ(t) ≤ lrUp λ t J` (truncation plus geometric tail);
* `ib_capMean_eq`, `ib_capSq_eq`: the cap at `t` splits `E₀ w` and `E₀ w²` at `y = t`
  (`Λ` increasing): `capMean = (1 - Qtail t λ) + Λ(t) chiSf 1 t`, `capSq = ∫_{y≤t} Λ² dchi4 + Λ(t)² chiSf 1 t`;
* `ib_cdfLo_le`: `cdfLo λ t J ≤ 1 - Qtail t λ`;
* `ib_sqInt_le`: `∫_{y≤t} Λ² dchi4 ≤ sqUp λ t J` (Cauchy square of the series, `∫_{y≤t} yⁿ dchi4 =
  2ⁿ (n+1)! (1 - chiSf (n+1) t)`, tail bound);
* `ib_capBound_le`: `min 1 (capBound n α λ t) ≤ min 1 (capUpper n α λ t J)` for all `t`, `J` (`0 ≤ α ≤ 1`).
Also `ib_Qtail_le` (`Qtail t λ ≤ 1 - cdfLo λ t J`), used by Id for upper bounds of detection probabilities.

## Proof plan (packageevery theorem is one package lemma)
* `ib_lr_series`: `ib_lrSeries_eq lam hy` (`IbLrSeries`; `ibA` unfolds by `rfl`, so `exact` works, else `simp only [ibA]`).
* `ib_lr_bounds`: `⟨ib_lrLo_le' lam ht J, ib_le_lrUp lam ht J hJ⟩` (`IbLrBounds`).
* `ib_capMean_eq`: `ib_capMean_eq' lam ht`; `ib_capSq_eq`: `ib_capSq_eq' lam ht` (`IbCapSplit`; `ibSqInt` is `rfl`).
* `ib_cdfLo_le`: `ib_cdfLo_le' hlam ht J`; `ib_Qtail_le`: `ib_Qtail_le' hlam ht J` (`IbCdf`).
* `ib_sqInt_le`: `ib_sqInt_le' lam ht J htJ hJ` (`IbSqTail`).
* `ib_capBound_le`: `ib_capBound_le' hn hα0 hα1 lam t J` (`IbAssemble`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- Series form of the one-cell likelihood ratio. -/
theorem ib_lr_series (lam : ℝ≥0) {y : ℝ} (hy : 0 ≤ y) :
    GwQ1.ncx2LR lam y = Real.exp (-((lam : ℝ) / 2)) *
      ∑' j : ℕ, ((lam : ℝ) * y / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
  exact ib_lrSeries_eq lam hy

/-- Truncation bounds of the likelihood ratio at the cap point. -/
theorem ib_lr_bounds (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (J : ℕ)
    (hJ : (lam : ℝ) * t / 4 < ((J : ℝ) + 1) * ((J : ℝ) + 2)) :
    lrLo lam t J ≤ GwQ1.ncx2LR lam t ∧ GwQ1.ncx2LR lam t ≤ lrUp lam t J := by
  exact ⟨ib_lrLo_le' lam ht J, ib_le_lrUp lam ht J hJ⟩

/-- `E₀ w` split at the cap point. -/
theorem ib_capMean_eq (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    capMean lam t = (1 - GwQ1.Qtail t lam) + GwQ1.ncx2LR lam t * GwQ1.chiSf 1 t := by
  exact ib_capMean_eq' lam ht

/-- `E₀ w²` split at the cap point. -/
theorem ib_capSq_eq (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    capSq lam t = (∫ y in Set.Iic t, (GwQ1.ncx2LR lam y) ^ 2 ∂GwQ2.chi4) +
      (GwQ1.ncx2LR lam t) ^ 2 * GwQ1.chiSf 1 t := by
  exact ib_capSq_eq' lam ht

/-- Truncated lower bound of the non-central CDF. -/
theorem ib_cdfLo_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (J : ℕ) :
    cdfLo lam t J ≤ 1 - GwQ1.Qtail t lam := by
  exact ib_cdfLo_le' hlam ht J

/-- The same as an upper bound of the non-central tail. -/
theorem ib_Qtail_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (J : ℕ) :
    GwQ1.Qtail t lam ≤ 1 - cdfLo lam t J := by
  exact ib_Qtail_le' hlam ht J

/-- Upper bound of the truncated second moment. -/
theorem ib_sqInt_le (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) (htJ : t ≤ (J : ℝ) + 3)
    (hJ : (lam : ℝ) * t < ((J : ℝ) + 2) * ((J : ℝ) + 3)) :
    (∫ y in Set.Iic t, (GwQ1.ncx2LR lam y) ^ 2 ∂GwQ2.chi4) ≤ sqUp lam t J := by
  exact ib_sqInt_le' lam ht J htJ hJ

/-- **Explicit upper bound of the capped bound.** -/
theorem ib_capBound_le {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (lam : ℝ≥0)
    (t : ℝ) (J : ℕ) :
    min 1 (capBound n α lam t) ≤ min 1 (capUpper n α lam t J) := by
  exact ib_capBound_le' hn hα0 hα1 lam t J

end GwPaper.Ik
