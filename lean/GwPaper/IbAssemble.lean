-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbCapSplit
import GwPaper.IbCdf
import GwPaper.IbLrBounds
import GwPaper.IbSqTail

/-!
# IbAssemble: `min 1 (capBound n α λ t) ≤ min 1 (capUpper n α λ t J)` (package)

* `ib_bound_mono` (algebra): for `0 ≤ α ≤ 1`, `n > 0`, `m' ≤ m`, `s ≤ s'`:
  `(1-m) + αm + √(α(1-α)) √((s - m²)/n) ≤ (1-m') + αm' + √(α(1-α)) √(s'/n)`
  (`(1-m) + αm = 1 - (1-α)m` is antitone in `m`; `s - m² ≤ s ≤ s'`; `√` monotone).
* `ib_capBound_le'` (= `IbMain.ib_capBound_le`): if `capCond λ t J` fails, `capUpper = 1` and `min 1 _ ≤ 1 = min 1 1`.
  Otherwise (`t ≥ 0`, `λt/4 < (J+1)(J+2)`, `t ≤ J+3`, `λt < (J+2)(J+3)`) apply `ib_bound_mono` with
  `m = capMean = (1 - Qtail) + Λ(t) chiSf 1 t ≥ cdfLo + lrLo · chiSf 1 t = m'` and
  `s = capSq = ibSqInt + Λ(t)² chiSf 1 t ≤ sqUp + lrUp² chiSf 1 t = s'`.

## Proof plan
1. `ib_bound_mono`: `have h1 : (1-m) + α m ≤ (1-m') + α m'` by `nlinarith` (`(1-α)(m - m') ≥ 0`);
   `have h2 : √((s - m²)/n) ≤ √(s'/n)` by `Real.sqrt_le_sqrt` and `div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)`
   with `s - m² ≤ s'` (`sq_nonneg m`, `linarith`); combine with `mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)`; `linarith`.
   (`hn` is not even needed for `div_le_div_of_nonneg_right`; keep it for uniformity.)
2. `ib_capBound_le'` (this script was checked against the sorried lemmas; it compiles):
   ```
   unfold capUpper
   split_ifs with hc
   · obtain ⟨_, ht, hJ1, htJ, hJ2⟩ := hc
     apply min_le_min_left
     unfold capBound
     apply ib_bound_mono hn hα0 hα1
     · rw [ib_capMean_eq' lam ht]
       exact add_le_add (ib_cdfLo_le' lam.2 ht J)
         (mul_le_mul_of_nonneg_right (ib_lrLo_le' lam ht J) (GwQ1.chiSf_nonneg 1 ht))
     · rw [ib_capSq_eq' lam ht]
       exact add_le_add (ib_sqInt_le' lam ht J htJ hJ2)
         (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (GwQ1.ncx2LR_nonneg lam t) (ib_le_lrUp lam ht J hJ1) 2)
           (GwQ1.chiSf_nonneg 1 ht))
   · simp
   ```
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_bound_mono {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m m' s s' : ℝ}
    (hm : m' ≤ m) (hs : s ≤ s') :
    (1 - m) + α * m + Real.sqrt (α * (1 - α)) * Real.sqrt ((s - m ^ 2) / (n : ℝ)) ≤
      (1 - m') + α * m' + Real.sqrt (α * (1 - α)) * Real.sqrt (s' / (n : ℝ)) := by
  have h1 : (1 - m) + α * m ≤ (1 - m') + α * m' := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hm)]
  have h2 : Real.sqrt ((s - m ^ 2) / (n : ℝ)) ≤ Real.sqrt (s' / (n : ℝ)) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    nlinarith [sq_nonneg m]
  have h3 : Real.sqrt (α * (1 - α)) * Real.sqrt ((s - m ^ 2) / (n : ℝ)) ≤
      Real.sqrt (α * (1 - α)) * Real.sqrt (s' / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  linarith

theorem ib_capBound_le' {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (lam : ℝ≥0)
    (t : ℝ) (J : ℕ) :
    min 1 (capBound n α lam t) ≤ min 1 (capUpper n α lam t J) := by
  unfold capUpper
  split_ifs with hc
  · obtain ⟨_, ht, hJ1, htJ, hJ2⟩ := hc
    apply min_le_min_left
    unfold capBound
    apply ib_bound_mono hn hα0 hα1
    · rw [ib_capMean_eq' lam ht]
      exact add_le_add (ib_cdfLo_le' lam.2 ht J)
        (mul_le_mul_of_nonneg_right (ib_lrLo_le' lam ht J) (GwQ1.chiSf_nonneg 1 ht))
    · rw [ib_capSq_eq' lam ht]
      exact add_le_add (ib_sqInt_le' lam ht J htJ hJ2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (GwQ1.ncx2LR_nonneg lam t) (ib_le_lrUp lam ht J hJ1) 2)
          (GwQ1.chiSf_nonneg 1 ht))
  · simp

end GwPaper.Ik
