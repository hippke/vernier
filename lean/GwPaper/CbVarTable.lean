-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cb: replacing the overlap moments by the table `μ̂` in the variance bound

If all chaos coefficients and the tail coefficient are non-negative and `ov m ≤ μ̂ m` for `1 ≤ m ≤ M1 + 1`,
then `Σ_{m≤M1} c_m ov_m + t ov_{M1+1} ≤ varBound h M1 μ̂`. (The tail coefficient
`t = radSecond h - radMean h² - Σ c_m` is non-negative by Bessel, `cc_bessel`; the caller supplies it.)
Note: the monotonicity `μ̂_{M1+1} ≤ μ̂_m` of the frozen interface is NOT needed: the tail of
`cc_pair_cov_le` already carries `|γ|^{2(M1+1)}`, whose average is `ovMom (M1+1)`.

## Proof plan
* `cbChaosCoef_nonneg`: `div_nonneg (sq_nonneg _) (by positivity)` (`(m : ℝ) + 1 > 0`).
* `cbVar_table`: unfold `varBound`; `add_le_add`; first summand `Finset.sum_le_sum` with
  `mul_le_mul_of_nonneg_left (hov m (Icc 1 M1 ⊆ Icc 1 (M1+1))) (hc m)`; second
  `mul_le_mul_of_nonneg_left (hov (M1+1) (by simp)) htail`. (`Finset.mem_Icc`, `omega`.)
-/

open MeasureTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbChaosCoef_nonneg (h : ℝ → ℝ) (m : ℕ) : 0 ≤ chaosCoef h m := by
  unfold chaosCoef
  exact div_nonneg (sq_nonneg _) (by positivity)

theorem cbVar_table {h : ℝ → ℝ} {M1 : ℕ} {μhat ov : ℕ → ℝ}
    (htail : 0 ≤ radSecond h - radMean h ^ 2 - ∑ m ∈ Finset.Icc 1 M1, chaosCoef h m)
    (hov : ∀ m ∈ Finset.Icc 1 (M1 + 1), ov m ≤ μhat m) :
    ∑ m ∈ Finset.Icc 1 M1, chaosCoef h m * ov m +
        (radSecond h - radMean h ^ 2 - ∑ m ∈ Finset.Icc 1 M1, chaosCoef h m) * ov (M1 + 1) ≤
      varBound h M1 μhat := by
  unfold varBound
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun m hm => ?_
    have hm' : m ∈ Finset.Icc 1 (M1 + 1) := by
      rw [Finset.mem_Icc] at hm ⊢
      omega
    exact mul_le_mul_of_nonneg_left (hov m hm') (cbChaosCoef_nonneg h m)
  · exact mul_le_mul_of_nonneg_left (hov (M1 + 1) (by simp)) htail

end GwPaper.Cr
