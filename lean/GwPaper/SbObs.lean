-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbObs: the U4 obstacle profile `obsF t y = log(y/t)/2 + 1/t - 1/y` for `t > 0`

Source: the U4 smooth-cap notes, sect. 3 (`H(y) = Λ₄(t) + s[ln(y/t)/2 + 1/t - 1/y]`,
`H(y) - Λ₄(t) ≤ s(y-t)(t+2)/(2t²)` from `ln u ≤ u - 1`).

## Proof plan
* `sbObsF_self`: `div_self`, `Real.log_one`, `sub_self`; `simp [obsF, ht.ne']`.
* `sbObsF_hasDerivAt`: `log (y/t) = log y - log t` near `y > 0` is not needed: use
  `((Real.hasDerivAt_log (div_pos hy ht).ne').comp y ((hasDerivAt_id y).div_const t)).div_const 2`
  plus `(hasDerivAt_inv hy.ne').neg` (`1/y = y⁻¹`), constant `1/t`; then `field_simp; ring` on the derivative
  value `(1/(y/t)) * (1/t) / 2 + 1/y² = (y+2)/(2y²)` (`HasDerivAt.congr_deriv`).
* `sbObsF_nonneg`: monotone on `Ici t` (`monotoneOn_of_deriv_nonneg (convex_Ici t)`, derivative
  `(y+2)/(2y²) ≥ 0`) and `sbObsF_self`.
* `sbObsF_le`: `Real.log_le_sub_one_of_pos (div_pos ..)` gives `log(y/t) ≤ (y-t)/t`; and
  `1/t - 1/y = (y-t)/(t y) ≤ (y-t)/t²` (`div_le_div_of_nonneg_left`, `t ≤ y`). Sum:
  `(y-t)/(2t) + (y-t)/t² = (y-t)(t+2)/(2t²)` (`field_simp; ring` / `nlinarith`).
* `sbObsF_continuousOn`: `ContinuousOn` on `Ioi 0` from `Real.continuousOn_log.comp`, `continuousOn_inv₀`
  (all denominators nonzero there) — or from `sbObsF_hasDerivAt` pointwise (`HasDerivAt.continuousAt.continuousWithinAt`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbObsF_self {t : ℝ} (ht : 0 < t) : obsF t t = 0 := by
  unfold obsF
  rw [div_self ht.ne', Real.log_one]
  ring

theorem sbObsF_hasDerivAt {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (obsF t) ((y + 2) / (2 * y ^ 2)) y := by
  have hy' : y ≠ 0 := hy.ne'
  have ht' : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun x : ℝ => x / t) (1 / t) y := (hasDerivAt_id' y).div_const t
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x / t)) ((1 / t) / (y / t)) y :=
    h1.log (div_ne_zero hy' ht')
  have h3 : HasDerivAt (fun x : ℝ => Real.log (x / t) / 2) ((1 / t) / (y / t) / 2) y :=
    h2.div_const 2
  have h4 : HasDerivAt (fun x : ℝ => 1 / x)
      ((0 * y - 1 * 1) / y ^ 2) y :=
    (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) hy'
  have h5 := (h3.add_const (1 / t)).sub h4
  unfold obsF
  convert h5 using 1
  field_simp
  ring

theorem sbObsF_nonneg {t y : ℝ} (ht : 0 < t) (hty : t ≤ y) : 0 ≤ obsF t y := by
  have hy : 0 < y := lt_of_lt_of_le ht hty
  have hlog : 1 - (y / t)⁻¹ ≤ Real.log (y / t) := Real.one_sub_inv_le_log_of_pos (div_pos hy ht)
  rw [inv_div] at hlog
  have hyt : t / y ≤ 1 := (div_le_one₀ hy).mpr hty
  have hinv : 1 / y ≤ 1 / t := one_div_le_one_div_of_le ht hty
  unfold obsF
  linarith

theorem sbObsF_le {t y : ℝ} (ht : 0 < t) (hty : t ≤ y) :
    obsF t y ≤ (y - t) * (t + 2) / (2 * t ^ 2) := by
  have hy : 0 < y := lt_of_lt_of_le ht hty
  have ht' : t ≠ 0 := ht.ne'
  have hy' : y ≠ 0 := hy.ne'
  have hlog : Real.log (y / t) ≤ y / t - 1 := Real.log_le_sub_one_of_pos (div_pos hy ht)
  have key : (y - t) * (t + 2) / (2 * t ^ 2) - ((y / t - 1) / 2 + 1 / t - 1 / y)
      = (y - t) ^ 2 / (t ^ 2 * y) := by
    field_simp
    ring
  have hnn : 0 ≤ (y - t) ^ 2 / (t ^ 2 * y) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hy.le)
  unfold obsF
  linarith

theorem sbObsF_continuousOn {t : ℝ} (ht : 0 < t) : ContinuousOn (obsF t) (Set.Ioi 0) := by
  intro y hy
  exact (sbObsF_hasDerivAt ht (Set.mem_Ioi.mp hy)).continuousAt.continuousWithinAt

end GwPaper.Sg
