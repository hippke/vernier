-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxRateMono
import GwPaper.MxV1Lo
import GwPaper.MxV1Hi
import GwPaper.MxV2Lo
import GwPaper.MxV2Hi

/-!
# MxVdelta — the thresholds v_1 and v_2 (target 3)

**Statement.** The root `v_1 > 4` of `I(v) = log 3` lies in `(9.765, 9.775)` (so `v_1 = 9.77` to two decimals,
mpmath: 9.76884), and the root `v_2 > 4` of `I(v) = log 5` lies in `(11.405, 11.415)` (`v_2 = 11.41`, mpmath:
11.41255). **The paper's `v_1 = 9.78` is a rounding error** (it should read 9.77).

**Proof plan.**
* `mx_chiRate_lt_log_iff`: for `a > 0`, `c > 0`: `chiRate a < log c ↔ exp((a-4)/2) < c (a/4)^2`:
  unfold `chiRate`; `(a-4)/2 - 2 log(a/4) < log c ↔ (a-4)/2 < log c + 2 log(a/4) = log (c (a/4)^2)`
  (`Real.log_mul`, `Real.log_pow`), and `Real.lt_log_iff_exp_lt` (positivity). Same for `>`.
* `mx_v1_interval`: from the leaves `I(9.765) < log 3 = I(v)` and `I(v) = log 3 < I(9.775)`; conclude with
  `mx_chiRate_strictMonoOn.lt_iff_lt` (all points in `Ici 4`). Same for `v_2` with `log 5`.
  Numerals: `(9.765 : ℝ) = 9765/4000 * 4`, i.e. `(9.765 - 4)/2 = 5765/2000`, `9.765/4 = 9765/4000` (`norm_num`).


-/

noncomputable section

namespace GwPaper.Mx

open Real

theorem mx_chiRate_lt_log_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    chiRate a < Real.log c ↔ Real.exp ((a - 4) / 2) < c * (a / 4) ^ 2 := by
  have hq4 : 0 < a / 4 := div_pos ha (by norm_num)
  have hq : 0 < c * (a / 4) ^ 2 := mul_pos hc (pow_pos hq4 2)
  have hlog : Real.log (c * (a / 4) ^ 2) = Real.log c + 2 * Real.log (a / 4) := by
    rw [Real.log_mul hc.ne' (pow_pos hq4 2).ne', Real.log_pow]
    norm_num
  unfold chiRate
  rw [← Real.lt_log_iff_exp_lt hq, hlog]
  constructor <;> intro h <;> linarith

theorem mx_log_lt_chiRate_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Real.log c < chiRate a ↔ c * (a / 4) ^ 2 < Real.exp ((a - 4) / 2) := by
  have hq4 : 0 < a / 4 := div_pos ha (by norm_num)
  have hq : 0 < c * (a / 4) ^ 2 := mul_pos hc (pow_pos hq4 2)
  have hlog : Real.log (c * (a / 4) ^ 2) = Real.log c + 2 * Real.log (a / 4) := by
    rw [Real.log_mul hc.ne' (pow_pos hq4 2).ne', Real.log_pow]
    norm_num
  unfold chiRate
  rw [← Real.log_lt_iff_lt_exp hq, hlog]
  constructor <;> intro h <;> linarith

/-- **`v_1 ∈ (9.765, 9.775)`.** -/
theorem mx_v1_interval {v : ℝ} (hv : 4 < v) (h : chiRate v = Real.log 3) :
    (9.765 : ℝ) < v ∧ v < 9.775 := by
  have hlo : chiRate 9.765 < Real.log 3 := by
    apply (mx_chiRate_lt_log_iff (a := (9.765 : ℝ)) (c := 3) (by norm_num) (by norm_num)).mpr
    have e1 : ((9.765 : ℝ) - 4) / 2 = 5765 / 2000 := by norm_num
    have e2 : (9.765 : ℝ) / 4 = 9765 / 4000 := by norm_num
    rw [e1, e2]
    exact mx_v1_lo_leaf
  have hhi : Real.log 3 < chiRate 9.775 := by
    apply (mx_log_lt_chiRate_iff (a := (9.775 : ℝ)) (c := 3) (by norm_num) (by norm_num)).mpr
    have e1 : ((9.775 : ℝ) - 4) / 2 = 5775 / 2000 := by norm_num
    have e2 : (9.775 : ℝ) / 4 = 9775 / 4000 := by norm_num
    rw [e1, e2]
    exact mx_v1_hi_leaf
  have hA : (9.765 : ℝ) < v :=
    (mx_chiRate_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 (by norm_num : (4 : ℝ) ≤ 9.765))
      (Set.mem_Ici.2 hv.le)).1 (hlo.trans_eq h.symm)
  have hB : v < 9.775 :=
    (mx_chiRate_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 hv.le)
      (Set.mem_Ici.2 (by norm_num : (4 : ℝ) ≤ 9.775))).1 (h.trans_lt hhi)
  exact ⟨hA, hB⟩

/-- **`v_2 ∈ (11.405, 11.415)`.** -/
theorem mx_v2_interval {v : ℝ} (hv : 4 < v) (h : chiRate v = Real.log 5) :
    (11.405 : ℝ) < v ∧ v < 11.415 := by
  have hlo : chiRate 11.405 < Real.log 5 := by
    apply (mx_chiRate_lt_log_iff (a := (11.405 : ℝ)) (c := 5) (by norm_num) (by norm_num)).mpr
    have e1 : ((11.405 : ℝ) - 4) / 2 = 7405 / 2000 := by norm_num
    have e2 : (11.405 : ℝ) / 4 = 11405 / 4000 := by norm_num
    rw [e1, e2]
    exact mx_v2_lo_leaf
  have hhi : Real.log 5 < chiRate 11.415 := by
    apply (mx_log_lt_chiRate_iff (a := (11.415 : ℝ)) (c := 5) (by norm_num) (by norm_num)).mpr
    have e1 : ((11.415 : ℝ) - 4) / 2 = 7415 / 2000 := by norm_num
    have e2 : (11.415 : ℝ) / 4 = 11415 / 4000 := by norm_num
    rw [e1, e2]
    exact mx_v2_hi_leaf
  have hA : (11.405 : ℝ) < v :=
    (mx_chiRate_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 (by norm_num : (4 : ℝ) ≤ 11.405))
      (Set.mem_Ici.2 hv.le)).1 (hlo.trans_eq h.symm)
  have hB : v < 11.415 :=
    (mx_chiRate_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 hv.le)
      (Set.mem_Ici.2 (by norm_num : (4 : ℝ) ≤ 11.415))).1 (h.trans_lt hhi)
  exact ⟨hA, hB⟩

end GwPaper.Mx
