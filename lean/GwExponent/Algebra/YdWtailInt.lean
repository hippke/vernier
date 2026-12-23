-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdWbasic

/-!
# Part Yd, package YdWtailInt: `∫_{2 ≤ |c| ≤ X} ydTail² ≤ 2·10⁴ (1 + log X)³`

Statement (`yd_tail_int`): for `X ≥ 2`,
`∫_{2 ≤ |c| ≤ X} (100 (1 + log|c|)/√|c|)² dc ≤ 2·10⁴ (1 + log X)³`.
Source: EXTENSION.md sect. C ("In particular `‖W‖_{L²([-M,M])} ≲ (1 + log(2+M))^{3/2}`").

Proof plan.
1. On the set, `|c| ≥ 2 > 0`, so `ydTail c ^ 2 = 10⁴ (1 + log|c|)² / |c|` (`div_pow`, `Real.sq_sqrt`) and
   `(1 + log|c|)² ≤ (1 + log X)²` (`Real.log_le_log`, `log|c| ≥ 0`, `pow_le_pow_left`);
   so `ofReal (ydTail c) ^ 2 ≤ ofReal (10⁴ (1 + log X)²) * ofReal (1/|c - 0|)` (`ENNReal.ofReal_pow`,
   `← ENNReal.ofReal_mul`, `setLIntegral_mono`; measurability of the right side by `fun_prop`/`measurability`).
2. `lintegral_const_mul'` and `yd_log_annulus 0 2 X` (the set `{c | 2 ≤ |c| ∧ |c| ≤ X}` equals
   `{c | 2 ≤ |c - 0| ∧ |c - 0| ≤ X}` by `sub_zero`): `≤ 2 log(X/2) ≤ 2 log X ≤ 2 (1 + log X)`
   (`Real.log_le_log`, `Real.log_nonneg`).
3. Arithmetic: `10⁴ (1 + log X)² · 2 (1 + log X) = 2·10⁴ (1 + log X)³`; `← ENNReal.ofReal_mul`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- `∫_{2 ≤ |c| ≤ X} ydTail² ≤ 2·10⁴ (1 + log X)³`. -/
theorem yd_tail_int (X : ℝ) (hX : 2 ≤ X) :
    ∫⁻ c in {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X}, ENNReal.ofReal (ydTail c) ^ 2 ≤
      ENNReal.ofReal (2 * 10 ^ 4 * (1 + Real.log X) ^ 3) := by
  set K : ℝ := 10 ^ 4 * (1 + Real.log X) ^ 2 with hK
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hpt : ∀ c ∈ {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X},
      ENNReal.ofReal (ydTail c) ^ 2 ≤ ENNReal.ofReal K * ENNReal.ofReal (1 / |c|) := by
    intro c hc
    obtain ⟨h2, hX'⟩ := hc
    have hc0 : 0 < |c| := by linarith
    have hl0 : 0 ≤ Real.log |c| := Real.log_nonneg (by linarith)
    have hl1 : Real.log |c| ≤ Real.log X := Real.log_le_log hc0 hX'
    rw [← ENNReal.ofReal_pow (by unfold ydTail; positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold ydTail
    rw [div_pow, Real.sq_sqrt hc0.le, hK, mul_pow, mul_one_div]
    apply div_le_div_of_nonneg_right _ hc0.le
    have : (1 + Real.log |c|) ^ 2 ≤ (1 + Real.log X) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hmeas : MeasurableSet {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X} := by
    have e : {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X} = {c : ℝ | 2 ≤ |c|} ∩ {c : ℝ | |c| ≤ X} := rfl
    rw [e]
    exact (measurableSet_le measurable_const measurable_abs).inter
      (measurableSet_le measurable_abs measurable_const)
  have h1 := setLIntegral_mono' (μ := volume) hmeas hpt
  have h2 := yd_log_annulus 0 2 X (by norm_num) hX
  simp only [sub_zero] at h2
  have h3 : 2 * Real.log (X / 2) ≤ 2 * (1 + Real.log X) := by
    have : Real.log (X / 2) ≤ Real.log X := Real.log_le_log (by positivity) (by linarith)
    linarith
  calc _ ≤ _ := h1
    _ = ENNReal.ofReal K * ∫⁻ c in {c : ℝ | 2 ≤ |c| ∧ |c| ≤ X},
        ENNReal.ofReal (1 / |c|) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * (1 + Real.log X)) :=
        by gcongr; exact h2.trans (ENNReal.ofReal_le_ofReal h3)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [hK]; ring

end GwExponent.Algebra
