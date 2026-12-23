-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdFbound

/-!
# Part Yd, package YdWtailNeg: the tail bound of `W` for `c ≤ -2`

Statement (`yd_W_tail_neg`): for `c ≤ -2`, `ydWv c ≤ ydTail c = 100 (1 + log|c|)/√|c|`.
Source: EXTENSION.md sect. C ("For `|s| > 10` ... `O(log(2+|s|)/√|s|)`"). Checked numerically
(`yd_check.py`: `s = -50`: `W = 1.88 ≤ 48.6`).

Proof plan (`X = |c| = -c ≥ 2`).
1. `Ioi 0 ⊆ Ioc 0 X ∪ Ioi X` (`lintegral_union_le`, `setLIntegral_mono_set`).
2. On `Ioc 0 X`: `|c - v| = v + X ≥ X`, so `ydG (c - v) ≤ 1/√X` (`Real.sqrt_le_sqrt`, `one_div_le_one_div_of_le`);
   `lintegral_mono` + `lintegral_mul_const'`; `yd_F_cum X (by linarith)`: `≤ (50 + 4 log X)/√X`.
3. On `Ioi X`: `yd_F_large` (`v ≥ 1`) and `|c - v| = v + X ≥ v`, so the integrand is `≤ ofReal 2 * ofReal
   (1/(v √v))`; `yd_tail_pow X`: `≤ 4/√X`.
4. Arithmetic: `(54 + 4 log X)/√X ≤ 100 (1 + log X)/√X` (`log X ≥ 0`, `div_le_div_of_nonneg_right`);
   `ENNReal.ofReal_add`, `← ENNReal.ofReal_mul`, `ENNReal.ofReal_le_ofReal`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The tail bound for `c ≤ -2`. -/
theorem yd_W_tail_neg (c : ℝ) (hc : c ≤ -2) : ydWv c ≤ ENNReal.ofReal (ydTail c) := by
  set X : ℝ := -c with hXdef
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have habs : |c| = X := by rw [abs_of_neg (by linarith)]
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 X ∪ Ioi X := by
    intro v hv
    rcases le_or_gt v X with h | h
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr h
  -- the part on `(0, X]`
  have h1 : ∫⁻ v in Ioc (0 : ℝ) X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ENNReal.ofReal ((50 + 4 * Real.log X) / Real.sqrt X) := by
    calc ∫⁻ v in Ioc (0 : ℝ) X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
        ≤ ∫⁻ v in Ioc (0 : ℝ) X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (1 / Real.sqrt X) := by
          refine setLIntegral_mono' measurableSet_Ioc (fun v hv => ?_)
          gcongr
          have hvX : X ≤ |c - v| := by
            rw [abs_of_neg (by linarith [hv.1])]; linarith [hv.1]
          unfold ydG
          exact one_div_le_one_div_of_le hsX (Real.sqrt_le_sqrt hvX)
      _ = (∫⁻ v in Ioc (0 : ℝ) X, ENNReal.ofReal (ydF v)) * ENNReal.ofReal (1 / Real.sqrt X) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (50 + 4 * Real.log X) * ENNReal.ofReal (1 / Real.sqrt X) := by
          gcongr
          exact yd_F_cum X (by linarith)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by have := Real.log_nonneg (show (1:ℝ) ≤ X by linarith); positivity)]
          congr 1; ring
  -- the part on `(X, ∞)`
  have h2 : ∫⁻ v in Ioi X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ENNReal.ofReal (4 / Real.sqrt X) := by
    calc ∫⁻ v in Ioi X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
        ≤ ∫⁻ v in Ioi X, ENNReal.ofReal 2 * ENNReal.ofReal (1 / (v * Real.sqrt v)) := by
          refine setLIntegral_mono' measurableSet_Ioi (fun v hv => ?_)
          have hv0 : 0 < v := hX0.trans hv
          have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
          rw [← ENNReal.ofReal_mul (yd_F_nonneg v), ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          have hF : ydF v ≤ 2 / v := yd_F_large v (by linarith [show (2:ℝ) ≤ v from hX2.trans hv.le])
          have hvX : v ≤ |c - v| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hG : ydG (c - v) ≤ 1 / Real.sqrt v := by
            unfold ydG
            exact one_div_le_one_div_of_le hsv (Real.sqrt_le_sqrt hvX)
          calc ydF v * ydG (c - v) ≤ (2 / v) * (1 / Real.sqrt v) :=
                mul_le_mul hF hG (yd_G_nonneg _) (by positivity)
            _ = 2 * (1 / (v * Real.sqrt v)) := by field_simp
      _ = ENNReal.ofReal 2 * ∫⁻ v in Ioi X, ENNReal.ofReal (1 / (v * Real.sqrt v)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 / Real.sqrt X) := by
          gcongr
          exact yd_tail_pow X hX0
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  -- combine
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  calc ydWv c ≤ ∫⁻ v in Ioc 0 X ∪ Ioi X,
        ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) := by
        unfold ydWv
        exact lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Ioc (0 : ℝ) X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)))
        + ∫⁻ v in Ioi X, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal ((50 + 4 * Real.log X) / Real.sqrt X) + ENNReal.ofReal (4 / Real.sqrt X) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal ((50 + 4 * Real.log X) / Real.sqrt X + 4 / Real.sqrt X) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (ydTail c) := by
        apply ENNReal.ofReal_le_ofReal
        unfold ydTail
        rw [habs, ← add_div]
        apply div_le_div_of_nonneg_right _ hsX.le
        linarith

end GwExponent.Algebra
