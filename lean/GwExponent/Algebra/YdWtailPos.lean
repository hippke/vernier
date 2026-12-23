-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdFbound

/-!
# Part Yd, package YdWtailPos: the tail bound of `W` for `c ≥ 2`

Statement (`yd_W_tail_pos`): for `c ≥ 2`, `ydWv c ≤ ydTail c = 100 (1 + log c)/√c`.
Source: EXTENSION.md sect. C ("For `|s| > 10`, split at `|s|/2` and `2|s|`. The first range costs
`O(log(2+|s|)/√|s|)`, the middle and tail `O(1/√|s|)`" — correct; the threshold `10` can be `2` in `c`).
Checked numerically (`yd_check.py`: `s = 300`: `W = 1.05 ≤ 27.1`).

Proof plan.
1. `Ioi 0 ⊆ Ioc 0 (c/2) ∪ Ioc (c/2) (2c) ∪ Ioi (2c)` (`lintegral_union_le` twice, `setLIntegral_mono_set`).
2. On `Ioc 0 (c/2)`: `|c - v| ≥ c/2`, so `ydG (c - v) ≤ √2/√c` (`1/√(c/2) = √2/√c`); `yd_F_cum (c/2)` (`c/2 ≥ 1`):
   `≤ (√2/√c)(50 + 4 log(c/2)) ≤ (71 + 6 log c)/√c` (`√2 ≤ 1.42`, `log(c/2) ≤ log c`, `log c ≥ 0`).
3. On `Ioc (c/2) (2c)`: `yd_F_large` (`v > c/2 ≥ 1`): `F v ≤ 2/v ≤ 4/c`; `Ioc (c/2) (2c) ⊆ Icc (c - c) (c + c)`;
   `ydG (c - v) = 1/√|v - c|` (`abs_sub_comm`); `yd_inv_sqrt_sym c c`: `≤ (4/c) · 4√c = 16/√c`.
4. On `Ioi (2c)`: `F v ≤ 2/v`, `|c - v| = v - c ≥ v/2`, so `G ≤ √2/√v`; integrand `≤ 2√2/(v√v)`;
   `yd_tail_pow (2c)`: `≤ 2√2 · 2/√(2c) = 4/√c`.
5. Arithmetic: `(71 + 16 + 4 + 6 log c)/√c ≤ 100 (1 + log c)/√c`; `ydTail c` with `|c| = c`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra


/-- `ydG (c - v) ≤ √2/√c` when `v ≤ c/2`, `c > 0`. -/
private lemma yd_G_near (c v : ℝ) (hc : 0 < c) (hv : v ≤ c / 2) :
    ydG (c - v) ≤ Real.sqrt 2 / Real.sqrt c := by
  unfold ydG
  have h1 : c / 2 ≤ |c - v| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : Real.sqrt (c / 2) ≤ Real.sqrt |c - v| := Real.sqrt_le_sqrt h1
  have h3 : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.2 (by linarith)
  have h4 : Real.sqrt (c / 2) = Real.sqrt c / Real.sqrt 2 := Real.sqrt_div hc.le 2
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  calc 1 / Real.sqrt |c - v| ≤ 1 / Real.sqrt (c / 2) := one_div_le_one_div_of_le h3 h2
    _ = Real.sqrt 2 / Real.sqrt c := by rw [h4]; field_simp

/-- First range `(0, c/2]`. -/
private lemma yd_tailA (c : ℝ) (hc : 2 ≤ c) :
    ∫⁻ v in Ioc 0 (c / 2), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (Real.sqrt 2 / Real.sqrt c * (50 + 4 * Real.log (c / 2))) := by
  have hc0 : 0 < c := by linarith
  calc ∫⁻ v in Ioc 0 (c / 2), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ∫⁻ v in Ioc 0 (c / 2), ENNReal.ofReal (Real.sqrt 2 / Real.sqrt c) * ENNReal.ofReal (ydF v) := by
        refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
        rw [mul_comm]
        gcongr
        exact yd_G_near c v hc0 hv.2
    _ = ENNReal.ofReal (Real.sqrt 2 / Real.sqrt c) * ∫⁻ v in Ioc 0 (c / 2), ENNReal.ofReal (ydF v) := by
        rw [lintegral_const_mul']; exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt 2 / Real.sqrt c) * ENNReal.ofReal (50 + 4 * Real.log (c / 2)) := by
        gcongr
        exact yd_F_cum (c / 2) (by linarith)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]

/-- Middle range `(c/2, 2c]`. -/
private lemma yd_tailB (c : ℝ) (hc : 2 ≤ c) :
    ∫⁻ v in Ioc (c / 2) (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (16 / Real.sqrt c) := by
  have hc0 : 0 < c := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  calc ∫⁻ v in Ioc (c / 2) (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ∫⁻ v in Ioc (c / 2) (2 * c), ENNReal.ofReal (4 / c) *
          ENNReal.ofReal (1 / Real.sqrt |v - c|) := by
        refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
        have hF : ydF v ≤ 4 / c := by
          refine (yd_F_large v (by linarith [hv.1])).trans ?_
          rw [div_le_div_iff₀ (by linarith [hv.1]) hc0]; nlinarith [hv.1]
        have hG : ydG (c - v) = 1 / Real.sqrt |v - c| := by
          unfold ydG; rw [abs_sub_comm]
        rw [hG]
        gcongr
    _ ≤ ∫⁻ v in Icc (c - c) (c + c), ENNReal.ofReal (4 / c) *
          ENNReal.ofReal (1 / Real.sqrt |v - c|) := by
        refine lintegral_mono_set ?_
        intro v hv
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    _ = ENNReal.ofReal (4 / c) * ∫⁻ v in Icc (c - c) (c + c), ENNReal.ofReal (1 / Real.sqrt |v - c|) := by
        rw [lintegral_const_mul']; exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / c) * ENNReal.ofReal (4 * Real.sqrt c) := by
        gcongr
        exact yd_inv_sqrt_sym c c hc0
    _ = ENNReal.ofReal (16 / Real.sqrt c) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        nlinarith [hsq]

/-- Far range `(2c, ∞)`. -/
private lemma yd_tailC (c : ℝ) (hc : 2 ≤ c) :
    ∫⁻ v in Ioi (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (4 / Real.sqrt c) := by
  have hc0 : 0 < c := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc ∫⁻ v in Ioi (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ∫⁻ v in Ioi (2 * c), ENNReal.ofReal (2 * Real.sqrt 2) *
          ENNReal.ofReal (1 / (v * Real.sqrt v)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
        have hv1 : 2 * c < v := hv
        have hv0 : 0 < v := by linarith
        have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
        have hF : ydF v ≤ 2 / v := yd_F_large v (by linarith)
        have hG : ydG (c - v) ≤ Real.sqrt 2 / Real.sqrt v := by
          unfold ydG
          have h1 : v / 2 ≤ |c - v| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          have h2 : Real.sqrt (v / 2) ≤ Real.sqrt |c - v| := Real.sqrt_le_sqrt h1
          have h3 : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.2 (by linarith)
          have h4 : Real.sqrt (v / 2) = Real.sqrt v / Real.sqrt 2 := Real.sqrt_div hv0.le 2
          calc 1 / Real.sqrt |c - v| ≤ 1 / Real.sqrt (v / 2) := one_div_le_one_div_of_le h3 h2
            _ = Real.sqrt 2 / Real.sqrt v := by rw [h4]; field_simp
        rw [← ENNReal.ofReal_mul (yd_F_nonneg v)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc ydF v * ydG (c - v) ≤ (2 / v) * (Real.sqrt 2 / Real.sqrt v) :=
              mul_le_mul hF hG (yd_G_nonneg _) (by positivity)
          _ = 2 * Real.sqrt 2 * (1 / (v * Real.sqrt v)) := by field_simp
    _ = ENNReal.ofReal (2 * Real.sqrt 2) * ∫⁻ v in Ioi (2 * c), ENNReal.ofReal (1 / (v * Real.sqrt v)) := by
        rw [lintegral_const_mul']; exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (2 / Real.sqrt (2 * c)) := by
        gcongr
        exact yd_tail_pow (2 * c) (by linarith)
    _ = ENNReal.ofReal (4 / Real.sqrt c) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul (by norm_num)]
        congr 1
        field_simp
        ring

/-- The tail bound for `c ≥ 2`. -/
theorem yd_W_tail_pos (c : ℝ) (hc : 2 ≤ c) : ydWv c ≤ ENNReal.ofReal (ydTail c) := by
  have hc0 : 0 < c := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 (c / 2) ∪ Ioc (c / 2) (2 * c) ∪ Ioi (2 * c) := by
    intro v hv
    have hv0 : 0 < v := hv
    rcases le_or_gt v (c / 2) with h | h
    · exact Or.inl (Or.inl ⟨hv0, h⟩)
    rcases le_or_gt v (2 * c) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'
  have hlog : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hs2 : Real.sqrt 2 ≤ 1.42 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlc : Real.log (c / 2) ≤ Real.log c :=
    Real.log_le_log (by linarith) (by linarith)
  have h50 : 0 ≤ 50 + 4 * Real.log (c / 2) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ c / 2 by linarith); linarith
  have hA0 : 0 ≤ Real.sqrt 2 / Real.sqrt c * (50 + 4 * Real.log (c / 2)) :=
    mul_nonneg (by positivity) h50
  unfold ydWv
  calc ∫⁻ v in Ioi 0, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))
      ≤ ∫⁻ v in Ioc 0 (c / 2) ∪ Ioc (c / 2) (2 * c) ∪ Ioi (2 * c),
          ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) := lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Ioc 0 (c / 2), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)))
          + (∫⁻ v in Ioc (c / 2) (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)))
          + ∫⁻ v in Ioi (2 * c), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) := by
        refine (lintegral_union_le _ _ _).trans ?_
        gcongr
        exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (Real.sqrt 2 / Real.sqrt c * (50 + 4 * Real.log (c / 2)))
          + ENNReal.ofReal (16 / Real.sqrt c) + ENNReal.ofReal (4 / Real.sqrt c) := by
        gcongr
        · exact yd_tailA c hc
        · exact yd_tailB c hc
        · exact yd_tailC c hc
    _ ≤ ENNReal.ofReal (ydTail c) := by
        rw [← ENNReal.ofReal_add hA0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        unfold ydTail
        rw [abs_of_pos hc0]
        have hA : Real.sqrt 2 * (50 + 4 * Real.log (c / 2)) ≤ 71 + 6 * Real.log c := by
          nlinarith [mul_le_mul_of_nonneg_right hs2 h50]
        have : Real.sqrt 2 / Real.sqrt c * (50 + 4 * Real.log (c / 2)) + 16 / Real.sqrt c
            + 4 / Real.sqrt c = (Real.sqrt 2 * (50 + 4 * Real.log (c / 2)) + 20) / Real.sqrt c := by
          field_simp
          ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hsc.le
        nlinarith

end GwExponent.Algebra
