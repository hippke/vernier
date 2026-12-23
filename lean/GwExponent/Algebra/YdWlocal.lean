-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdTwoSing
import GwExponent.Algebra.YdFbound

/-!
# Part Yd, package YdWlocal: the local pointwise bound of `W`

Statement (`yd_W_local`): for `|c| ≤ 2`, `c ≠ 0`, `c ≠ 1/32`,
`ydWv c ≤ ydLoc c = 100 + 24 log(1 + 8/|c|) + 24 log(1 + 8/|c - 1/32|)`.
(`ydWv` is `+∞` at `c = 0` and `c = 1/32`: the two log singularities `s = 1/96`, `s = 1/24` of `W`, noted by the
architect; hence the two exclusions.) Checked numerically (`yd_check.py`: e.g. `s = 0.02`:
`W = 62.2 ≤ 380`). Source: EXTENSION.md sect. C ("It belongs to `L²` on bounded s intervals").

Proof plan (`a = 1/32`).
1. `Ioi 0 ⊆ Ioc 0 4 ∪ Ioi 4`: `setLIntegral_mono_set`/`lintegral_union_le` after `unfold ydWv`.
2. On `Ioc 0 4`: `yd_F_split` gives `ofReal (F v) * ofReal (G (c - v)) ≤
   ofReal √32 * (ofReal (1/√|v - 0|) * ofReal (1/√|v - c|)) + ofReal √32 * (ofReal (1/√|v - a|) * ofReal (1/√|v - c|))`
   (`ydG (c - v) = 1/√|v - c|` by `abs_sub_comm`; `|v - 0| = v`; `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`,
   `add_mul`). Integrate (`lintegral_add_left`, `lintegral_const_mul'`), enlarge the domain
   (`Ioc 0 4 ⊆ Icc (0 - 4) (0 + 4)`, `Ioc 0 4 ⊆ Icc (a - 4) (a + 4)`) and apply `yd_two_sing 0 c 4` (`0 ≠ c`) and
   `yd_two_sing a c 4` (`a ≠ c`): `≤ √32 (8 + 4 log(1 + 8/|c|)) + √32 (8 + 4 log(1 + 8/|c - a|))`
   (`2 * 4 / |c - 0| = 8/|c|`).
3. On `Ioi 4`: `yd_F_large` (`v ≥ 1`) and `|c - v| = v - c ≥ v - 2 ≥ v/2`, so `G (c - v) ≤ √2/√v`; the integrand is
   `≤ ofReal (2√2) * ofReal (1/(v √v))`; `yd_tail_pow 4`: `≤ 2√2 · 2/√4 = 2√2 ≤ 3`.
4. Arithmetic: `√32 ≤ 6`, both logs `≥ 0` (`Real.log_nonneg`, `1 ≤ 1 + 8/|·|`), so
   `3 + √32 (16 + 4 L₁ + 4 L₂) ≤ 100 + 24 L₁ + 24 L₂`; `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- `log (1 + 8/|x|) ≥ 0`. -/
private lemma yd_wl_log_nonneg (x : ℝ) : 0 ≤ Real.log (1 + 8 / |x|) :=
  Real.log_nonneg (by have : 0 ≤ 8 / |x| := by positivity
                      linarith)

/-- Pointwise bound on `(0, 4]`: splitting the two singularities of `F`. -/
private lemma yd_wl_pointwise (c v : ℝ) (hv : 0 < v) :
    ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (Real.sqrt 32) *
          (ENNReal.ofReal (1 / Real.sqrt |v - 0|) * ENNReal.ofReal (1 / Real.sqrt |v - c|)) +
        ENNReal.ofReal (Real.sqrt 32) *
          (ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) * ENNReal.ofReal (1 / Real.sqrt |v - c|)) := by
  have hG : ydG (c - v) = 1 / Real.sqrt |v - c| := by
    unfold ydG; rw [abs_sub_comm]
  have hsq : 0 ≤ Real.sqrt 32 := Real.sqrt_nonneg _
  have hF := yd_F_split v hv
  have hv0 : |v - 0| = v := by rw [sub_zero]; exact abs_of_pos hv
  rw [hG, hv0]
  have hGn : 0 ≤ 1 / Real.sqrt |v - c| := by positivity
  have hreal : ydF v * (1 / Real.sqrt |v - c|) ≤
      Real.sqrt 32 * (1 / Real.sqrt v * (1 / Real.sqrt |v - c|)) +
        Real.sqrt 32 * (1 / Real.sqrt |v - 1 / 32| * (1 / Real.sqrt |v - c|)) := by
    calc ydF v * (1 / Real.sqrt |v - c|)
        ≤ (Real.sqrt 32 * (1 / Real.sqrt v) + Real.sqrt 32 * (1 / Real.sqrt |v - 1 / 32|)) *
            (1 / Real.sqrt |v - c|) := mul_le_mul_of_nonneg_right hF hGn
      _ = _ := by ring
  calc ENNReal.ofReal (ydF v) * ENNReal.ofReal (1 / Real.sqrt |v - c|)
      = ENNReal.ofReal (ydF v * (1 / Real.sqrt |v - c|)) :=
        (ENNReal.ofReal_mul (yd_F_nonneg v)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hsq,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hsq, ENNReal.ofReal_mul (by positivity)]

/-- The integral over `(0, 4]`. -/
private lemma yd_wl_near (c : ℝ) (h0 : c ≠ 0) (ha : c ≠ 1 / 32) :
    ∫⁻ v in Ioc 0 4, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (Real.sqrt 32 * (8 + 4 * Real.log (1 + 8 / |c|)) +
        Real.sqrt 32 * (8 + 4 * Real.log (1 + 8 / |c - 1 / 32|))) := by
  have hsq : 0 ≤ Real.sqrt 32 := Real.sqrt_nonneg _
  have hm1 : Measurable fun v : ℝ => ENNReal.ofReal (1 / Real.sqrt |v - 0|) *
      ENNReal.ofReal (1 / Real.sqrt |v - c|) := by fun_prop
  have h1 : ∫⁻ v in Ioc 0 4, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ∫⁻ v in Ioc 0 4, (ENNReal.ofReal (Real.sqrt 32) *
          (ENNReal.ofReal (1 / Real.sqrt |v - 0|) * ENNReal.ofReal (1 / Real.sqrt |v - c|)) +
        ENNReal.ofReal (Real.sqrt 32) *
          (ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) * ENNReal.ofReal (1 / Real.sqrt |v - c|))) :=
    setLIntegral_mono' measurableSet_Ioc (fun v hv => yd_wl_pointwise c v hv.1)
  refine h1.trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have e1 : ∫⁻ v in Ioc 0 4, ENNReal.ofReal (1 / Real.sqrt |v - 0|) * ENNReal.ofReal (1 / Real.sqrt |v - c|)
      ≤ ENNReal.ofReal (8 + 4 * Real.log (1 + 8 / |c|)) := by
    have := yd_two_sing 0 c 4 (by norm_num) (Ne.symm h0)
    refine le_trans (lintegral_mono_set (fun v hv => ?_)) (this.trans (le_of_eq ?_))
    · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · congr 4; rw [sub_zero]; ring
  have e2 : ∫⁻ v in Ioc 0 4, ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) * ENNReal.ofReal (1 / Real.sqrt |v - c|)
      ≤ ENNReal.ofReal (8 + 4 * Real.log (1 + 8 / |c - 1 / 32|)) := by
    have := yd_two_sing (1 / 32) c 4 (by norm_num) (Ne.symm ha)
    refine le_trans (lintegral_mono_set (fun v hv => ?_)) (this.trans (le_of_eq ?_))
    · exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · congr 4; ring
  have hL1 := yd_wl_log_nonneg c
  have hL2 := yd_wl_log_nonneg (c - 1 / 32)
  calc _ ≤ ENNReal.ofReal (Real.sqrt 32) * ENNReal.ofReal (8 + 4 * Real.log (1 + 8 / |c|)) +
        ENNReal.ofReal (Real.sqrt 32) * ENNReal.ofReal (8 + 4 * Real.log (1 + 8 / |c - 1 / 32|)) :=
        add_le_add (by gcongr) (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hsq, ← ENNReal.ofReal_mul hsq,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The tail integral over `(4, ∞)` is at most `3`. -/
private lemma yd_wl_far (c : ℝ) (hc : |c| ≤ 2) :
    ∫⁻ v in Ioi 4, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤ ENNReal.ofReal 3 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2' : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpt : ∀ v ∈ Ioi (4 : ℝ), ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v)) ≤
      ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (1 / (v * Real.sqrt v)) := by
    intro v hv
    have hv4 : 4 < v := hv
    have hv0 : 0 < v := by linarith
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
    rw [← ENNReal.ofReal_mul (yd_F_nonneg v), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hF := yd_F_large v (by linarith)
    have hG : ydG (c - v) ≤ Real.sqrt 2 / Real.sqrt v := by
      unfold ydG
      have hcv : v / 2 ≤ |c - v| := by
        have h1 := abs_le.1 hc
        rw [abs_of_neg (by linarith [h1.2])]
        linarith [h1.1, h1.2]
      have hq : Real.sqrt (v / 2) ≤ Real.sqrt |c - v| := Real.sqrt_le_sqrt hcv
      have hqp : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.2 (by linarith)
      have : Real.sqrt (v / 2) = Real.sqrt v / Real.sqrt 2 := Real.sqrt_div hv0.le 2
      rw [this] at hq hqp
      calc 1 / Real.sqrt |c - v| ≤ 1 / (Real.sqrt v / Real.sqrt 2) :=
            one_div_le_one_div_of_le hqp hq
        _ = _ := by field_simp
    calc ydF v * ydG (c - v) ≤ (2 / v) * (Real.sqrt 2 / Real.sqrt v) :=
          mul_le_mul hF hG (yd_G_nonneg _) (by positivity)
      _ = 2 * Real.sqrt 2 * (1 / (v * Real.sqrt v)) := by field_simp
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have := yd_tail_pow 4 (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h4] at this
  calc _ ≤ ENNReal.ofReal (2 * Real.sqrt 2) * ENNReal.ofReal (2 / 2) := by gcongr
    _ = ENNReal.ofReal (2 * Real.sqrt 2 * (2 / 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The local pointwise bound: `ydWv c ≤ ydLoc c` for `|c| ≤ 2`, `c ≠ 0, 1/32`. -/
theorem yd_W_local (c : ℝ) (hc : |c| ≤ 2) (h0 : c ≠ 0) (ha : c ≠ 1 / 32) :
    ydWv c ≤ ENNReal.ofReal (ydLoc c) := by
  unfold ydWv
  have hsplit : Ioi (0 : ℝ) = Ioc 0 4 ∪ Ioi 4 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  refine (add_le_add (yd_wl_near c h0 ha) (yd_wl_far c hc)).trans ?_
  have hsq : 0 ≤ Real.sqrt 32 := Real.sqrt_nonneg _
  have hs : Real.sqrt 32 ≤ 6 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL1 := yd_wl_log_nonneg c
  have hL2 := yd_wl_log_nonneg (c - 1 / 32)
  rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold ydLoc
  nlinarith [mul_le_mul_of_nonneg_right hs hL1, mul_le_mul_of_nonneg_right hs hL2]

end GwExponent.Algebra
