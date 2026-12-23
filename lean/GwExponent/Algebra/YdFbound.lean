-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdWbasic

/-!
# Part Yd, package YdFbound: bounds for `F(v) = 1/(√v √|v - 1/32|)`

Statements:
* `yd_F_nonneg`, `yd_G_nonneg`: `0 ≤ ydF v`, `0 ≤ ydG w`;
* `yd_F_split`: for `v > 0`, `F(v) ≤ √32/√v + √32/√|v - 1/32|`;
* `yd_F_large`: for `v ≥ 1`, `F(v) ≤ 2/v`;
* `yd_F_cum`: for `X ≥ 1`, `∫_{(0, X]} F ≤ 50 + 4 log X`.
Source: EXTENSION.md sect. C (`[v |v - 1/32|]^{-1/2}`, "cut v off beyond a sufficiently large constant").

Proof plan.
* `yd_F_nonneg`, `yd_G_nonneg`: `unfold ydF ydG; positivity`.
* `yd_F_split` (`a = 1/32`): if `v = a`, the left side is `1/(√v * 0) = 0` and the right side is `≥ 0`.
  Otherwise `p = √v > 0`, `q = √|v - a| > 0`, and `p + q ≥ √a` since `(p + q)² ≥ p² + q² = v + |v - a| ≥ a`
  (`abs_sub_comm`, `le_abs_self`, case `v ≥ a` / `v < a`); hence `1/(p q) ≤ (p + q)/(√a p q) = (1/√a)(1/q + 1/p)`
  (`div_le_div_iff`, `nlinarith`), and `1/√a = √32` (`Real.sqrt_inv`, `norm_num`).
* `yd_F_large`: `v (v - 1/32) ≥ v²/4` for `v ≥ 1`, so `√v √|v - 1/32| = √(v |v - 1/32|) ≥ v/2`
  (`← Real.sqrt_mul`, `Real.le_sqrt`, `abs_of_pos`); `one_div_le_one_div_of_le`.
* `yd_F_cum`: `Ioc 0 X ⊆ Ioc 0 1 ∪ Ioc 1 X` (`lintegral_union_le`, `setLIntegral_mono_set`).
  On `Ioc 0 1`: `yd_F_split`, `ENNReal.ofReal_add`, `lintegral_add_left`; `Ioc 0 1 ⊆ Icc (0 - 1) (0 + 1)` and
  `Ioc 0 1 ⊆ Icc (1/32 - 1) (1/32 + 1)`; `yd_inv_sqrt_sym 0 1` and `yd_inv_sqrt_sym (1/32) 1` (`|v - 0| = v` for
  `v > 0`), each `≤ 4`; total `≤ √32 · 8 ≤ 48` (`√32 ≤ 6`: `Real.sqrt_le_sqrt` and `√36 = 6`, or `Real.sqrt_le'`).
  On `Ioc 1 X`: `yd_F_large`, `2/v = 2 · (1/|v - 0|)`, `Ioc 1 X ⊆ {v | 1 ≤ |v - 0| ∧ |v - 0| ≤ X}`,
  `yd_log_annulus 0 1 X`: `≤ 2 · 2 log X`. Sum `≤ 48 + 4 log X ≤ 50 + 4 log X`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- `F ≥ 0`. -/
theorem yd_F_nonneg (v : ℝ) : 0 ≤ ydF v := by
  unfold ydF; positivity

/-- `G ≥ 0`. -/
theorem yd_G_nonneg (w : ℝ) : 0 ≤ ydG w := by
  unfold ydG; positivity

/-- Splitting the two singularities of `F`: `F(v) ≤ √32 (1/√v + 1/√|v - 1/32|)` for `v > 0`. -/
theorem yd_F_split (v : ℝ) (hv : 0 < v) :
    ydF v ≤ Real.sqrt 32 * (1 / Real.sqrt v) + Real.sqrt 32 * (1 / Real.sqrt |v - 1 / 32|) := by
  unfold ydF
  set p := Real.sqrt v with hp
  set q := Real.sqrt |v - 1 / 32| with hq
  have hp0 : 0 < p := Real.sqrt_pos.mpr hv
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt 32 := Real.sqrt_nonneg _
  rcases hq0.eq_or_lt with h | hq0
  · rw [← h]; simp; positivity
  · have hp2 : p ^ 2 = v := Real.sq_sqrt hv.le
    have hq2 : q ^ 2 = |v - 1 / 32| := Real.sq_sqrt (abs_nonneg _)
    have hs2 : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
    have hsum : 1 / 32 ≤ p ^ 2 + q ^ 2 := by
      rw [hp2, hq2]
      have := neg_abs_le (v - 1 / 32)
      have := le_abs_self (v - 1 / 32)
      rcases le_total 0 (v - 1 / 32) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    have hkey : 1 ≤ Real.sqrt 32 * (p + q) := by
      by_contra hcon
      rw [not_le] at hcon
      have h0 : 0 ≤ Real.sqrt 32 * (p + q) := by positivity
      nlinarith [mul_pos hp0 hq0]
    rw [show Real.sqrt 32 * (1 / p) + Real.sqrt 32 * (1 / q) =
      Real.sqrt 32 * (p + q) / (p * q) by field_simp; ring]
    exact div_le_div_of_nonneg_right hkey (by positivity)

/-- `F(v) ≤ 2/v` for `v ≥ 1`. -/
theorem yd_F_large (v : ℝ) (hv : 1 ≤ v) : ydF v ≤ 2 / v := by
  unfold ydF
  have hv0 : 0 < v := by linarith
  rw [← Real.sqrt_mul hv0.le]
  have h : v / 2 ≤ Real.sqrt (v * |v - 1 / 32|) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_of_pos (by linarith)]
    nlinarith
  rw [show 2 / v = 1 / (v / 2) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) h

/-- Local part: `∫_{(0, 1]} F ≤ 48`. -/
private lemma yd_F_cum_small :
    ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (ydF v) ≤ ENNReal.ofReal 48 := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 32) with hc
  have hc6 : c ≤ ENNReal.ofReal 6 := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  have hcne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm0 : Measurable fun v : ℝ => ENNReal.ofReal (1 / Real.sqrt |v - 0|) := by fun_prop
  have hm1 : Measurable fun v : ℝ => ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) := by fun_prop
  have h1 : ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (ydF v) ≤
      ∫⁻ v in Ioc (0 : ℝ) 1, (c * ENNReal.ofReal (1 / Real.sqrt |v - 0|) +
        c * ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|)) := by
    apply setLIntegral_mono (by fun_prop)
    intro v hv
    have hs := yd_F_split v hv.1
    have hv' : |v - 0| = v := by rw [sub_zero]; exact abs_of_pos hv.1
    calc ENNReal.ofReal (ydF v)
        ≤ ENNReal.ofReal (Real.sqrt 32 * (1 / Real.sqrt |v - 0|) +
            Real.sqrt 32 * (1 / Real.sqrt |v - 1 / 32|)) := by
          apply ENNReal.ofReal_le_ofReal; rw [hv']; exact hs
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have h2 : ∫⁻ v in Ioc (0 : ℝ) 1, (c * ENNReal.ofReal (1 / Real.sqrt |v - 0|) +
        c * ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|)) =
      c * (∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt |v - 0|)) +
        c * (∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|)) := by
    rw [lintegral_add_left (hm0.const_mul c), lintegral_const_mul _ hm0,
      lintegral_const_mul _ hm1]
  have h3 : ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt |v - 0|) ≤ ENNReal.ofReal 4 := by
    calc _ ≤ ∫⁻ v in Icc ((0 : ℝ) - 1) (0 + 1), ENNReal.ofReal (1 / Real.sqrt |v - 0|) :=
          lintegral_mono_set (fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      _ ≤ ENNReal.ofReal (4 * Real.sqrt 1) := yd_inv_sqrt_sym 0 1 one_pos
      _ = ENNReal.ofReal 4 := by rw [Real.sqrt_one, mul_one]
  have h4 : ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) ≤
      ENNReal.ofReal 4 := by
    calc _ ≤ ∫⁻ v in Icc ((1 / 32 : ℝ) - 1) (1 / 32 + 1),
          ENNReal.ofReal (1 / Real.sqrt |v - 1 / 32|) :=
          lintegral_mono_set (fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      _ ≤ ENNReal.ofReal (4 * Real.sqrt 1) := yd_inv_sqrt_sym (1 / 32) 1 one_pos
      _ = ENNReal.ofReal 4 := by rw [Real.sqrt_one, mul_one]
  calc _ ≤ _ := h1.trans h2.le
    _ ≤ ENNReal.ofReal 6 * ENNReal.ofReal 4 + ENNReal.ofReal 6 * ENNReal.ofReal 4 :=
        add_le_add (mul_le_mul' hc6 h3) (mul_le_mul' hc6 h4)
    _ = ENNReal.ofReal 48 := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- Tail part: `∫_{(1, X]} F ≤ 4 log X`. -/
private lemma yd_F_cum_large (X : ℝ) (hX : 1 ≤ X) :
    ∫⁻ v in Ioc (1 : ℝ) X, ENNReal.ofReal (ydF v) ≤ ENNReal.ofReal (4 * Real.log X) := by
  have hm : Measurable fun v : ℝ => ENNReal.ofReal (1 / |v - 0|) := by fun_prop
  have h1 : ∫⁻ v in Ioc (1 : ℝ) X, ENNReal.ofReal (ydF v) ≤
      ∫⁻ v in Ioc (1 : ℝ) X, (2 * ENNReal.ofReal (1 / |v - 0|)) := by
    apply setLIntegral_mono (by fun_prop)
    intro v hv
    have h := yd_F_large v hv.1.le
    calc ENNReal.ofReal (ydF v) ≤ ENNReal.ofReal (2 * (1 / |v - 0|)) := by
          apply ENNReal.ofReal_le_ofReal
          have hv0 : 0 < v := by linarith [hv.1]
          rw [sub_zero, abs_of_pos hv0]
          calc ydF v ≤ 2 / v := h
            _ = _ := by field_simp
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have h2 : ∫⁻ v in Ioc (1 : ℝ) X, (2 * ENNReal.ofReal (1 / |v - 0|)) =
      2 * ∫⁻ v in Ioc (1 : ℝ) X, ENNReal.ofReal (1 / |v - 0|) :=
    lintegral_const_mul _ hm
  have h3 : ∫⁻ v in Ioc (1 : ℝ) X, ENNReal.ofReal (1 / |v - 0|) ≤
      ENNReal.ofReal (2 * Real.log (X / 1)) := by
    refine le_trans (lintegral_mono_set (t := {v : ℝ | 1 ≤ |v - 0| ∧ |v - 0| ≤ X}) ?_)
      (yd_log_annulus 0 1 X one_pos hX)
    intro v hv
    have : |v - 0| = v := by rw [sub_zero]; exact abs_of_pos (by linarith [hv.1])
    exact ⟨by rw [this]; exact hv.1.le, by rw [this]; exact hv.2⟩
  rw [div_one] at h3
  calc _ ≤ _ := h1.trans h2.le
    _ ≤ 2 * ENNReal.ofReal (2 * Real.log X) := mul_le_mul' le_rfl h3
    _ = ENNReal.ofReal (4 * Real.log X) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-- `∫_{(0, X]} F ≤ 50 + 4 log X` for `X ≥ 1`. -/
theorem yd_F_cum (X : ℝ) (hX : 1 ≤ X) :
    ∫⁻ v in Ioc 0 X, ENNReal.ofReal (ydF v) ≤ ENNReal.ofReal (50 + 4 * Real.log X) := by
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hsub : Ioc (0 : ℝ) X ⊆ Ioc 0 1 ∪ Ioc 1 X := by
    intro v hv
    rcases le_or_gt v 1 with h | h
    · exact Or.inl ⟨hv.1, h⟩
    · exact Or.inr ⟨h, hv.2⟩
  calc ∫⁻ v in Ioc 0 X, ENNReal.ofReal (ydF v)
      ≤ ∫⁻ v in Ioc 0 1 ∪ Ioc 1 X, ENNReal.ofReal (ydF v) := lintegral_mono_set hsub
    _ ≤ (∫⁻ v in Ioc 0 1, ENNReal.ofReal (ydF v)) + ∫⁻ v in Ioc 1 X, ENNReal.ofReal (ydF v) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal 48 + ENNReal.ofReal (4 * Real.log X) :=
        add_le_add yd_F_cum_small (yd_F_cum_large X hX)
    _ = ENNReal.ofReal (48 + 4 * Real.log X) :=
        (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
    _ ≤ ENNReal.ofReal (50 + 4 * Real.log X) := ENNReal.ofReal_le_ofReal (by linarith)

end GwExponent.Algebra
