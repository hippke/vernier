-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxDefs

/-!
# Yx: the parameter choices `S`, `R`, `q` (facts valid for every `m`) (package)

With `h = (log n)^a ≥ 0`, `S = ⌈4h/Δ₀⌉ + 1`, `R = ⌈16 S³/(εΔ₀²)⌉ + ⌈8/Δ₀⌉`, `q = ⌈log₂(S³R)⌉` (`Nat.clog`), and
`0 < Δ₀ ≤ 1`, `0 < ε ≤ 1`, `a ≥ 0`: `S, R ≥ 1`; `S³R ≤ 2^q ≤ 2 S³ R`; the label error at grid spacing `1/S` is at most
`Δ₀/8` (numerically at most `0.40 · Δ₀/8`); `8 ≤ R Δ₀`; `16 S³ ≤ ε Δ₀² R`.

Proof plan.
* `yoH a m = (log m³)^a ≥ 0`: `Real.log_nonneg` for `m ≥ 1`, `Real.log` of `0` is `0`; `Real.rpow_nonneg`.
* `S ≥ 1`, `R ≥ ⌈8/Δ₀⌉₊ ≥ 1` (`Nat.one_le_ceil_iff`-type, `8/Δ₀ > 0`); `8 ≤ R Δ₀`: `⌈8/Δ₀⌉₊ ≥ 8/Δ₀`
  (`Nat.le_ceil`), `mul_div_cancel₀`; `16 S³ ≤ ε Δ₀² R`: `Nat.le_ceil` of the first summand.
* `S³ R ≤ 2^q`: `Nat.le_pow_clog` (`1 < 2`). `2^q ≤ 2 S³ R`: `S³ R ≥ 1`; if `S³R = 1` then `q = 0`
  (`Nat.clog_one_right`); otherwise `2^(q-1) < S³R` (`Nat.pow_pred_clog_lt_self`), so `2^q = 2 · 2^(q-1) < 2 S³R`
  (`q ≥ 1`: `Nat.clog_pos`).
* Label error: `h / S ≤ Δ₀/4` (`Nat.le_ceil`, `S ≥ 4h/Δ₀`, `div_le_iff₀`); `x = 4/3 (7π/64)² h²/S² ≤ 4/3 (7π/64)² Δ₀²/16 ≤
  Δ₀²/64` (`Real.pi_lt_d2`: `π < 3.15`, `norm_num`); `exp x - 1 ≤ 2x` for `0 ≤ x ≤ 1/2`
  (`Real.abs_exp_sub_one_le` : `|x| ≤ 1 → |exp x - 1| ≤ 2|x|`); `½ √(2x) ≤ ½ √(Δ₀²/32) ≤ Δ₀/8`
  (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`/`Real.sqrt_le'` with `(Δ₀/4)² = Δ₀²/16 ≥ Δ₀²/32`). Unfold `yoLabelErr`;
  `one_div_div`/`one_div` for `(1/S)²`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_par_H_nonneg (a : ℝ) (m : ℕ) (ha : 0 ≤ a) : 0 ≤ yoH a m := by
  unfold yoH
  apply Real.rpow_nonneg
  by_cases hm : 1 ≤ m
  · apply Real.log_nonneg
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact one_le_pow₀ this
  · have : m = 0 := by omega
    subst this
    simp

theorem yx_par_basic {a Δ₀ ε : ℝ} (ha : 0 ≤ a) (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    1 ≤ yxS Δ₀ a m ∧ 1 ≤ yxRr Δ₀ ε (yxS Δ₀ a m) ∧
      8 ≤ (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) * Δ₀ ∧
      16 * (yxS Δ₀ a m : ℝ) ^ 3 ≤ ε * Δ₀ ^ 2 * (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) := by
  have h8 : (0 : ℝ) < 8 / Δ₀ := by positivity
  have hS : 1 ≤ yxS Δ₀ a m := by unfold yxS; omega
  refine ⟨hS, ?_, ?_, ?_⟩
  · unfold yxRr
    have : 1 ≤ ⌈8 / Δ₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    omega
  · have h1 : 8 / Δ₀ ≤ ⌈8 / Δ₀⌉₊ := Nat.le_ceil _
    have h2 : (⌈8 / Δ₀⌉₊ : ℝ) ≤ (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) := by
      unfold yxRr; exact_mod_cast Nat.le_add_left _ _
    have h3 : 8 / Δ₀ * Δ₀ = 8 := by field_simp
    calc (8 : ℝ) = 8 / Δ₀ * Δ₀ := h3.symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right (h1.trans h2) hΔ0.le
  · have h1 : 16 * (yxS Δ₀ a m : ℝ) ^ 3 / (ε * Δ₀ ^ 2) ≤ ⌈16 * (yxS Δ₀ a m : ℝ) ^ 3 / (ε * Δ₀ ^ 2)⌉₊ :=
      Nat.le_ceil _
    have h2 : (⌈16 * (yxS Δ₀ a m : ℝ) ^ 3 / (ε * Δ₀ ^ 2)⌉₊ : ℝ) ≤ (yxRr Δ₀ ε (yxS Δ₀ a m) : ℝ) := by
      unfold yxRr; exact_mod_cast Nat.le_add_right _ _
    have hpos : 0 < ε * Δ₀ ^ 2 := by positivity
    have := h1.trans h2
    rw [div_le_iff₀ hpos] at this
    linarith

theorem yx_par_q (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R) : S ^ 3 * R ≤ 2 ^ yxQ S R ∧ 2 ^ yxQ S R ≤ 2 * (S ^ 3 * R) := by
  unfold yxQ
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 1 ≤ S ^ 3 * R := Nat.mul_pos (pow_pos hS 3) hR
  rcases Nat.eq_or_lt_of_le hpos with h | h
  · rw [← h]; simp
  · have hq : 0 < Nat.clog 2 (S ^ 3 * R) := Nat.clog_pos (by norm_num) h
    have := Nat.pow_pred_clog_lt_self 2 h
    rw [Nat.pred_eq_sub_one] at this
    have e : 2 ^ Nat.clog 2 (S ^ 3 * R) = 2 * 2 ^ (Nat.clog 2 (S ^ 3 * R) - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem yx_par_label {a Δ₀ : ℝ} (ha : 0 ≤ a) (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) (m : ℕ) :
    yoLabelErr (yoH a m) (1 / (yxS Δ₀ a m : ℝ)) ≤ Δ₀ / 8 := by
  have hH := yx_par_H_nonneg a m ha
  set h := yoH a m with hh
  set S := yxS Δ₀ a m with hSdef
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ S := by rw [hSdef]; unfold yxS; omega
    exact_mod_cast this
  have hSpos : (0 : ℝ) < S := by linarith
  have hce : 4 * h / Δ₀ ≤ (S : ℝ) := by
    have : 4 * h / Δ₀ ≤ ⌈4 * h / Δ₀⌉₊ := Nat.le_ceil _
    have h2 : (S : ℝ) = ⌈4 * h / Δ₀⌉₊ + 1 := by
      rw [hSdef]; unfold yxS; push_cast; rfl
    linarith
  have hhS : h / S ≤ Δ₀ / 4 := by
    rw [div_le_iff₀ hSpos]
    rw [div_le_iff₀ hΔ0] at hce
    linarith
  have hhS0 : 0 ≤ h / S := by positivity
  have hsq : (h / S) ^ 2 ≤ (Δ₀ / 4) ^ 2 := by
    apply pow_le_pow_left₀ hhS0 hhS
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  set x := 4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * (1 / (S : ℝ)) ^ 2 with hx
  have hx_eq : x = 4 / 3 * (7 * Real.pi / 64) ^ 2 * (h / S) ^ 2 := by
    rw [hx, div_pow, one_div, inv_pow]; field_simp
  have hc : 4 / 3 * (7 * Real.pi / 64) ^ 2 ≤ (1 / 4 : ℝ) := by
    have : 7 * Real.pi / 64 ≤ 7 * 3.15 / 64 := by linarith
    have h0 : 0 ≤ 7 * Real.pi / 64 := by positivity
    have := pow_le_pow_left₀ h0 this 2
    norm_num at this ⊢
    nlinarith
  have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
  have hxle : x ≤ Δ₀ ^ 2 / 64 := by
    rw [hx_eq]
    have h0 : 0 ≤ 4 / 3 * (7 * Real.pi / 64) ^ 2 := by positivity
    calc 4 / 3 * (7 * Real.pi / 64) ^ 2 * (h / S) ^ 2 ≤ (1 / 4) * (Δ₀ / 4) ^ 2 :=
          mul_le_mul hc hsq (by positivity) (by norm_num)
      _ = Δ₀ ^ 2 / 64 := by ring
  have hΔsq : Δ₀ ^ 2 ≤ 1 := by nlinarith
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]; linarith
  have hexp := Real.abs_exp_sub_one_le hx1
  rw [abs_of_nonneg hx0] at hexp
  have hexp2 : Real.exp x - 1 ≤ (Δ₀ / 4) ^ 2 := by
    have := (le_abs_self _).trans hexp
    nlinarith
  unfold yoLabelErr
  rw [← hx]
  have : Real.sqrt (Real.exp x - 1) ≤ Δ₀ / 4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hexp2⟩
  linarith

end GwPaper.Yw
