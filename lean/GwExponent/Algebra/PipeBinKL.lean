-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs

/-!
# Lemma 1.2: binary KL, quadratic and linear lower bounds (package `PipeBinKL`)

Source: COMPOSE.md Lemma 1.2. (a) `kl(a‖b) ≥ 2(b - a)²`; (b) if `a ≤ b/20` then `kl(a‖b) ≥ 0.8 b`.

Extra hypotheses versus the notes: `b < 1` in both (Lean's `Real.log 0 = 0` would make `klBin a 1` finite
and (b) false at `b = 1`; the true divergence is `+∞` there), and `0 < b` in (a). Checked numerically on a grid:
(b) is tight to `3·10⁻⁶ b` at `a = b/20` (the slack is `0.15 - log(20)/20 ≈ 2·10⁻⁴` in the proof).

Proof plan.
* (a) Copy `binary_pinsker` (private in `GwExponent/Streaming/Pinsker.lean`, lines 70-175, with its helpers
  `binary_zero`, `binary_pos`, `binary_le`); `klBin a b` is its left side written out
  (check the exact form there; unfold `klBin` and `ring_nf` the logs if needed).
* (b) Case `b = 0`: then `a = 0` and `klBin 0 0 = 0`. Otherwise `0 < b < 1`, `0 ≤ a ≤ b/20 < 1`.
  Second term: `Real.log x ≥ 1 - 1/x` (`Real.one_sub_inv_le_log_of_pos`) at `x = (1-a)/(1-b)` gives
  `(1 - a) log((1-a)/(1-b)) ≥ (1 - a) - (1 - b) = b - a`.
  First term: `a = 0` gives 0. For `a > 0` write `y = a/b ∈ (0, 1/20]`, `a log(a/b) = b · y log y`, and use the
  tangent line of the convex function `y log y` at `y₀ = 1/20` (`Real.add_one_le_exp` form:
  `log y ≥ log y₀ + 1 - y₀/y`, i.e. `y log y ≥ y log y₀ + y - y₀`) together with `log y₀ < 0`, `y ≤ y₀`:
  `y log y ≥ y₀ log y₀ + (log y₀ + 1)(y - y₀) ≥ y₀ log y₀` because `log y₀ + 1 < 0` and `y - y₀ ≤ 0`.
  Then `(1/20) log(1/20) = -(log 20)/20 ≥ -3/20` since `log 20 ≤ 3` (`Real.exp_one_gt_d9` gives `e³ > 20`;
  `Real.log_le_iff_le_exp`). Total `≥ b - a - 0.15 b ≥ b - 0.05 b - 0.15 b = 0.8 b`.
-/

open Finset

namespace GwExponent.Algebra

/-! Binary Pinsker, copied from `GwExponent/Streaming/Pinsker.lean` (its copy is private). -/


/-- Binary Pinsker at `a = 0`: `2 b² ≤ -log (1 - b)`. -/
private lemma binary_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ -Real.log (1 - b) := by
  let H : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
  have hd : ∀ x, x < 1 → HasDerivAt H (1 / (1 - x) - 4 * x) x := by
    intro x hx
    have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
    have h2 := h1.log hx1
    have h3 := (h2.neg).sub (((hasDerivAt_id' x).pow 2).const_mul 2)
    exact h3.congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn H (Set.Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    · intro x hx
      exact (hd x (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 (by linarith [hx.2])).ne'
      rw [(hd x (by linarith [hx.2])).deriv]
      have e : 1 / (1 - x) - 4 * x = (1 - 2 * x) ^ 2 / (1 - x) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (sq_nonneg _) (sub_pos.2 (by linarith [hx.2])).le
  have h0 : H 0 ≤ H b := hmono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  have e0 : H 0 = 0 := by simp [H]
  have eb : H b = -Real.log (1 - b) - 2 * b ^ 2 := rfl
  linarith

/-- Binary Pinsker for `0 < a ≤ b < 1`, by monotonicity of the gap in `b`. -/
private lemma binary_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha1 : a < 1 := lt_of_le_of_lt hab hb1
  have h1a : (1 : ℝ) - a ≠ 0 := (sub_pos.2 ha1).ne'
  let G : ℝ → ℝ := fun x => a * (Real.log a - Real.log x) +
    (1 - a) * (Real.log (1 - a) - Real.log (1 - x)) - 2 * (a - x) ^ 2
  have hd : ∀ x, 0 < x → x < 1 →
      HasDerivAt G (-a / x + (1 - a) / (1 - x) + 4 * (a - x)) x := by
    intro x hx0 hx1'
    have hx0' : x ≠ 0 := hx0.ne'
    have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx1').ne'
    have hlx : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0'
    have hl1 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log hx1
    have e1 := (hlx.const_sub (Real.log a)).const_mul a
    have e2 := (hl1.const_sub (Real.log (1 - a))).const_mul (1 - a)
    have e3 := (((hasDerivAt_id' x).const_sub a).pow 2).const_mul 2
    have h := (e1.add e2).sub e3
    exact h.congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn G (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      exact (hd x (lt_of_lt_of_le ha hx.1) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1' : x < 1 := by linarith [hx.2]
      have hx1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx1').ne'
      rw [(hd x hx0 hx1').deriv]
      have e : -a / x + (1 - a) / (1 - x) + 4 * (a - x) =
          (x - a) * (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp
        ring
      rw [e]
      apply div_nonneg
      · exact mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
      · exact (mul_pos hx0 (sub_pos.2 hx1')).le
  have h := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hGa : G a = 0 := by simp only [G]; ring
  have hGb : G b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
      2 * (a - b) ^ 2 := by
    simp only [G]
    rw [Real.log_div ha.ne' hb.ne', Real.log_div h1a (sub_pos.2 hb1).ne']
  linarith

/-- Binary Pinsker for `0 ≤ a ≤ b < 1`, `0 < b`. -/
private lemma binary_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases ha0.eq_or_lt with h | h
  · rw [← h]
    have e : (1 - 0 : ℝ) * Real.log ((1 - 0) / (1 - b)) = -Real.log (1 - b) := by
      rw [sub_zero, one_mul, one_div, Real.log_inv]
    simp only [zero_mul, zero_add]
    rw [e]
    have e2 : (0 - b : ℝ) ^ 2 = b ^ 2 := by ring
    rw [e2]
    exact binary_zero hb0.le hb1
  · exact binary_pos h hab hb1

/-- Binary Pinsker inequality on `[0,1] × (0,1)`. -/
private lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  rcases le_total a b with hab | hab
  · exact binary_le ha0 hab hb0 hb1
  · have h := binary_le (a := 1 - a) (b := 1 - b) (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [show (1 : ℝ) - (1 - a) = a by ring, show (1 : ℝ) - (1 - b) = b by ring] at h
    have e2 : ((1 - a) - (1 - b)) ^ 2 = (a - b) ^ 2 := by ring
    rw [e2] at h
    linarith

/-- `log 20 ≤ 3`, since `e³ > 20`. -/
private lemma log_twenty_le_three : Real.log 20 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]
  have he := Real.exp_one_gt_d9
  nlinarith [sq_nonneg (Real.exp 1), Real.exp_pos 1]

/-- `1 ≤ log 20`, since `e < 20`. -/
private lemma one_le_log_twenty : 1 ≤ Real.log 20 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he := Real.exp_one_lt_d9
  linarith

/-- For `0 < y ≤ 1/20`: `y log y ≥ -3/20`. The tangent line of `log` at `1/20` gives
`y log y ≥ (1/20) log (1/20) + (y - 1/20)(log (1/20) + 1)`, and both factors of the last
term are controlled: `log(1/20) + 1 ≤ 0` and `y - 1/20 ≤ 0`. -/
private lemma ylog_ge_neg_three_twentieths {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 20) :
    -(3 / 20) ≤ y * Real.log y := by
  have hL : Real.log (1 / 20) = -Real.log 20 := by
    rw [one_div, Real.log_inv]
  have hlog : Real.log ((1 / 20) / y) ≤ (1 / 20) / y - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by norm_num) hy)
  have hdiv : Real.log ((1 / 20) / y) = Real.log (1 / 20) - Real.log y :=
    Real.log_div (by norm_num) hy.ne'
  have hk : y * (Real.log (1 / 20) + 1 - (1 / 20) / y) ≤ y * Real.log y := by
    apply mul_le_mul_of_nonneg_left _ hy.le
    linarith
  have hyy : y * ((1 / 20) / y) = 1 / 20 := by
    field_simp
  have h1 := log_twenty_le_three
  have h2 := one_le_log_twenty
  nlinarith [mul_nonneg (sub_nonneg.2 hy1) (show (0 : ℝ) ≤ -(Real.log (1 / 20) + 1) by linarith)]

/-- Binary KL lower bound on `a` for `0 < a`, `a/b ≤ 1/20`: `a log (a/b) ≥ -(3/20) b`. -/
private lemma term_log_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b / 20) (hbpos : 0 < b) :
    -(3 / 20) * b ≤ a * Real.log (a / b) := by
  have hy1 : a / b ≤ 1 / 20 := by
    rw [div_le_iff₀ hbpos]
    linarith
  have hy : 0 < a / b := div_pos ha hbpos
  have hyl := ylog_ge_neg_three_twentieths hy hy1
  have e : a * Real.log (a / b) = b * ((a / b) * Real.log (a / b)) := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hyl hbpos.le]

/-- Second term: `(1 - a) log ((1-a)/(1-b)) ≥ b - a` for `0 ≤ a < 1`, `0 < b < 1`. -/
private lemma term_second_ge {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1) :
    b - a ≤ (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  have hpa : 0 < 1 - a := by linarith
  have hpb : 0 < 1 - b := by linarith
  have hx : 0 < (1 - a) / (1 - b) := div_pos hpa hpb
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have h1 : (1 - a) * (1 - ((1 - a) / (1 - b))⁻¹) ≤
      (1 - a) * Real.log ((1 - a) / (1 - b)) :=
    mul_le_mul_of_nonneg_left hlog hpa.le
  have h2 : (1 - a) * (1 - ((1 - a) / (1 - b))⁻¹) = b - a := by
    rw [inv_div]
    field_simp
    ring
  linarith

theorem klBin_ge_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (b - a) ^ 2 ≤ klBin a b := by
  unfold klBin
  have h := binary_pinsker ha0 ha1 hb0 hb1
  have e : (b - a) ^ 2 = (a - b) ^ 2 := by ring
  rw [e]
  exact h

theorem klBin_ge_lin {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b / 20) (hb1 : b < 1) :
    4 / 5 * b ≤ klBin a b := by
  have hb0 : 0 ≤ b := by linarith
  unfold klBin
  rcases hb0.eq_or_lt with hb | hbpos
  · have ha : a = 0 := by linarith
    subst ha
    rw [← hb]
    simp
  · have ha1 : a < 1 := by linarith
    have hT1 : -(3 / 20) * b ≤ a * Real.log (a / b) := by
      rcases ha0.eq_or_lt with ha | ha
      · rw [← ha]
        simp only [zero_mul]
        linarith
      · exact term_log_ge ha hab hbpos
    have hT2 := term_second_ge ha1 hb1
    linarith

end GwExponent.Algebra
