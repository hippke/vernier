-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Elementary facts on the clip function and the kernel density (package `YoClip`, part Yo)

Statements (`c(y) = clip(y, -L, L)`, `kerDens L b y = 1 + sgn b · c(y)/L`):
* `|c(y)| ≤ L`, `c(-y) = -c(y)`, `(c(y) - y)² = (max(|y| - L, 0))²`, `c` continuous;
* `0 ≤ kerDens ≤ 2`, measurable;
* sign average: `∑_b (1 + a sgn b)/2 · kerDens L b y = 1 + a c(y)/L` (the kernel turns a sign of mean `a` into the
  density ratio `1 + a c(y)/L`; ONE_BIT.md: "After averaging the bit, the likelihood ratio ... is `1 + μ clip(y)`");
* `1/2 ≤ 1 + a c(y)` when `|a| L ≤ 1/2`.

Proof plan. All by cases on `y ≤ -L`, `-L ≤ y ≤ L`, `L ≤ y` after `unfold clipL` (`max_eq_left`, `max_eq_right`,
`min_eq_left`, `min_eq_right`, `abs_le`); `continuous_clipL`: `continuous_const.max (continuous_id.min continuous_const)`
(or `by unfold clipL; fun_prop`). `kerDens` bounds: `sgn b = ±1` (`cases b <;> simp [sgn]`), `|c/L| ≤ 1`
(`abs_div`, `div_le_one`). Sign average: `Fintype.sum_bool`, `simp [kerDens, sgn]`, `field_simp`, `ring`.
Last: `|a c(y)| ≤ |a| L ≤ 1/2` (`abs_mul`, `mul_le_mul_of_nonneg_left`), `neg_abs_le`, `linarith`.
-/

open MeasureTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-- The clip value is bounded by the clip level: `-L ≤ clip(y) ≤ L` for `L ≥ 0`. -/
theorem clipL_abs_le {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : |clipL L y| ≤ L := by
  unfold clipL
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The clip is odd: `clip(-y) = -clip(y)`. -/
theorem clipL_neg {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : clipL L (-y) = -clipL L y := by
  unfold clipL
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Squared distance from the clip to the identity: `(clip(y) - y)² = (max(|y| - L, 0))²`. -/
theorem clipL_sub_sq {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : (clipL L y - y) ^ 2 = (max (|y| - L) 0) ^ 2 := by
  rcases le_total y (-L) with h | h
  · have hc : clipL L y = -L := by
      unfold clipL
      rw [min_eq_left (by linarith : y ≤ L), max_eq_left h]
    have hy : |y| = -y := abs_of_nonpos (by linarith)
    rw [hc, hy, max_eq_left (by linarith : (0 : ℝ) ≤ -y - L)]
    ring
  · rcases le_total y L with h' | h'
    · have hc : clipL L y = y := by
        unfold clipL
        rw [min_eq_left h', max_eq_right h]
      have hy : |y| ≤ L := abs_le.mpr ⟨h, h'⟩
      have h0 : max (|y| - L) 0 = 0 := max_eq_right (by linarith)
      rw [hc, h0]
      ring
    · have hc : clipL L y = L := by
        unfold clipL
        rw [min_eq_right h', max_eq_right (by linarith : -L ≤ L)]
      have hy : |y| = y := abs_of_nonneg (by linarith)
      rw [hc, hy, max_eq_left (by linarith : (0 : ℝ) ≤ y - L)]
      ring

/-- The clip is continuous. -/
theorem continuous_clipL (L : ℝ) : Continuous (clipL L) := by
  unfold clipL
  exact continuous_const.max (continuous_id.min continuous_const)

/-- The clip is measurable. -/
theorem measurable_clipL (L : ℝ) : Measurable (clipL L) := by
  exact (continuous_clipL L).measurable

/-- Helper: `sgn b · clip(y)/L` lies in `[-1, 1]` for `L > 0`. -/
private lemma sgn_clip_div_bounds {L : ℝ} (hL : 0 < L) (b : Bool) (y : ℝ) :
    -1 ≤ sgn b * clipL L y / L ∧ sgn b * clipL L y / L ≤ 1 := by
  have hc := abs_le.mp (clipL_abs_le hL.le y)
  have hu : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
  rcases hu with hu | hu <;> rw [hu] <;> constructor
  · rw [le_div_iff₀ hL]; linarith
  · rw [div_le_iff₀ hL]; linarith
  · rw [le_div_iff₀ hL]; linarith
  · rw [div_le_iff₀ hL]; linarith

/-- The kernel density is nonnegative. -/
theorem kerDens_nonneg {L : ℝ} (hL : 0 < L) (b : Bool) (y : ℝ) : 0 ≤ kerDens L b y := by
  have := sgn_clip_div_bounds hL b y
  unfold kerDens
  linarith [this.1]

/-- The kernel density is at most `2`. -/
theorem kerDens_le_two {L : ℝ} (hL : 0 < L) (b : Bool) (y : ℝ) : kerDens L b y ≤ 2 := by
  have := sgn_clip_div_bounds hL b y
  unfold kerDens
  linarith [this.2]

/-- The kernel density is measurable. -/
theorem measurable_kerDens (L : ℝ) (b : Bool) : Measurable (kerDens L b) := by
  unfold kerDens
  exact measurable_const.add ((measurable_const.mul (measurable_clipL L)).div_const L)

/-- Sign average of the kernel: `∑_b (1 + a sgn b)/2 · kerDens L b y = 1 + a clip(y)/L`. -/
theorem kerDens_avg {L : ℝ} (hL : 0 < L) (a y : ℝ) :
    ∑ b : Bool, (1 + a * sgn b) / 2 * kerDens L b y = 1 + a * clipL L y / L := by
  simp [kerDens, sgn]
  field_simp
  ring

/-- Helper: `|a · clip(y)| ≤ 1/2` when `|a| L ≤ 1/2`. -/
private lemma abs_mul_clip_le {L a : ℝ} (hL : 0 ≤ L) (ha : |a| * L ≤ 1 / 2) (y : ℝ) :
    |a * clipL L y| ≤ 1 / 2 := by
  rw [abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (clipL_abs_le hL y) (abs_nonneg a)) ha

/-- Lower bound: `1/2 ≤ 1 + a clip(y)` when `|a| L ≤ 1/2`. -/
theorem one_add_clip_ge_half {L a : ℝ} (hL : 0 ≤ L) (ha : |a| * L ≤ 1 / 2) (y : ℝ) :
    1 / 2 ≤ 1 + a * clipL L y := by
  have := (abs_le.mp (abs_mul_clip_le hL ha y)).1
  linarith

/-- Upper bound: `1 + a clip(y) ≤ 3/2` when `|a| L ≤ 1/2`. -/
theorem one_add_clip_le {L a : ℝ} (hL : 0 ≤ L) (ha : |a| * L ≤ 1 / 2) (y : ℝ) :
    1 + a * clipL L y ≤ 3 / 2 := by
  have := (abs_le.mp (abs_mul_clip_le hL ha y)).2
  linarith

end GwExponent.Algebra
