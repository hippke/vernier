-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjCubicPieces

/-!
# CmCubicDecay: `‖G(a,b,c)‖³ c ≤ 6` for `c > 0` (package)

The window-free cubic bound of `CjCubicPieces` in scale-free form; the best constant of that method is
`max_σ (x(σ) + min(σ, z(σ)))³ = (√3)³ = 5.196` (attained at `σ c^{1/3} = 1`), so 6 has
a 15 % margin in the cube (5 % in `‖G‖`).
Plan. Write `a - b²/(3c) = -3cσ²` (`σ ≥ 0`) or `≥ 0`. Positive case: `cj_cubic_pos` with `d0 = (2/c)^{1/3}`
(`d0³ c = 2 ≤ 6`). Negative case: put `r = c^{1/3}` (`Real.rpow`, `r³ = c`), `s = σ r ≥ 0`, and apply `cj_cubic_neg` with
`d1 = x/r`, `d2 = z/r`; then `h1 ⟺ x²(x + 3s) ≥ 2`, `h2 ⟺ s ≤ z ∨ (z ≤ s ∧ z²(3s - z) ≥ 2)` and
`(d1 + min σ d2)³ c = (x + min(s, z))³`. Choices: for `s ≥ 5/4`: `x = z = 1/√s` (`x²(x+3s) ≥ 3`, `z²(3s-z) = 3 - s^{-3/2} ≥ 2`,
`(2/√s)³ ≤ 6`); for `0 ≤ s ≤ 5/4`: cells `[s_k, s_{k+1}]` with rational `x_k` (`x_k²(x_k + 3 s_k) ≥ 2`) and either `z = s`
(first disjunct, `s ≤ 1`) or rational `z_k ≤ s_k` with `z_k²(3 s_k - z_k) ≥ 2` (`s ≥ 1`), and `(x_k + s_{k+1})³ ≤ 6` resp.
`(x_k + z_k)³ ≤ 6` (about 25 cells, each `norm_num`; the worst cell is at `s = 1`, value `(√3)³ = 5.196`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Uniform bound `‖G‖ ≤ 9/(5r)` with `r³ = c` (choices: `s = σ r ≤ 1`: `x = 9/5 - s`, `z = s`;
`s ≥ 1`: `x = 4/5`, `z = 1`; positive case `d0 = 9/(5r)`). -/
private lemma cm_bound (a b r : ℝ) (hr : 0 < r) : ‖cdG ![a, b, r ^ 3]‖ ≤ 9 / (5 * r) := by
  have hc : 0 < r ^ 3 := by positivity
  by_cases hw : 0 ≤ a - b ^ 2 / (3 * r ^ 3)
  · refine cj_cubic_pos a b (r ^ 3) (9 / (5 * r)) hc hw (by positivity) ?_
    have e : r ^ 3 * (9 / (5 * r)) ^ 3 = 729 / 125 := by field_simp; ring
    rw [e]; norm_num
  · push Not at hw
    set w := a - b ^ 2 / (3 * r ^ 3) with hw_def
    set σ := Real.sqrt (-w / (3 * r ^ 3)) with hσ_def
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ2 : σ ^ 2 = -w / (3 * r ^ 3) := Real.sq_sqrt (by
      apply div_nonneg <;> [linarith; positivity])
    have hw' : a - b ^ 2 / (3 * r ^ 3) = -(3 * r ^ 3 * σ ^ 2) := by
      rw [hσ2, hw_def]; field_simp
    clear_value σ
    obtain ⟨s, rfl⟩ : ∃ s, σ = s / r := ⟨σ * r, by field_simp⟩
    have hs : 0 ≤ s := by
      have := mul_nonneg hσ hr.le
      rwa [div_mul_cancel₀ s hr.ne'] at this
    rcases le_total s 1 with h1 | h1
    · have hb := cj_cubic_neg a b (r ^ 3) (s / r) (9 / (5 * r) - s / r) (s / r) hc hσ hw'
        (by rw [sub_nonneg, div_le_div_iff₀ hr (by positivity)]; nlinarith) ?_ (Or.inl le_rfl)
      · rwa [min_self, sub_add_cancel] at hb
      · have e : r ^ 3 * (9 / (5 * r) - s / r) ^ 2 * (9 / (5 * r) - s / r + 3 * (s / r))
            = (9 / 5 - s) ^ 2 * (9 / 5 + 2 * s) := by field_simp; ring
        rw [e]
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hs, mul_nonneg (mul_nonneg (sub_nonneg.2 h1) hs) hs]
    · have hb := cj_cubic_neg a b (r ^ 3) (s / r) (4 / (5 * r)) (1 / r) hc hσ hw'
        (by positivity) ?_ (Or.inr ⟨by positivity, by
          rw [div_le_div_iff_of_pos_right hr]; exact h1, ?_⟩)
      · rw [min_eq_right (by rw [div_le_div_iff_of_pos_right hr]; exact h1)] at hb
        have e : 4 / (5 * r) + 1 / r = 9 / (5 * r) := by field_simp; ring
        linarith
      · have e : r ^ 3 * (4 / (5 * r)) ^ 2 * (4 / (5 * r) + 3 * (s / r))
            = 16 / 25 * (4 / 5 + 3 * s) := by field_simp; ring
        rw [e]; nlinarith
      · have e : r ^ 3 * (1 / r) ^ 2 * (3 * (s / r) - 1 / r) = 3 * s - 1 := by field_simp
        rw [e]; linarith

theorem cm_cubic_decay (a b c : ℝ) (hc : 0 < c) : ‖cdG ![a, b, c]‖ ^ 3 * c ≤ 6 := by
  set r := c ^ ((1 : ℝ) / 3) with hr_def
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hr3 : r ^ 3 = c := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  clear_value r
  subst hr3
  have hb := cm_bound a b r hr
  have h0 := norm_nonneg (cdG ![a, b, r ^ 3])
  have h3 : ‖cdG ![a, b, r ^ 3]‖ ^ 3 ≤ (9 / (5 * r)) ^ 3 := pow_le_pow_left₀ h0 hb 3
  have e : (9 / (5 * r)) ^ 3 * r ^ 3 = 729 / 125 := by field_simp; ring
  have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ r ^ 3)
  linarith

end GwPaper.Cr
