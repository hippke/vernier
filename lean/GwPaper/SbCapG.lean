-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapProf
import GwPaper.SbRamp

/-!
# SbCapG: the continuous derivative profile `sbCapG` of the smoothed cap

`sbCapG λ t s η R y = clamp((t-y)/η) ℓ'(y) + clamp((y-t)/η) clamp(R+1-y) s(y+2)/(2 max(y,t)²)`.
For `t > 0`, `η > 0`: continuous on `ℝ`; `0 ≤ sbCapG ≤ capProfD` on `y > 0`; `sbCapG ≤ sbCapM` on `y ≥ 0`;
`= ℓ'` on `y ≤ t - η`; `= capProfD` on `[t+η, R]`; `= 0` on `y ≥ R + 1` (if `t ≤ R`).

Source: the design notes of part Sb step 4 (derivative ramps).

## Proof plan
* `sbCapG_continuous`: `unfold sbCapG`; `sbClamp_continuous.comp (by fun_prop)` for the clamps,
  `sbEll1_continuous lam`, and `fun y => s * (y + 2) / (2 * max y t ^ 2)` continuous by `Continuous.div`
  with denominator `≠ 0` (`max y t ≥ t > 0`: `le_max_right`, `pow_pos`).
* Key clamp values (with `η > 0`): `y ≤ t ⇒ (y-t)/η ≤ 0 ⇒ clamp = 0` (`div_nonpos_of_nonpos_of_nonneg`,
  `sbClamp_of_nonpos`); `y ≥ t ⇒ clamp((t-y)/η) = 0`; `y ≤ t-η ⇒ (t-y)/η ≥ 1` (`le_div_iff₀`) `⇒ clamp = 1`;
  `y ≥ t+η ⇒ clamp((y-t)/η) = 1`; `y ≤ R ⇒ clamp(R+1-y) = 1`; `y ≥ R+1 ⇒ clamp(R+1-y) = 0`.
* `sbCapG_nonneg`: each summand is a product of nonnegative factors (`sbClamp_nonneg`, `sbEll1_nonneg hlam hy`,
  `s ≥ 0`, `y + 2 > 0`, denominator `> 0`).
* `sbCapG_le_D`: `unfold capProfD; split_ifs with h`.
  `y ≤ t`: second summand `0`; `clamp * ℓ'(y) ≤ ℓ'(y)` (`mul_le_of_le_one_left (sbEll1_nonneg ..) (sbClamp_le_one _)`);
  `deriv (ell λ) = sbEll1 λ` (`sbEll_deriv`).
  `y > t`: first summand `0`; `max y t = y` (`max_eq_left h.le`); product of two clamps `≤ 1` times the
  nonnegative term.
* `sbCapG_le_M`: for `y > 0` combine `sbCapG_le_D` and `sbCapProfD_le_M`; for `y = 0` (`0 < t`): second summand
  `0`, first `≤ sbEll1 λ 0 ≤ sbEll1 λ t ≤ sbCapM` (`sbEll1_mono`, the extra term of `sbCapM` is `≥ 0`).
* `sbCapG_eq_inner`, `sbCapG_eq_outer`, `sbCapG_far`: the clamp values above; `one_mul`, `zero_mul`,
  `add_zero`, `zero_add`, `max_eq_left`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

/-- Second summand (without clamps) is nonnegative for `y ≥ 0`. -/
private theorem sbcapg_term_nonneg {t s y : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    0 ≤ s * (y + 2) / (2 * max y t ^ 2) := by
  have : 0 < max y t := lt_max_of_lt_right ht
  exact div_nonneg (mul_nonneg hs (by linarith)) (by positivity)

private theorem sbcapg_clamp_left_zero {t η y : ℝ} (hη : 0 < η) (h : t ≤ y) :
    sbClamp ((t - y) / η) = 0 :=
  sbClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

private theorem sbcapg_clamp_right_zero {t η y : ℝ} (hη : 0 < η) (h : y ≤ t) :
    sbClamp ((y - t) / η) = 0 :=
  sbClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

theorem sbCapG_continuous (lam s η R : ℝ) {t : ℝ} (ht : 0 < t) : Continuous (sbCapG lam t s η R) := by
  unfold sbCapG
  have h1 : Continuous fun y : ℝ => sbClamp ((t - y) / η) :=
    sbClamp_continuous.comp (by fun_prop)
  have h2 : Continuous fun y : ℝ => sbClamp ((y - t) / η) :=
    sbClamp_continuous.comp (by fun_prop)
  have h3 : Continuous fun y : ℝ => sbClamp (R + 1 - y) :=
    sbClamp_continuous.comp (by fun_prop)
  have h4 : Continuous fun y : ℝ => s * (y + 2) / (2 * max y t ^ 2) := by
    have hm : Continuous fun y : ℝ => max y t := continuous_id.max continuous_const
    have hn : Continuous fun y : ℝ => s * (y + 2) := by fun_prop
    have hd : Continuous fun y : ℝ => 2 * max y t ^ 2 := continuous_const.mul (hm.pow 2)
    refine hn.div hd ?_
    intro y
    have : 0 < max y t := lt_max_of_lt_right ht
    have h2 : 0 < max y t ^ 2 := pow_pos this 2
    linarith
  exact (h1.mul (sbEll1_continuous lam)).add ((h2.mul h3).mul h4)

theorem sbCapG_nonneg {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    0 ≤ sbCapG lam t s η R y := by
  unfold sbCapG
  exact add_nonneg (mul_nonneg (sbClamp_nonneg _) (sbEll1_nonneg hlam hy))
    (mul_nonneg (mul_nonneg (sbClamp_nonneg _) (sbClamp_nonneg _)) (sbcapg_term_nonneg ht hs hy))

theorem sbCapG_le_D {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hy : 0 < y) : sbCapG lam t s η R y ≤ capProfD lam t s y := by
  unfold capProfD
  rw [sbEll_deriv]
  split_ifs with h
  · unfold sbCapG
    rw [sbcapg_clamp_right_zero hη h, zero_mul, zero_mul, add_zero]
    exact mul_le_of_le_one_left (sbEll1_nonneg hlam hy.le) (sbClamp_le_one _)
  · push Not at h
    unfold sbCapG
    rw [sbcapg_clamp_left_zero hη h.le, zero_mul, zero_add, max_eq_left h.le]
    have hT : 0 ≤ s * (y + 2) / (2 * y ^ 2) := by
      have := sbcapg_term_nonneg (t := t) (s := s) ht hs hy.le
      rw [max_eq_left h.le] at this
      exact this
    have hc : sbClamp ((y - t) / η) * sbClamp (R + 1 - y) ≤ 1 :=
      (mul_le_of_le_one_left (sbClamp_nonneg _) (sbClamp_le_one _)).trans (sbClamp_le_one _)
    exact mul_le_of_le_one_left hT hc

theorem sbCapG_le_M {lam t s η R y : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hy : 0 ≤ y) : sbCapG lam t s η R y ≤ sbCapM lam t s := by
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0
    have hK : 0 ≤ s * (t + 2) / (2 * t ^ 2) :=
      div_nonneg (mul_nonneg hs (by linarith)) (by positivity)
    unfold sbCapG sbCapM
    rw [sbcapg_clamp_right_zero hη ht.le, zero_mul, zero_mul, add_zero]
    have h1 := mul_le_of_le_one_left (sbEll1_nonneg hlam le_rfl) (sbClamp_le_one ((t - 0) / η))
    have h2 := sbEll1_mono hlam le_rfl ht.le
    linarith
  · exact (sbCapG_le_D hlam ht hs hη hpos).trans (sbCapProfD_le_M hlam ht hs hpos)

theorem sbCapG_eq_inner {lam t s η R y : ℝ} (hη : 0 < η) (hy : y ≤ t - η) :
    sbCapG lam t s η R y = sbEll1 lam y := by
  unfold sbCapG
  have h1 : sbClamp ((t - y) / η) = 1 := by
    apply sbClamp_of_one_le
    rw [le_div_iff₀ hη]; linarith
  rw [h1, sbcapg_clamp_right_zero hη (by linarith), one_mul, zero_mul, zero_mul, add_zero]

theorem sbCapG_eq_outer {lam t s η R y : ℝ} (ht : 0 < t) (hη : 0 < η) (h1 : t + η ≤ y) (h2 : y ≤ R) :
    sbCapG lam t s η R y = s * (y + 2) / (2 * y ^ 2) := by
  unfold sbCapG
  have hc : sbClamp ((y - t) / η) = 1 := by
    apply sbClamp_of_one_le
    rw [le_div_iff₀ hη]; linarith
  have hr : sbClamp (R + 1 - y) = 1 := sbClamp_of_one_le (by linarith)
  rw [sbcapg_clamp_left_zero hη (by linarith), hc, hr, zero_mul, zero_add, one_mul, one_mul,
    max_eq_left (by linarith)]

theorem sbCapG_far {lam t s η R y : ℝ} (ht : 0 < t) (hη : 0 < η) (hR : t ≤ R) (hy : R + 1 ≤ y) :
    sbCapG lam t s η R y = 0 := by
  unfold sbCapG
  rw [sbcapg_clamp_left_zero hη (by linarith), sbClamp_of_nonpos (z := R + 1 - y) (by linarith)]
  simp

end GwPaper.Sg
