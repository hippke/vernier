-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtTaylor`: exact Taylor expansion of the cubic phase and the guard bounds

Source: THEOREM.md sect. 2 ("retaining the exact linear phase and bounding the quadratic and cubic remainder").

Statements.
* `yt_taylor`: `λ·p(τ + σ) = λ·p(τ) + (λ·p'(τ)) σ + r(τ, σ)` with `r = (λ₂ + λ₃ τ) σ²/2 + λ₃ σ³/6` (exact).
* `ytPhase_add`: the same identity for the phasor, `e(λ·p(τ+σ)) = e(λ·p(τ)) e(f σ) e(r)`.
* `yt_freq_le`: on the box `[-L, L]³` and for `|τ| ≤ T/2`: `|λ·p'(τ)| ≤ L (1 + T)²`.
* `yt_rem_le`: on the box and for `|τ| ≤ T/2`: `|r(τ, σ)| ≤ L ((1 + T) σ² + |σ|³)`.

Plan.
* `yt_taylor`: `simp only [dot3, cubicp, ytFreq, ytRem]; ring`.
* `ytPhase_add`: unfold `ytPhase`, rewrite with `yt_taylor`, `push_cast`, `← Complex.exp_add`, `congr 1; ring`.
* `yt_freq_le`: `mem_ytBox` gives `|λᵢ| ≤ L`; `0 ≤ T` from `abs_nonneg τ`; `abs_add` twice, `abs_mul`,
  `abs_pow`/`sq_abs`, `|τ| ≤ T/2`, `τ² ≤ T²/4`; then `L (1 + T/2 + T²/8) ≤ L (1+T)²` by `nlinarith`.
  (Bound each of `|λ₂||τ| ≤ L T/2`, `|λ₃| τ²/2 ≤ L T²/8` with `mul_le_mul` first.)
* `yt_rem_le`: as above: `|λ₂ + λ₃ τ| ≤ L + L T/2 ≤ 2 L (1+T)`, so the first term is `≤ L (1 + T) σ²`;
  the second is `≤ L |σ|³ / 6 ≤ L |σ|³`. `abs_add`, `abs_mul`, `abs_div`, `abs_pow`, `nlinarith`/`gcongr`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Exact Taylor expansion of the cubic phase `λ·p(τ+σ)` around `τ`, with the linear coefficient `λ·p'(τ)`. -/
theorem yt_taylor (lam : ℝ × ℝ × ℝ) (τ σ : ℝ) :
    dot3 lam (cubicp (τ + σ)) = dot3 lam (cubicp τ) + ytFreq lam τ * σ + ytRem lam τ σ := by
  simp only [dot3, cubicp, ytFreq, ytRem]
  ring

/-- The phasor split into the value at `τ`, the linear phase `e(λ·p'(τ) σ)` and the remainder `e(r)`. -/
theorem ytPhase_add (lam : ℝ × ℝ × ℝ) (τ σ : ℝ) :
    ytPhase lam (τ + σ) = ytPhase lam τ *
      Complex.exp (2 * Real.pi * Complex.I * ((ytFreq lam τ * σ : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((ytRem lam τ σ : ℝ) : ℂ)) := by
  unfold ytPhase
  simp only [← Complex.exp_add]
  congr 1
  rw [yt_taylor]
  push_cast
  ring

theorem yt_freq_le {L T τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hlam : lam ∈ ytBox L)
    (hτ : |τ| ≤ T / 2) : |ytFreq lam τ| ≤ L * (1 + T) ^ 2 := by
  have hT : 0 ≤ T := by linarith [abs_nonneg τ]
  obtain ⟨h1, h2, h3⟩ := mem_ytBox.mp hlam
  have hsq : |τ| ^ 2 ≤ (T / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hτ 2
  unfold ytFreq
  have b2 : |lam.2.1 * τ| ≤ L * (T / 2) := by
    rw [abs_mul]
    exact mul_le_mul h2 hτ (abs_nonneg _) hL
  have b3 : |lam.2.2 * τ ^ 2 / 2| ≤ L * (T / 2) ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_two]
    have hl : |lam.2.2| * |τ| ^ 2 ≤ L * (T / 2) ^ 2 :=
      mul_le_mul h3 hsq (by positivity) hL
    linarith
  calc |lam.1 + lam.2.1 * τ + lam.2.2 * τ ^ 2 / 2|
      ≤ |lam.1| + |lam.2.1 * τ| + |lam.2.2 * τ ^ 2 / 2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ L + L * (T / 2) + L * (T / 2) ^ 2 / 2 := add_le_add (add_le_add h1 b2) b3
    _ ≤ L * (1 + T) ^ 2 := by
        nlinarith [mul_nonneg hL hT, mul_nonneg (mul_nonneg hL hT) hT]

theorem yt_rem_le {L T τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hlam : lam ∈ ytBox L)
    (hτ : |τ| ≤ T / 2) (σ : ℝ) : |ytRem lam τ σ| ≤ L * ((1 + T) * σ ^ 2 + |σ| ^ 3) := by
  have hT : 0 ≤ T := by linarith [abs_nonneg τ]
  obtain ⟨h1, h2, h3⟩ := mem_ytBox.mp hlam
  have hc : |lam.2.1 + lam.2.2 * τ| ≤ L * (1 + T) := by
    calc |lam.2.1 + lam.2.2 * τ| ≤ |lam.2.1| + |lam.2.2 * τ| := abs_add_le _ _
      _ ≤ L + L * (T / 2) := by
          refine add_le_add h2 ?_
          rw [abs_mul]
          exact mul_le_mul h3 hτ (abs_nonneg _) hL
      _ ≤ L * (1 + T) := by nlinarith [mul_nonneg hL hT]
  have hσ2 : |σ ^ 2| = σ ^ 2 := abs_of_nonneg (sq_nonneg σ)
  have hσ3 : |σ ^ 3| = |σ| ^ 3 := abs_pow σ 3
  unfold ytRem
  calc |(lam.2.1 + lam.2.2 * τ) * σ ^ 2 / 2 + lam.2.2 * σ ^ 3 / 6|
      ≤ |(lam.2.1 + lam.2.2 * τ) * σ ^ 2 / 2| + |lam.2.2 * σ ^ 3 / 6| := abs_add_le _ _
    _ = |lam.2.1 + lam.2.2 * τ| * σ ^ 2 / 2 + |lam.2.2| * |σ| ^ 3 / 6 := by
        have h2' : |(2 : ℝ)| = 2 := abs_two
        have h6 : |(6 : ℝ)| = 6 := abs_of_nonneg (by norm_num)
        rw [abs_div, abs_div, abs_mul, abs_mul, hσ2, hσ3, h2', h6]
    _ ≤ L * (1 + T) * σ ^ 2 / 2 + L * |σ| ^ 3 / 6 := by
        gcongr
    _ ≤ L * ((1 + T) * σ ^ 2 + |σ| ^ 3) := by
        have : 0 ≤ L * (1 + T) * σ ^ 2 := by positivity
        have : 0 ≤ L * |σ| ^ 3 := by positivity
        nlinarith

end GwExponent.Algebra
