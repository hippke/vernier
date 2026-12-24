-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbBesF: the series `sbBesF a z = Σ_k z^k/(k!(k+a)!)` — summability, value at 0, positivity, monotonicity

Source: SgDefs (`ell`), the design notes of part Sb step 2.

## Proof plan
* `sbBesF_summable`: compare with `Real.summable_pow_div_factorial |z|` via `Summable.of_norm_bounded`:
  `‖z^k/(k!(k+a)!)‖ = |z|^k/(k!(k+a)!) ≤ |z|^k/k!` because `(k+a)! ≥ 1` (`Nat.one_le_iff_ne_zero`,
  `Nat.factorial_pos`); use `div_le_div_of_nonneg_left`, `le_mul_of_one_le_right`, `abs_pow`.
* `sbBesF_zero`: `tsum_eq_single 0` (all terms with `k ≥ 1` vanish: `zero_pow`), then `simp`.
* `sbBesF_nonneg`: `tsum_nonneg`, each term `pow_nonneg / positivity`.
* `sbBesF_ge`: `le_tsum (sbBesF_summable a z) 0 (fun k _ => term_nonneg)`, value of the `0`-term is `1/a!`
  (`pow_zero`, `Nat.factorial_zero`, `zero_add`).
* `sbBesF_mono`: `tsum_le_tsum` (`Summable.tsum_le_tsum`) termwise, `pow_le_pow_left₀ hz hzw k`,
  `div_le_div_of_nonneg_right`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbBesF_summable (a : ℕ) (z : ℝ) :
    Summable fun k : ℕ => z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) ?_
  intro k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpos : (1 : ℝ) ≤ ((k + a).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) * ((k + a).factorial : ℝ))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) k) hk (le_mul_of_one_le_right hk.le hpos)

theorem sbBesF_zero (a : ℕ) : sbBesF a 0 = 1 / (a.factorial : ℝ) := by
  unfold sbBesF
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem sbBesF_nonneg (a : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ sbBesF a z := by
  unfold sbBesF
  apply tsum_nonneg
  intro k
  exact div_nonneg (pow_nonneg hz k) (by positivity)

theorem sbBesF_ge (a : ℕ) {z : ℝ} (hz : 0 ≤ z) : 1 / (a.factorial : ℝ) ≤ sbBesF a z := by
  have hnn : ∀ k : ℕ, 0 ≤ z ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ)) :=
    fun k => div_nonneg (pow_nonneg hz k) (by positivity)
  have h := (sbBesF_summable a z).le_tsum 0 (fun k _ => hnn k)
  unfold sbBesF
  simpa using h

theorem sbBesF_mono (a : ℕ) {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) : sbBesF a z ≤ sbBesF a w := by
  unfold sbBesF
  apply Summable.tsum_le_tsum _ (sbBesF_summable a z) (sbBesF_summable a w)
  intro k
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzw k) (by positivity)

end GwPaper.Sg
