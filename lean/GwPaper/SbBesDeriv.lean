-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbBesF

/-!
# SbBesDeriv: `(sbBesF a)' = sbBesF (a+1)` (termwise differentiation of the entire series)

Source: the design notes of part Sb step 2 ("deriv termwise").

## Proof plan
* `sbBesF_hasDerivAt a z`: put `R := |z| + 1`, `T := Set.Ioo (-R) R` (open, preconnected: `isOpen_Ioo`,
  `isPreconnected_Ioo`), `g k w := w^k/(k!(k+a)!)`, `g' k w := k * w^(k-1)/(k!(k+a)!)`
  (`HasDerivAt (g k) (g' k w) w` from `hasDerivAt_pow` and `HasDerivAt.div_const`), bound on `T`:
  `‖g' k w‖ ≤ u k := k * R^(k-1)/(k!(k+a)!)`, summable since `u k ≤ R^(k-1)/(k-1)!` for `k ≥ 1`
  (`Nat.factorial_succ`, then `(summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial R)` and
  `Summable.of_nonneg_of_le`). Apply `hasDerivAt_tsum_of_isPreconnected` with `y₀ = z`
  (summability at `z` from `sbBesF_summable`). It gives derivative `∑' k, g' k z`.
  Reindex: `tsum_eq_zero_add` (`(sbBesF_summable ...)`-type summability of `g' · z` from the bound), the
  `k = 0` term is `0`; for `k = j+1`: `(j+1) z^j/((j+1)! (j+1+a)!) = z^j/(j! (j+(a+1))!)`
  (`Nat.factorial_succ`, `Nat.cast_mul`, `field_simp`, `Nat.add_right_comm` / `ring_nf` on `j+1+a = j+(a+1)`).
* `sbBesF_continuous`: `continuous_iff_continuousAt.2 fun z => (sbBesF_hasDerivAt a z).continuousAt`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbBesF_hasDerivAt (a : ℕ) (z : ℝ) : HasDerivAt (sbBesF a) (sbBesF (a + 1) z) z := by
  set R : ℝ := |z| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  let g : ℕ → ℝ → ℝ := fun k w => w ^ k / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))
  let g' : ℕ → ℝ → ℝ := fun k w =>
    (k : ℝ) * w ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))
  let u : ℕ → ℝ := fun k => (k : ℝ) * R ^ (k - 1) / ((k.factorial : ℝ) * ((k + a).factorial : ℝ))
  have hu_succ : ∀ j : ℕ, u (j + 1) ≤ R ^ j / (j.factorial : ℝ) := by
    intro j
    have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h2 : (1 : ℝ) ≤ ((j + 1 + a).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [u]
    rw [Nat.factorial_succ]
    push_cast
    have h3 : ((j : ℝ) + 1) * (j.factorial : ℝ) > 0 := by positivity
    rw [div_le_div_iff₀ (by positivity) h1]
    have hRj : 0 ≤ R ^ j := pow_nonneg hR0 j
    have : ((j : ℝ) + 1) * R ^ j * (j.factorial : ℝ) ≤
        R ^ j * (((j : ℝ) + 1) * (j.factorial : ℝ) * ((j + 1 + a).factorial : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hRj h3.le)
      nlinarith [this]
    exact this
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j => ?_) hu_succ (Real.summable_pow_div_factorial R)
    simp only [u]
    positivity
  have hg : ∀ n w, w ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    exact (hasDerivAt_pow n w).div_const _
  have hg' : ∀ n w, w ∈ Set.Ioo (-R) R → ‖g' n w‖ ≤ u n := by
    intro n w hw
    have hwR : |w| ≤ R := abs_le.2 ⟨hw.1.le, hw.2.le⟩
    have hd : (0 : ℝ) < (n.factorial : ℝ) * ((n + a).factorial : ℝ) := by positivity
    simp only [g', u]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hd, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hwR _) (Nat.cast_nonneg n)
  have hz : z ∈ Set.Ioo (-R) R := by
    constructor <;> [skip; skip] <;> (simp only [hR]; linarith [abs_nonneg z, neg_abs_le z, le_abs_self z])
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hz
    (sbBesF_summable a z) hz
  have hsum : Summable fun k => g' k z :=
    Summable.of_norm_bounded hu (fun k => hg' k z hz)
  have heq : ∑' k, g' k z = sbBesF (a + 1) z := by
    rw [hsum.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, zero_mul, zero_div, zero_add]
    unfold sbBesF
    refine tsum_congr fun j => ?_
    have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h2 : (0 : ℝ) < ((j + (a + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e : j + 1 + a = j + (a + 1) := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    field_simp
  rw [heq] at hder
  exact hder

theorem sbBesF_continuous (a : ℕ) : Continuous (sbBesF a) := by
  exact continuous_iff_continuousAt.2 fun z => (sbBesF_hasDerivAt a z).continuousAt

end GwPaper.Sg
