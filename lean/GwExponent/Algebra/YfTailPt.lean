-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic

/-!
# Part Yf, package `YfTailPt`: pointwise majorant of the part of the kernel outside the cube

Source: EXTENSION.md sect. D / `YfMain` docstring step (i) ("the `L¹` norm of the discarded part is tiny by the
Schwartz tails of `w`; every centre is at distance `≥ 1` from the complement of the cube").

Statement. `yf_tail_pointwise`: if `|t_j| ≤ T` for all `j`, then for every `x : Fin k → ℝ`
`‖yfKer x - yfKerC x‖ ≤ ∑_J ‖A_J‖ ∑ᵢ (xᵢ - t_{Jᵢ})² ∏_l ‖φ_{t_{J_l}}(x_l)‖`.

Plan. Unfold `yfKerC`; `by_cases hx : x ∈ yeCube k (T + 1)`.
* inside: `Set.indicator_of_mem hx`, `sub_self`, `norm_zero`; the right side is `≥ 0` (`Finset.sum_nonneg`, `mul_nonneg`,
  `Finset.prod_nonneg`, `sq_nonneg`, `norm_nonneg`).
* outside: `Set.indicator_of_notMem hx`, `sub_zero`. From `hx` (unfold `yeCube`, `Set.mem_pi`, `Set.mem_Icc`, `not_forall`)
  get `i₀` with `T + 1 < |x i₀|` (`abs_le`, `not_and_or`, `not_le`). For every `J`: `1 ≤ (x i₀ - t (J i₀))²`
  (`|x i₀ - t (J i₀)| ≥ |x i₀| - |t (J i₀)| > 1`: `abs_sub_abs_le_abs_sub`, `ht`; `one_le_sq_iff_one_le_abs`), hence
  `1 ≤ ∑ᵢ (x i - t (J i))²` (`Finset.single_le_sum` with `sq_nonneg`).
  Then `norm_sum_le`, `norm_mul`, `norm_prod`, `norm_yfPsi` and, termwise (`Finset.sum_le_sum`),
  `‖A J‖ * P ≤ ‖A J‖ * ((∑ᵢ dᵢ²) * P) = ‖A J‖ * ∑ᵢ (dᵢ² * P)` (`le_mul_of_one_le_left`, `Finset.sum_mul`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_tail_pointwise {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) {T : ℝ} (t : Fin n → ℝ)
    (ht : ∀ j, |t j| ≤ T) (A : (Fin k → Fin n) → ℂ) (x : Fin k → ℝ) :
    ‖yfKer ε B t A x - yfKerC ε B t A T x‖ ≤
      ∑ J : Fin k → Fin n, ‖A J‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖) := by
  by_cases hx : x ∈ yeCube k (T + 1)
  · have h0 : yfKerC ε B t A T x = yfKer ε B t A x := by
      unfold yfKerC
      exact Set.indicator_of_mem hx _
    rw [h0, sub_self, norm_zero]
    refine Finset.sum_nonneg (fun J _ => mul_nonneg (norm_nonneg _) ?_)
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun l _ => norm_nonneg _)))
  · have h0 : yfKerC ε B t A T x = 0 := by
      unfold yfKerC
      exact Set.indicator_of_notMem hx _
    rw [h0, sub_zero]
    -- some coordinate lies outside `[-(T+1), T+1]`
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, T + 1 < |x i₀| := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      apply hx
      intro i _
      exact Set.mem_Icc.mpr (abs_le.mp (hne i))
    -- every centre is at distance `> 1` from `x i₀`
    have hdist : ∀ J : Fin k → Fin n, 1 ≤ (x i₀ - t (J i₀)) ^ 2 := by
      intro J
      have h1 : 1 < |x i₀ - t (J i₀)| := by
        have := abs_sub_abs_le_abs_sub (x i₀) (t (J i₀))
        have := ht (J i₀)
        linarith
      have h2 : (x i₀ - t (J i₀)) ^ 2 = |x i₀ - t (J i₀)| ^ 2 := (sq_abs _).symm
      nlinarith
    have hsum : ∀ J : Fin k → Fin n, 1 ≤ ∑ i, (x i - t (J i)) ^ 2 := fun J =>
      (hdist J).trans (Finset.single_le_sum (f := fun i => (x i - t (J i)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
    -- termwise estimate
    have hterm : ∀ J : Fin k → Fin n,
        ‖A J * ∏ i, yfPsi (ε i) B (t (J i)) (x i)‖ ≤
          ‖A J‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖) := by
      intro J
      have hP : 0 ≤ ∏ l, ‖ytPhi B (t (J l)) (x l)‖ :=
        Finset.prod_nonneg (fun l _ => norm_nonneg _)
      rw [norm_mul, norm_prod]
      simp only [norm_yfPsi]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Finset.sum_mul]
      exact le_mul_of_one_le_left hP (hsum J)
    unfold yfKer
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum (fun J _ => hterm J)

end GwExponent.Algebra
