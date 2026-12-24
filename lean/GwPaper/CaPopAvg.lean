-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs
import GwQ4.Density

/-!
# Ca: `Λ₄` as a Poisson mixture, the `c`-average `∫ Λ₄ dc = Λ_pop`, continuity and positivity

**Plan.**
* `ca_Lam4_eq`: `tsum_mul_left` and `GwQ1.poisW` unfolding (`exp(-λ/2) (λ/2)^j / j!`); `ring` termwise.
* `ca_Lam4_eq_ncx2LR`: for `y ≥ 0`, `max y 0 = y`; `GwQ4.ncx2LR`.
* `ca_LamPop_avg`: `lamOf D c ≥ 0` (`GwQ1.Rdepth_nonneg`, `GwQ1.gOrient_nonneg`); swap `∫` and `Σ'`
  (`intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm` or `integral_tsum` with nonnegative terms
  bounded by `(y/2)^j/(j+1)!` since `poisW ≤ 1`: `GwQ1.poisW_le_one`); `popWeight` is the interval integral.
* `ca_popWeight_mem`: `0 ≤ popWeight D j ≤ 1` (`intervalIntegral.integral_nonneg`, `poisW_le_one`).
* `ca_LamPop_cont`: on `|y| ≤ R` the terms are bounded by `(R/2)^j/(j+1)!` (summable: `Real.summable_pow_div_factorial`);
  `continuousOn_tsum` on each ball, `continuous_iff_continuousAt`.
* `ca_LamPop_nonneg`: termwise for `y ≥ 0`. About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_Lam4_eq (lam y : ℝ) :
    Lam4 lam y = ∑' j : ℕ, GwQ1.poisW (lam / 2) j * (y / 2) ^ j / ((j + 1).factorial : ℝ) := by
  unfold Lam4
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  unfold GwQ1.poisW
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem ca_Lam4_eq_ncx2LR {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) :
    Lam4 lam y = GwQ1.ncx2LR lam.toNNReal y := by
  rw [ca_Lam4_eq]
  unfold GwQ1.ncx2LR
  rw [max_eq_left hy, Real.coe_toNNReal _ hlam]

theorem ca_popWeight_mem (D : ℝ) (j : ℕ) : 0 ≤ popWeight D j ∧ popWeight D j ≤ 1 := by
  have hc : Continuous fun c : ℝ => GwQ1.poisW (GwQ1.lamOf D c / 2) j := by
    unfold GwQ1.poisW GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have hnn : ∀ c : ℝ, 0 ≤ GwQ1.poisW (GwQ1.lamOf D c / 2) j := fun c =>
    GwQ1.poisW_nonneg (by have := GwQ1.lamOf_nonneg D c; positivity) j
  have hle : ∀ c : ℝ, GwQ1.poisW (GwQ1.lamOf D c / 2) j ≤ 1 := fun c =>
    GwQ1.poisW_le_one (by have := GwQ1.lamOf_nonneg D c; positivity) j
  unfold popWeight
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun c _ => hnn c, ?_⟩
  have := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
    (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun c _ => hle c)
  simpa using this

private lemma capop_summable {R : ℝ} (hR : 0 ≤ R) :
    Summable fun j : ℕ => R ^ j / ((j + 1).factorial : ℝ) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (Real.summable_pow_div_factorial R)
  have h1 : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have h2 : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

private lemma capop_term_bound {w y R : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hy : |y| ≤ R) (j : ℕ) :
    ‖w * (y / 2) ^ j / ((j + 1).factorial : ℝ)‖ ≤ (R / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have hf : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hw0, abs_of_pos hf,
    abs_div, abs_two]
  refine div_le_div_of_nonneg_right ?_ hf.le
  have : |y| / 2 ≤ R / 2 := by linarith
  calc w * (|y| / 2) ^ j ≤ 1 * (|y| / 2) ^ j :=
        mul_le_mul_of_nonneg_right hw1 (by positivity)
    _ ≤ (R / 2) ^ j := by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) this j

theorem ca_LamPop_avg (D : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ∫ c in (0 : ℝ)..1, Lam4 (GwQ1.lamOf D c) y = LamPop D y := by
  have hc : ∀ j : ℕ, Continuous fun c : ℝ => GwQ1.poisW (GwQ1.lamOf D c / 2) j := by
    intro j
    unfold GwQ1.poisW GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have hnn : ∀ (c : ℝ) (j : ℕ), 0 ≤ GwQ1.poisW (GwQ1.lamOf D c / 2) j := fun c j =>
    GwQ1.poisW_nonneg (by have := GwQ1.lamOf_nonneg D c; positivity) j
  have hle : ∀ (c : ℝ) (j : ℕ), GwQ1.poisW (GwQ1.lamOf D c / 2) j ≤ 1 := fun c j =>
    GwQ1.poisW_le_one (by have := GwQ1.lamOf_nonneg D c; positivity) j
  have hsum : Summable fun j : ℕ => (y / 2) ^ j / ((j + 1).factorial : ℝ) :=
    capop_summable (by positivity)
  have hy' : |y| ≤ y := (abs_of_nonneg hy).le
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (j : ℕ) (c : ℝ) => GwQ1.poisW (GwQ1.lamOf D c / 2) j * (y / 2) ^ j / ((j + 1).factorial : ℝ))
    (f := fun c => Lam4 (GwQ1.lamOf D c) y)
    (fun j _ => (y / 2) ^ j / ((j + 1).factorial : ℝ))
    (fun j => ((hc j).mul_const _ |>.div_const _).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun c _ =>
      capop_term_bound (hnn c j) (hle c j) hy' j)
    (Filter.Eventually.of_forall fun c _ => hsum)
    (by exact intervalIntegrable_const)
    (Filter.Eventually.of_forall fun c _ => by
      rw [ca_Lam4_eq]
      refine Summable.hasSum ?_
      exact Summable.of_norm_bounded hsum fun j => capop_term_bound (hnn c j) (hle c j) hy' j)
  unfold LamPop popWeight
  rw [← key.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const]

theorem ca_LamPop_cont (D : ℝ) : Continuous (LamPop D) := by
  rw [continuous_iff_continuousAt]
  intro y0
  set R : ℝ := |y0| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hs : ContinuousOn (LamPop D) (Set.Ioo (-R) R) := by
    unfold LamPop
    refine continuousOn_tsum (u := fun j : ℕ => (R / 2) ^ j / ((j + 1).factorial : ℝ))
      (fun j => ?_) (capop_summable (by positivity)) (fun j y hy => ?_)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact capop_term_bound (ca_popWeight_mem D j).1 (ca_popWeight_mem D j).2
        (abs_le.2 ⟨hy.1.le, hy.2.le⟩) j
  refine hs.continuousAt (Ioo_mem_nhds ?_ ?_)
  · have := neg_abs_le y0; have := abs_nonneg y0; linarith
  · have := le_abs_self y0; linarith

theorem ca_LamPop_nonneg (D : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ LamPop D y := by
  unfold LamPop
  exact tsum_nonneg fun j => by
    have := (ca_popWeight_mem D j).1
    positivity

end GwPaper.Cr
