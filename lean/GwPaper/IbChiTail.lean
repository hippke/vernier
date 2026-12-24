-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs
import GwPaper.IbGeomTail

/-!
# IbChiTail: the lower tail `1 - chiSf m t` as an exponential-series tail (package)

`chiSf m t = e^{-x} Σ_{i ≤ m} x^i/i!` (`x = t/2`) and `e^x = Σ_i x^i/i!`, so
`1 - chiSf m t = e^{-x} Σ_{i ≥ m+1} x^i/i!`. For `0 ≤ t ≤ m + 2` consecutive terms of the tail have ratio
`x/(i+1) ≤ x/(m+2) ≤ 1/2` (`i ≥ m+1`), hence `1 - chiSf m t ≤ 2 e^{-x} x^{m+1}/(m+1)!`.
* `ib_hasSum_exp`, `ib_one_sub_chiSf_eq`, `ib_one_sub_chiSf_le`.

## Proof plan
1. `ib_hasSum_exp`: as in `GwQ1.hasSum_poisW`: `rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x`.
2. `ib_one_sub_chiSf_eq`: `(ib_hasSum_exp (t/2)).summable.sum_add_tsum_nat_add (m+1)` gives
   `Σ_{i<m+1} x^i/i! + Σ' i, x^{i+(m+1)}/(i+(m+1))! = e^x` (with `.tsum_eq`); `chiSf m t = e^{-x} · tailPoly m t` and
   `tailPoly m t` is that finite sum (`unfold GwQ1.chiSf GwQ1.tailPoly`); then `1 = e^{-x} e^x` (`← Real.exp_add`,
   `neg_add_cancel`, `Real.exp_zero`), `mul_sub`; `linarith`/`ring`.
3. `ib_one_sub_chiSf_le`: `rw [ib_one_sub_chiSf_eq]`; with `f i = x^{i+(m+1)}/(i+(m+1))!` apply
   `ib_tsum_le_of_ratio (J := 0) (ρ := 1/2)`: `range 0` sum is `0`, `f 0/(1 - 1/2) = 2 f 0`.
   Ratio: `f (i+1) = f i · x/(i+m+2)` (`pow_succ`, `Nat.factorial_succ`, `push_cast`, `field_simp`), and
   `x/(i+m+2) ≤ 1/2` since `x = t/2 ≤ (m+2)/2 ≤ (i+m+2)/2` (`div_le_iff₀`, `linarith`); `mul_le_mul_of_nonneg_left` with
   `f i ≥ 0` (`positivity`). Multiply by `e^{-x} > 0`: `mul_le_mul_of_nonneg_left`; `ring_nf` to the stated shape.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_hasSum_exp (x : ℝ) : HasSum (fun i : ℕ => x ^ i / (i.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem ib_one_sub_chiSf_eq (m : ℕ) (t : ℝ) :
    1 - GwQ1.chiSf m t =
      Real.exp (-(t / 2)) * ∑' i : ℕ, (t / 2) ^ (i + (m + 1)) / ((i + (m + 1)).factorial : ℝ) := by
  have h := (ib_hasSum_exp (t / 2)).summable.sum_add_tsum_nat_add (m + 1)
  rw [(ib_hasSum_exp (t / 2)).tsum_eq] at h
  have hc : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hP : GwQ1.chiSf m t = Real.exp (-(t / 2)) *
      ∑ i ∈ Finset.range (m + 1), (t / 2) ^ i / (i.factorial : ℝ) := by
    simp only [GwQ1.chiSf, GwQ1.tailPoly]
  rw [hP]
  linear_combination (-Real.exp (-(t / 2))) * h - hc

theorem ib_one_sub_chiSf_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (htm : t ≤ (m : ℝ) + 2) :
    1 - GwQ1.chiSf m t ≤ 2 * Real.exp (-(t / 2)) * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  rw [ib_one_sub_chiSf_eq]
  have hf0 : ∀ n : ℕ, 0 ≤ (t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ) :=
    fun n => by positivity
  have hratio : ∀ n : ℕ, (t / 2) ^ (n + 1 + (m + 1)) / ((n + 1 + (m + 1)).factorial : ℝ) ≤
      1 / 2 * ((t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ)) := by
    intro n
    have hr : (t / 2) / ((n : ℝ) + m + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have e : (t / 2) ^ (n + 1 + (m + 1)) / ((n + 1 + (m + 1)).factorial : ℝ) =
        ((t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ)) * ((t / 2) / ((n : ℝ) + m + 2)) := by
      rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      have hn : ((n : ℝ) + ((m : ℝ) + 1)) + 1 = (n : ℝ) + m + 2 := by ring
      rw [hn]
      have : ((n : ℝ) + ((m : ℝ) + 1)) ≠ 0 := by positivity
      have h2 : ((n : ℝ) + m + 2) ≠ 0 := by positivity
      have h3 : ((n : ℝ) + ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hr (hf0 n)
    linarith
  have hsum := ib_tsum_le_of_ratio (J := 0) (ρ := 1 / 2)
    (f := fun n : ℕ => (t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ))
    hf0 (by norm_num) (by norm_num) (fun n _ => hratio n)
  have h0 : (t / 2) ^ (0 + (m + 1)) / ((0 + (m + 1)).factorial : ℝ) =
      (t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    simp
  have hgoal : ∑' n : ℕ, (t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ) ≤
      2 * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.sum_range_zero, zero_add, h0]
    norm_num
    ring
  have he : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  calc Real.exp (-(t / 2)) * ∑' n : ℕ, (t / 2) ^ (n + (m + 1)) / ((n + (m + 1)).factorial : ℝ)
      ≤ Real.exp (-(t / 2)) * (2 * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hgoal he
    _ = 2 * Real.exp (-(t / 2)) * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring

end GwPaper.Ik
