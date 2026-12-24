-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbLrSeries
import GwPaper.IbCSq

/-!
# IbSqSeries: `Λ(y)² = e^{-λ} Σ_n cSq n (λy⁺/4)ⁿ` (package)

Cauchy product of `Σ_j ibA z j` with itself (`z ≥ 0`, absolutely convergent):
`(Σ_j ibA z j)² = Σ_n Σ_{j ≤ n} ibA z j · ibA z (n-j) = Σ_n cSq n zⁿ`.
* `ib_ibA_mul`: `ibA z j · ibA z (n-j) = zⁿ/(j!(j+1)!(n-j)!(n-j+1)!)` for `j ≤ n`;
* `ib_sum_ibA_mul`: `Σ_{j ≤ n} ibA z j · ibA z (n-j) = cSq n · zⁿ`;
* `ib_summable_cSq_mul`: `n ↦ cSq n zⁿ` is summable (`z ≥ 0`);
* `ib_tsum_ibA_sq`: `(Σ' j, ibA z j)² = Σ' n, cSq n zⁿ`;
* `ib_lr_sq_series`: `(ncx2LR λ y)² = e^{-λ} Σ' n, cSq n (λ y⁺/4)ⁿ` for every `y`.

## Proof plan
1. `ib_ibA_mul`: `unfold ibA`; `← pow_add`, `Nat.add_sub_cancel' hj` (`j + (n - j) = n`); `div_mul_div_comm`; `ring`.
2. `ib_sum_ibA_mul`: `unfold cSq`; `Finset.sum_mul`; `Finset.sum_congr rfl` with `ib_ibA_mul` (`Finset.mem_range`,
   `Nat.lt_succ_iff`), `div_eq_mul_one_div`, `mul_comm`.
3. `ib_summable_cSq_mul`: `hn : Summable fun j => ‖ibA z j‖` from `ib_summable_ibA hz` and `Real.norm_of_nonneg (ib_ibA_nonneg hz j)`
   (`Summable.congr`); `(summable_sum_mul_range_of_summable_norm' hn (ib_summable_ibA hz) hn (ib_summable_ibA hz)).congr`
   with `ib_sum_ibA_mul` (direction: `funext`, `.symm`).
4. `ib_tsum_ibA_sq`: `sq`, `tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn hn`, `tsum_congr` with `ib_sum_ibA_mul`.
5. `ib_lr_sq_series`: `rw [ib_ncx2LR_max, ib_lrSeries_eq lam (le_max_right y 0), mul_pow, ib_tsum_ibA_sq (by positivity)]`;
   `(e^{-λ/2})² = e^{-λ}`: `← Real.exp_nat_mul` or `sq`, `← Real.exp_add`, `ring_nf`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_ibA_mul (z : ℝ) {n j : ℕ} (hj : j ≤ n) :
    ibA z j * ibA z (n - j) = z ^ n * (1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) *
      ((n - j).factorial : ℝ) * ((n - j + 1).factorial : ℝ))) := by
  have hz : z ^ n = z ^ j * z ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  unfold ibA
  rw [hz]
  field_simp

theorem ib_sum_ibA_mul (z : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), ibA z j * ibA z (n - j) = cSq n * z ^ n := by
  unfold cSq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ib_ibA_mul z hj']
  ring

theorem ib_summable_cSq_mul {z : ℝ} (hz : 0 ≤ z) : Summable (fun n : ℕ => cSq n * z ^ n) := by
  have hn : Summable fun j => ‖ibA z j‖ :=
    (ib_summable_ibA hz).congr (fun j => (Real.norm_of_nonneg (ib_ibA_nonneg hz j)).symm)
  refine (summable_sum_mul_range_of_summable_norm' hn (ib_summable_ibA hz) hn
    (ib_summable_ibA hz)).congr (fun n => ?_)
  exact ib_sum_ibA_mul z n

theorem ib_tsum_ibA_sq {z : ℝ} (hz : 0 ≤ z) :
    (∑' j : ℕ, ibA z j) ^ 2 = ∑' n : ℕ, cSq n * z ^ n := by
  have hn : Summable fun j => ‖ibA z j‖ :=
    (ib_summable_ibA hz).congr (fun j => (Real.norm_of_nonneg (ib_ibA_nonneg hz j)).symm)
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn hn]
  exact tsum_congr (fun n => ib_sum_ibA_mul z n)

theorem ib_lr_sq_series (lam : ℝ≥0) (y : ℝ) :
    (GwQ1.ncx2LR lam y) ^ 2 =
      Real.exp (-(lam : ℝ)) * ∑' n : ℕ, cSq n * ((lam : ℝ) * max y 0 / 4) ^ n := by
  have hz : 0 ≤ (lam : ℝ) * max y 0 / 4 := by positivity
  rw [ib_ncx2LR_max, ib_lrSeries_eq lam (le_max_right y 0), mul_pow, ib_tsum_ibA_sq hz]
  congr 1
  rw [sq, ← Real.exp_add]
  ring_nf

end GwPaper.Ik
