-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcTail: truncating a series with non-increasing weights at order `M` (package)

Statement `cc_tail_bound`: if `c m ≥ 0`, `Σ c_m = S`, `Σ c_m r^{2m} = B` and `0 ≤ r ≤ 1`, then for every `M`
`B - c_0 ≤ Σ_{m=1}^M c_m r^{2m} + (S - c_0 - Σ_{m=1}^M c_m) r^{2(M+1)}`.
(The tail `Σ_{m > M} c_m r^{2m}` is bounded by `r^{2(M+1)} Σ_{m > M} c_m`; compare GWCeiling `laguerre_var_le_mu3`.)

## Proof plan
1. Split both sums at `M+1`: `HasSum.sum_range_add`/`sum_add_tsum_nat_add` (`(hS.summable).sum_add_tsum_nat_add (M+1)`):
   `S = Σ_{m < M+1} c_m + Σ' k, c (k+M+1)`, same for `B`.
2. `Σ_{m < M+1} = c_0 + Σ_{m ∈ Icc 1 M}` (`Finset.range_eq_Ico`, `Finset.sum_range_succ'` and
   `Finset.sum_Ico_eq_sum_range`/`Finset.range_succ` bookkeeping; or `Finset.sum_range_succ_comm` + `Nat.Icc` lemmas).
3. Tail: `c (k+M+1) r^{2(k+M+1)} ≤ c (k+M+1) r^{2(M+1)}` (`pow_le_pow_of_le_one` with `0 ≤ r^2`... i.e.
   `pow_le_pow_right_of_le_one₀`, exponent `2(M+1) ≤ 2(k+M+1)`); `Summable.tsum_le_tsum` and `tsum_mul_right`.
4. Combine with `linarith`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_tail_bound {c : ℕ → ℝ} {S B r : ℝ} (hc : ∀ m, 0 ≤ c m) (hS : HasSum c S)
    (hB : HasSum (fun m => c m * r ^ (2 * m)) B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    B - c 0 ≤ ∑ m ∈ Finset.Icc 1 M, c m * r ^ (2 * m) +
      (S - c 0 - ∑ m ∈ Finset.Icc 1 M, c m) * r ^ (2 * (M + 1)) := by
  classical
  -- split off the index 0 term of a finite sum over range (M+1)
  have hsplit : ∀ (g : ℕ → ℝ) (N : ℕ),
      ∑ m ∈ Finset.range (N + 1), g m = g 0 + ∑ m ∈ Finset.Icc 1 N, g m := by
    intro g N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      ring
  have hsumC : Summable c := hS.summable
  have hsumF : Summable (fun m => c m * r ^ (2 * m)) := hB.summable
  have hTc := hsumC.sum_add_tsum_nat_add (M + 1)
  have hTf := hsumF.sum_add_tsum_nat_add (M + 1)
  rw [hS.tsum_eq] at hTc
  rw [hB.tsum_eq] at hTf
  -- tail sums
  have hTailC : Summable (fun i => c (i + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).mpr hsumC
  have hTailF : Summable (fun i => c (i + (M + 1)) * r ^ (2 * (i + (M + 1)))) :=
    (summable_nat_add_iff (M + 1)).mpr hsumF
  have hTailBound : ∀ i : ℕ, c (i + (M + 1)) * r ^ (2 * (i + (M + 1)))
      ≤ c (i + (M + 1)) * r ^ (2 * (M + 1)) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hc _)
    apply pow_le_pow_of_le_one (by positivity) hr1
    omega
  have hUle : ∑' i, c (i + (M + 1)) * r ^ (2 * (i + (M + 1)))
      ≤ (∑' i, c (i + (M + 1))) * r ^ (2 * (M + 1)) := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum hTailBound hTailF (hTailC.mul_right _)
  have hA := hsplit c M
  have hAf := hsplit (fun m => c m * r ^ (2 * m)) M
  simp only [mul_zero, pow_zero, mul_one] at hAf
  have hTeq : S - c 0 - ∑ m ∈ Finset.Icc 1 M, c m = ∑' i, c (i + (M + 1)) := by
    linarith
  rw [hTeq]
  have hBeq : B - c 0 = ∑ m ∈ Finset.Icc 1 M, c m * r ^ (2 * m)
      + ∑' i, c (i + (M + 1)) * r ^ (2 * (i + (M + 1))) := by
    linarith
  rw [hBeq]
  linarith

end GwPaper.Cr
