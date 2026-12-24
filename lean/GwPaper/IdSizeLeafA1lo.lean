-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IdNumTools

/-!
# IdSizeLeafA1lo (sub-part Id, group Ik): numeric leaf, max-test size `> 1/10` at the threshold `t = 1168137/10000`

Plain inequality `(1 - e^{-t/2}(1 + t/2))^N < 1 - α`, stated as `¬ (1 - α ≤ …)` (a `<` statement with the
exponent `nCells` hits `maximum recursion depth` in the elaborator; see `IdNumTools`), `N = nCells = 41177·10^18`, `α = 1/10`.
50-digit value: size `1 - (1 - S)^N = 0.100008882373`; the constants below are checked
exactly (rational arithmetic).

## Proof plan (NEVER let `norm_num`/`simp` see the power `^ nCells`)
Write `S := Real.exp (-((1168137 / 10000 : ℝ) / 2)) * (1 + (1168137 / 10000 : ℝ) / 2)`, `s := 1053703 / 10000000`; `t/2 = 58 + 40685/100000`.
1. `hexp : Real.exp (((58 : ℕ) : ℝ) + 40685/100000) ≤ U` with `U = 2.7182818286^58 (Σ_{i<8} r^i/i! + r^8 (8+1)/(8! 8))`:
   `id_exp_le 58 (by norm_num) (by norm_num) (m := 8) (by norm_num)`.
2. `hS : s < (nCells : ℝ) * S`: rewrite `(1168137/10000)/2 = ((58:ℕ):ℝ) + 40685/100000` (`norm_num`), `Real.exp_neg`, so
   `N S = N (1 + t/2) / exp(t/2)`; `lt_div_iff₀ (exp_pos _)`; `s · exp(t/2) ≤ s · U < N (1 + t/2)`, the last by
   `simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num` (relative gap `≥ 3.6e-8`).
3. `hlog : -c' ≤ Real.log (1 - 1/10)` with `c' = Σ_{i<6} α^(i+1)/(i+1) + α^(6+1)/(1-α)`: `id_log_one_sub_ge (x := 1/10) … 6`.
4. `exact id_pow_lt_of_log nCells (c := c') hS1 (by norm_num) (by norm_num at *; linarith) hlog` where `c' < s` is a rational
   inequality (`norm_num`; gap `≥ 4.7e-8`) and `hS1 : S ≤ 1` (`S ≤ 1` from `exp(t/2) ≥ 1 + t/2`, `Real.add_one_le_exp`).
-/

open Real Finset

noncomputable section

namespace GwPaper.Ik

/-- **Size leaf**: the max test with threshold `1168137/10000` has size `> 1/10` (power form, strict, stated as `¬ ≤`). -/
theorem id_leaf_A1lo : ¬ ((1 - 1 / 10 : ℝ) ≤
    (1 - Real.exp (-((1168137 / 10000 : ℝ) / 2)) * (1 + (1168137 / 10000 : ℝ) / 2)) ^ nCells) := by
  have hsplit : (1168137 / 10000 : ℝ) / 2 = ((58 : ℕ) : ℝ) + 40685 / 100000 := by norm_num
  have hNc : ((nCells : ℕ) : ℝ) = 41177 * 10 ^ 18 := by
    unfold nCells GwQ2.nCells
    norm_num
  -- size lower bound: s < N S (Taylor upper bound on exp at 58.40685)
  have hS : (1053703 / 10000000 : ℝ) < ((nCells : ℕ) : ℝ) *
      (Real.exp (-((1168137 / 10000 : ℝ) / 2)) * (1 + (1168137 / 10000 : ℝ) / 2)) := by
    rw [hsplit, Real.exp_neg]
    have hE := id_exp_le 58 (r := (40685 / 100000 : ℝ)) (by norm_num) (by norm_num) (m := 8) (by norm_num)
    have hEpos := Real.exp_pos (((58 : ℕ) : ℝ) + 40685 / 100000)
    have hkey : (1053703 / 10000000 : ℝ) * Real.exp (((58 : ℕ) : ℝ) + 40685 / 100000) <
        ((nCells : ℕ) : ℝ) * (1 + (((58 : ℕ) : ℝ) + 40685 / 100000)) := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE (by norm_num)) ?_
      rw [hNc]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hdiv : ((nCells : ℕ) : ℝ) * ((Real.exp (((58 : ℕ) : ℝ) + 40685 / 100000))⁻¹ *
        (1 + (((58 : ℕ) : ℝ) + 40685 / 100000))) =
        ((nCells : ℕ) : ℝ) * (1 + (((58 : ℕ) : ℝ) + 40685 / 100000)) /
          Real.exp (((58 : ℕ) : ℝ) + 40685 / 100000) := by ring
    rw [hdiv, lt_div_iff₀ hEpos]
    exact hkey
  -- S ≤ 1
  have hS1 : Real.exp (-((1168137 / 10000 : ℝ) / 2)) * (1 + (1168137 / 10000 : ℝ) / 2) ≤ 1 := by
    have h := Real.add_one_le_exp ((1168137 / 10000 : ℝ) / 2)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  -- -log(9/10) ≤ c = 0.1053607 (Taylor lower bound of log with 6 terms and tail)
  have hl := id_log_one_sub_ge (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num) 6
  have hsum : (∑ i ∈ range 6, (1 / 10 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 10 : ℝ) ^ (6 + 1) / (1 - 1 / 10) ≤
      (1053607 / 10000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hlog : -(1053607 / 10000000 : ℝ) ≤ Real.log (1 - 1 / 10) := by
    linarith
  exact id_pow_lt_of_log nCells hS1 (by norm_num) (by linarith [hS]) hlog

end GwPaper.Ik
