-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IdNumTools

/-!
# IdSizeLeafA2lo (sub-part Id, group Ik): numeric leaf, max-test size `> 1/100` at the threshold `t = 121592/1000`

Plain inequality `(1 - e^{-t/2}(1 + t/2))^N < 1 - α`, stated as `¬ (1 - α ≤ …)` (a `<` statement with the
exponent `nCells` hits `maximum recursion depth` in the elaborator; see `IdNumTools`), `N = nCells = 41177·10^18`, `α = 1/100`.
50-digit value: size `1 - (1 - S)^N = 0.0100015390101`; the constants below are checked
exactly (rational arithmetic).

## Proof plan (NEVER let `norm_num`/`simp` see the power `^ nCells`)
Write `S := Real.exp (-((121592 / 1000 : ℝ) / 2)) * (1 + (121592 / 1000 : ℝ) / 2)`, `s := 100518 / 10000000`; `t/2 = 60 + 796/1000`.
1. `hexp : Real.exp (((60 : ℕ) : ℝ) + 796/1000) ≤ U` with `U = 2.7182818286^60 (Σ_{i<8} r^i/i! + r^8 (8+1)/(8! 8))`:
   `id_exp_le 60 (by norm_num) (by norm_num) (m := 8) (by norm_num)`.
2. `hS : s < (nCells : ℝ) * S`: rewrite `(121592/1000)/2 = ((60:ℕ):ℝ) + 796/1000` (`norm_num`), `Real.exp_neg`, so
   `N S = N (1 + t/2) / exp(t/2)`; `lt_div_iff₀ (exp_pos _)`; `s · exp(t/2) ≤ s · U < N (1 + t/2)`, the last by
   `simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num` (relative gap `≥ 3.6e-8`).
3. `hlog : -c' ≤ Real.log (1 - 1/100)` with `c' = Σ_{i<4} α^(i+1)/(i+1) + α^(4+1)/(1-α)`: `id_log_one_sub_ge (x := 1/100) … 4`.
4. `exact id_pow_lt_of_log nCells (c := c') hS1 (by norm_num) (by norm_num at *; linarith) hlog` where `c' < s` is a rational
   inequality (`norm_num`; gap `≥ 4.7e-8`) and `hS1 : S ≤ 1` (`S ≤ 1` from `exp(t/2) ≥ 1 + t/2`, `Real.add_one_le_exp`).
-/

open Real Finset

noncomputable section

namespace GwPaper.Ik

/-- **Size leaf**: the max test with threshold `121592/1000` has size `> 1/100` (power form, strict, stated as `¬ ≤`). -/
theorem id_leaf_A2lo : ¬ ((1 - 1 / 100 : ℝ) ≤
    (1 - Real.exp (-((121592 / 1000 : ℝ) / 2)) * (1 + (121592 / 1000 : ℝ) / 2)) ^ nCells) := by
  have hx : (121592 / 1000 : ℝ) / 2 = ((60 : ℕ) : ℝ) + 796 / 1000 := by norm_num
  have hexp := id_exp_le 60 (r := 796 / 1000) (by norm_num) (by norm_num) (m := 8) (by norm_num)
  have hpos := Real.exp_pos (((60 : ℕ) : ℝ) + 796 / 1000)
  have hN : ((nCells : ℕ) : ℝ) = 41177 * 10 ^ 18 := by norm_num [nCells]
  have hS1 : Real.exp (-((121592 / 1000 : ℝ) / 2)) * (1 + (121592 / 1000 : ℝ) / 2) ≤ 1 := by
    rw [hx, Real.exp_neg, inv_mul_eq_div, div_le_one hpos]
    linarith [Real.add_one_le_exp (((60 : ℕ) : ℝ) + 796 / 1000)]
  have hS : (100518 / 10000000 : ℝ) < (nCells : ℝ) *
      (Real.exp (-((121592 / 1000 : ℝ) / 2)) * (1 + (121592 / 1000 : ℝ) / 2)) := by
    rw [hx, Real.exp_neg, hN]
    have key : (41177 * 10 ^ 18 : ℝ) * ((Real.exp (((60 : ℕ) : ℝ) + 796 / 1000))⁻¹ *
        (1 + (((60 : ℕ) : ℝ) + 796 / 1000))) =
        (41177 * 10 ^ 18 : ℝ) * (1 + (((60 : ℕ) : ℝ) + 796 / 1000)) /
          Real.exp (((60 : ℕ) : ℝ) + 796 / 1000) := by ring
    rw [key, lt_div_iff₀ hpos]
    calc (100518 / 10000000 : ℝ) * Real.exp (((60 : ℕ) : ℝ) + 796 / 1000)
        ≤ (100518 / 10000000 : ℝ) * ((2.7182818286 : ℝ) ^ 60 *
          ((∑ i ∈ range 8, (796 / 1000 : ℝ) ^ i / (i.factorial : ℝ)) +
            (796 / 1000 : ℝ) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8))) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ < (41177 * 10 ^ 18 : ℝ) * (1 + (((60 : ℕ) : ℝ) + 796 / 1000)) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
  have hc1 : (∑ i ∈ range 4, (1 / 100 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) + (1 / 100 : ℝ) ^ (4 + 1) / (1 - 1 / 100)
      ≤ 100518 / 10000000 := by
    norm_num [Finset.sum_range_succ]
  have hlog : -((∑ i ∈ range 4, (1 / 100 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) +
      (1 / 100 : ℝ) ^ (4 + 1) / (1 - 1 / 100)) ≤ Real.log (1 - 1 / 100) := by
    have h := id_log_one_sub_ge (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) 4
    linarith
  exact id_pow_lt_of_log nCells hS1 (by norm_num)
    (lt_of_le_of_lt hc1 hS) hlog

end GwPaper.Ik
