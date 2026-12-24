-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IdNumTools
import GwQ1.Certificate

/-!
# IdSizeLeafA3hi (sub-part Id, group Ik): numeric leaf, max-test size `≤ 1/1000` at the threshold `t = 1262811/10000`

Plain inequality `1 - α ≤ (1 - e^{-t/2}(1 + t/2))^N`, `N = nCells = 41177·10^18`, `α = 1/1000`.
50-digit value: size `1 - (1 - S)^N = 0.000999948667672`; the constants below are checked
exactly (rational arithmetic).

## Proof plan (pattern `GwQ1.size_cert_S0` + `GwQ1.size_cert_exact`; NEVER let `norm_num`/`simp` see the power `^ nCells`)
Write `S := Real.exp (-((1262811 / 10000 : ℝ) / 2)) * (1 + (1262811 / 10000 : ℝ) / 2)`; `t/2 = 63 + 14055/100000`.
1. `hS0 : (nCells : ℝ) * S ≤ 10004490 / 10000000000`: by `GwQ1.size_of_rational 63 (r := 14055/100000) (by norm_num) _ (by norm_num)`,
   which gives `(GwQ1.Ncells : ℝ) * GwQ1.chiSf 1 (2 * ((63 : ℕ) + 14055/100000)) ≤ s`; convert with `GwQ1.chiSf_one`,
   `2 * (((63:ℕ):ℝ) + 14055/100000) / 2 = (1262811/10000)/2` (`norm_num`) and `(nCells : ℝ) = (GwQ1.Ncells : ℝ)` (`norm_num [GwQ1.Ncells]`).
   Its numeric side goal `N (1 + (63 + 14055/100000)) ≤ s · 2.7182818283^63 · Σ_{i<12} r^i/i!` is closed by
   `simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num` (relative gap
   `≥ 4.6e-8`, see the log).
2. `hlog : Real.log (1 - 1/1000) ≤ -c` with `c = Σ_{i<A3hi1} α^(i+1)/(i+1) - α^(A3hi1+1)/(1-α)`: `id_log_one_sub_le (x := 1/1000) … A3hi1`
   and `ring_nf`/`linarith`.
3. `GwQ1.pow_ge_of_log nCells (S := S) (c := c) hS1 (by norm_num) hc hlog` where `hS1 : S < 1` from `hS0`
   (`S ≤ s/N < 1`) and `hc : N S/(1-S) ≤ c` from `S ≤ s/N` and the rational inequality `s/(1 - s/N) ≤ c`
   (`div_le_iff₀`, then `nlinarith` as in `GwQ1.size_cert_exact`; gap `≥ 5e-8`).
-/

open Real Finset

noncomputable section

namespace GwPaper.Ik

/-- **Size leaf**: the max test with threshold `1262811/10000` has size `≤ 1/1000` (power form). -/
theorem id_leaf_A3hi : (1 - 1 / 1000 : ℝ) ≤
    (1 - Real.exp (-((1262811 / 10000 : ℝ) / 2)) * (1 + (1262811 / 10000 : ℝ) / 2)) ^ nCells := by
  have hSnn : 0 ≤ Real.exp (-((1262811 / 10000 : ℝ) / 2)) * (1 + (1262811 / 10000 : ℝ) / 2) := by
    positivity
  have e1 : ((GwQ1.Ncells : ℕ) : ℝ) = (nCells : ℝ) := by
    norm_num [GwQ1.Ncells, nCells, GwQ2.nCells]
  have e2 : 2 * (((63 : ℕ) : ℝ) + 14055 / 100000) = (1262811 / 10000 : ℝ) := by norm_num
  have hS0 : (nCells : ℝ) * (Real.exp (-((1262811 / 10000 : ℝ) / 2)) *
      (1 + (1262811 / 10000 : ℝ) / 2)) ≤ 10004490 / 10000000000 := by
    have h : (GwQ1.Ncells : ℝ) * GwQ1.chiSf 1 (2 * (((63 : ℕ) : ℝ) + 14055 / 100000)) ≤
        10004490 / 10000000000 :=
      GwQ1.size_of_rational 63 (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
        (by norm_num)
    have e3 : GwQ1.chiSf 1 (2 * (((63 : ℕ) : ℝ) + 14055 / 100000)) =
        Real.exp (-((1262811 / 10000 : ℝ) / 2)) * (1 + (1262811 / 10000 : ℝ) / 2) := by
      rw [GwQ1.chiSf_one, e2]
    rw [e3, e1] at h
    exact h
  have hN : (10 : ℝ) ^ 22 ≤ (nCells : ℝ) := by norm_num [nCells, GwQ2.nCells]
  generalize Real.exp (-((1262811 / 10000 : ℝ) / 2)) * (1 + (1262811 / 10000 : ℝ) / 2) = S at hSnn hS0 ⊢
  have hSsmall : S ≤ 1 / 10 ^ 20 := by
    have h1 : (10 : ℝ) ^ 22 * S ≤ (nCells : ℝ) * S := mul_le_mul_of_nonneg_right hN hSnn
    linarith
  have hS1 : S < 1 := by
    have : (1 : ℝ) / 10 ^ 20 < 1 := by norm_num
    linarith
  have hlog : Real.log (1 - 1 / 1000) ≤
      -(1 / 1000 + (1 / 1000) ^ 2 / 2 - (1 / 1000) ^ 3 / (1 - 1 / 1000)) := by
    have h := id_log_one_sub_le (x := (1 / 1000 : ℝ)) (by norm_num) (by norm_num) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h ⊢
    linarith
  have hc : (nCells : ℝ) * S / (1 - S) ≤
      1 / 1000 + (1 / 1000) ^ 2 / 2 - (1 / 1000) ^ 3 / (1 - 1 / 1000) := by
    rw [div_le_iff₀ (by linarith)]
    have hcS : (1 / 1000 + (1 / 1000) ^ 2 / 2 - (1 / 1000) ^ 3 / (1 - 1 / 1000)) * S ≤ S :=
      mul_le_of_le_one_left hSnn (by norm_num)
    linarith
  exact GwQ1.pow_ge_of_log nCells hS1 (by norm_num) hc hlog

end GwPaper.Ik
