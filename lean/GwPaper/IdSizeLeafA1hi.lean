-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwPaper.IdNumTools
import GwQ1.Certificate

/-!
# IdSizeLeafA1hi (sub-part Id, group Ik): numeric leaf, max-test size `≤ 1/10` at the threshold `t = 1168140/10000`

Plain inequality `1 - α ≤ (1 - e^{-t/2}(1 + t/2))^N`, `N = nCells = 41177·10^18`, `α = 1/10`.
50-digit value: size `1 - (1 - S)^N = 0.0999948978818`; the constants below are checked
exactly (rational arithmetic).

## Proof plan (pattern `GwQ1.size_cert_S0` + `GwQ1.size_cert_exact`; NEVER let `norm_num`/`simp` see the power `^ nCells`)
Write `S := Real.exp (-((1168140 / 10000 : ℝ) / 2)) * (1 + (1168140 / 10000 : ℝ) / 2)`; `t/2 = 58 + 407/1000`.
1. `hS0 : (nCells : ℝ) * S ≤ 1053549 / 10000000`: by `GwQ1.size_of_rational 58 (r := 407/1000) (by norm_num) _ (by norm_num)`,
   which gives `(GwQ1.Ncells : ℝ) * GwQ1.chiSf 1 (2 * ((58 : ℕ) + 407/1000)) ≤ s`; convert with `GwQ1.chiSf_one`,
   `2 * (((58:ℕ):ℝ) + 407/1000) / 2 = (1168140/10000)/2` (`norm_num`) and `(nCells : ℝ) = (GwQ1.Ncells : ℝ)` (`norm_num [GwQ1.Ncells]`).
   Its numeric side goal `N (1 + (58 + 407/1000)) ≤ s · 2.7182818283^58 · Σ_{i<12} r^i/i!` is closed by
   `simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num` (relative gap
   `≥ 4.6e-8`, see the log).
2. `hlog : Real.log (1 - 1/10) ≤ -c` with `c = Σ_{i<A1hi1} α^(i+1)/(i+1) - α^(A1hi1+1)/(1-α)`: `id_log_one_sub_le (x := 1/10) … A1hi1`
   and `ring_nf`/`linarith`.
3. `GwQ1.pow_ge_of_log nCells (S := S) (c := c) hS1 (by norm_num) hc hlog` where `hS1 : S < 1` from `hS0`
   (`S ≤ s/N < 1`) and `hc : N S/(1-S) ≤ c` from `S ≤ s/N` and the rational inequality `s/(1 - s/N) ≤ c`
   (`div_le_iff₀`, then `nlinarith` as in `GwQ1.size_cert_exact`; gap `≥ 5e-8`).
-/

open Real Finset

noncomputable section

namespace GwPaper.Ik

/-- Abstract criterion: `N S ≤ 0.1053549` with `N = nCells` gives `1 - 1/10 ≤ (1 - S)^N`. -/
private theorem id_leaf_A1hi_aux (S : ℝ)
    (hS0 : (41177000000000000000000 : ℝ) * S ≤ 1053549 / 10000000) :
    (1 - 1 / 10 : ℝ) ≤ (1 - S) ^ nCells := by
  have hS1 : S < 1 := by linarith
  have hNc : ((nCells : ℕ) : ℝ) = 41177000000000000000000 := by
    norm_num [nCells, GwQ2.nCells]
  have hc : ((nCells : ℕ) : ℝ) * S / (1 - S) ≤ 10536 / 100000 := by
    rw [hNc, div_le_iff₀ (by linarith)]
    linarith
  have hlog : Real.log (1 - 1 / 10) ≤ -(10536 / 100000) := by
    have h := id_log_one_sub_le (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num) 6
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  exact GwQ1.pow_ge_of_log nCells hS1 (by norm_num) hc hlog

/-- **Size leaf**: the max test with threshold `1168140/10000` has size `≤ 1/10` (power form). -/
theorem id_leaf_A1hi : (1 - 1 / 10 : ℝ) ≤
    (1 - Real.exp (-((1168140 / 10000 : ℝ) / 2)) * (1 + (1168140 / 10000 : ℝ) / 2)) ^ nCells := by
  -- numeric core: `N · S ≤ 0.1053549` for `S = e^{-t/2}(1 + t/2)`, `t/2 = 58 + 407/1000`
  have hnum : (GwQ1.Ncells : ℝ) * (1 + (((58 : ℕ) : ℝ) + 407 / 1000)) ≤
      1053549 / 10000000 * ((2.7182818283 : ℝ) ^ 58 *
        ∑ i ∈ Finset.range 12, (407 / 1000 : ℝ) ^ i / (i.factorial : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h := GwQ1.size_of_rational 58 (r := 407 / 1000) (s := 1053549 / 10000000)
    (by norm_num) hnum (by norm_num)
  have e1 : (2 : ℝ) * (((58 : ℕ) : ℝ) + 407 / 1000) = 1168140 / 10000 := by norm_num
  have hNc' : ((GwQ1.Ncells : ℕ) : ℝ) = 41177000000000000000000 := by
    norm_num [GwQ1.Ncells]
  rw [e1, GwQ1.chiSf_one, hNc'] at h
  exact id_leaf_A1hi_aux _ h

end GwPaper.Ik
