-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarPoly
import GwExponent.Algebra.DbarLower
import GwExponent.Algebra.DbarRowUpper
import GwExponent.Algebra.DbarRowCount
import GwExponent.Algebra.DbarThmD

/-!
# Part `Dbar`: the determinant barrier for split rank (headline)

**Headline in words.** The `j × j` determinant has division-free arithmetic circuits of `O(j^4)` gates
(Berkowitz 1984; cited, NOT formalised here), while every split system for `det_j` needs closure dimension
exponential in `j` (MSR Theorem D: `≥ 2^((H(1/3) - o(1)) j)`, `H(1/3) = 0.918`, for every split rule).
So the structured-circuit theorem (`sr ≤ size`, part `Str`/`Fr`) cannot be extended to general circuits
through split rank alone: for general circuits split rank is not bounded by size.

Source: `MSR.md` sect. 3 (Lemma 3.1, Theorem D, Cor D.1) and sect. 8.

Frozen headline statements (all finite, no asymptotics).
* `dbar_flat_rows_rank`: for the row-aligned split "rows `R` against the rest", the coefficient matrix of
  `det_j` (as a multilinear polynomial in its `j²` letters, `dbar_coeff_det`) has rank exactly `binom(j, |R|)`
  (generalised Laplace expansion: upper bound; grading: lower bound).
* `dbar_flat_rank_ge`: for EVERY bipartition `(A, Aᶜ)` of the letters the rank is at least the number of
  distinct weights `(rows, columns)` of `graph σ ∩ A`.
* `dbar_thmD_choose` (MSR Theorem D, closure as data): under `DbarChainOK`, `DbarClosureOK`, `kL ≤ κ < j`,
  some `k ∈ W_κ` has `binom(j, k) ≤ |W_κ| · dim U k`.

Proof plan.
* `dbar_flat_rows_rank`: `le_antisymm` of `dbar_rows_rank_le` and `dbarBlocks_card_le_rank`, rewritten with
  `dbarBlocks_rows_card`.
* `dbar_flat_rank_ge`: `dbarBlocks_card_le_rank`.
* `dbar_thmD_choose` (about 60 lines): by contradiction (`by_contra`, `push_neg`): for all `k ∈ W`,
  `|W| · dim U k < binom(j, k)`. Multiply by `k! (j-k)!` (`Nat.choose_mul_factorial_mul_factorial`, `k ≤ κ < j`):
  `|W| · dim U k · k!(j-k)! < j!`. `W` is nonempty (else `dbar_thmD` gives `j! ≤ 0`, `Nat.factorial_pos`).
  Sum: `|W| · ∑ dim U k · k!(j-k)! < |W| · j!` (`Finset.sum_lt_sum_of_nonempty`, `Finset.mul_sum`, `Finset.sum_const`),
  contradicting `|W| · dbar_thmD` (`Nat.mul_le_mul_left`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- The row-aligned flattening of `det_j` has rank exactly `binom(j, |R|)`: the upper bound
`dbar_rows_rank_le` and the grading lower bound `dbarBlocks_card_le_rank` meet at `|dbarBlocks (rows R)|`. -/
theorem dbar_flat_rows_rank (R : Finset (Fin j)) :
    (dbarFlat (dbarRows R)).rank = j.choose R.card := by
  have h1 := dbar_rows_rank_le R
  have h2 := dbarBlocks_card_le_rank (dbarRows R)
  rw [dbarBlocks_rows_card] at h1 h2
  exact le_antisymm h1 h2

/-- For every bipartition the flattening rank is at least the number of weights of the `A`-parts. -/
theorem dbar_flat_rank_ge (A : Finset (DLet j)) :
    (dbarBlocks A).card ≤ (dbarFlat A).rank := by
  exact dbarBlocks_card_le_rank A

/-- Pointwise-to-sum step of MSR Theorem D: if every window size `k` has
`|W| · dim U k < binom(j, k)`, then `|W| · ∑ dim U k · k!(j-k)! < |W| · j!`, contradicting `dbar_thmD`. -/
theorem dbar_thmD_choose (U : ℕ → Submodule ℚ (Finset (DLet j) → ℚ))
    (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hcl : DbarClosureOK U nx kL)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j) :
    ∃ k ∈ dbarWin m0 b κ, j.choose k ≤ (dbarWin m0 b κ).card * Module.finrank ℚ (U k) := by
  by_contra hcon
  push Not at hcon
  have hD := dbar_thmD U nx m0 b kL κ hok hcl hκ1 hκ2
  rcases (dbarWin m0 b κ).eq_empty_or_nonempty with hE | hne
  · -- empty window: the sum is `0`, but `j! > 0`
    rw [hE, Finset.sum_empty] at hD
    exact absurd hD (not_le.2 (Nat.factorial_pos j))
  · -- per-term bound: `|W| · dim U k · k!(j-k)! < j!`
    have hterm : ∀ k ∈ dbarWin m0 b κ,
        (dbarWin m0 b κ).card * (Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k)))
          < Nat.factorial j := by
      intro k hk
      have hkκ : k ≤ κ := by
        simp only [dbarWin, Finset.mem_filter, Finset.mem_range] at hk
        omega
      have hkj : k ≤ j := le_trans hkκ hκ2.le
      have hchoose : j.choose k * Nat.factorial k * Nat.factorial (j - k) = Nat.factorial j :=
        Nat.choose_mul_factorial_mul_factorial hkj
      have hpos : 0 < Nat.factorial k * Nat.factorial (j - k) :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
      have h := mul_lt_mul_of_pos_right (hcon k hk) hpos
      calc (dbarWin m0 b κ).card * (Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k)))
          = (dbarWin m0 b κ).card * Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k)) := by
            ring
        _ < j.choose k * (Nat.factorial k * Nat.factorial (j - k)) := h
        _ = Nat.factorial j := by rw [← hchoose]; ring
    -- sum the per-term bounds over the (nonempty) window
    have hsum : ∑ k ∈ dbarWin m0 b κ,
        (dbarWin m0 b κ).card * (Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k)))
          < ∑ _k ∈ dbarWin m0 b κ, Nat.factorial j :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
    have hlt : ∑ k ∈ dbarWin m0 b κ, Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k))
        < Nat.factorial j :=
      Nat.lt_of_mul_lt_mul_left hsum
    exact absurd hD (not_le.2 hlt)

end GwExponent.Algebra
