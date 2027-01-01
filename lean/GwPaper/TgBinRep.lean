-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: binary representation with the top bit first

Sub-part Tg (group Ct), package `TgBinRep`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma FDMT-1 (`s = sum_j s_j 2^j`).

## Statement
`s = Σ_{k<L} bit_{L-1-k}(s) 2^{L-1-k}` for `s < 2^L`.

## Proof plan
Reindex `k ↦ L-1-k` (`Finset.sum_range_reflect`) to `Σ_{j<L} natBit s j 2^j`; induction on `L` with
`Nat.div_add_mod` (`s = 2 (s/2) + s%2`), `natBit s (j+1) = natBit (s/2) j` (`Nat.div_div_eq_div_mul`, `pow_succ`),
`Finset.sum_range_succ'`, `Finset.mul_sum`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Bit `j+1` of `s` is bit `j` of `s / 2`. -/
private lemma tg_natBit_succ (s j : ℕ) : natBit s (j + 1) = natBit (s / 2) j := by
  unfold natBit
  rw [Nat.div_div_eq_div_mul, pow_succ']

/-- Binary expansion with the bottom bit first (induction on `L`). -/
private lemma tg_bin_rep_aux (L : ℕ) : ∀ s : ℕ, s < 2 ^ L → s = ∑ j ∈ Finset.range L, natBit s j * 2 ^ j := by
  induction L with
  | zero =>
    intro s hs
    have h0 : s = 0 := by simpa using hs
    subst h0
    simp
  | succ L ih =>
    intro s hs
    have hdiv : s / 2 < 2 ^ L := by
      rw [pow_succ, mul_comm] at hs
      exact Nat.div_lt_of_lt_mul hs
    have ih' := ih (s / 2) hdiv
    have hsum : ∑ j ∈ Finset.range L, natBit s (j + 1) * 2 ^ (j + 1)
        = 2 * ∑ j ∈ Finset.range L, natBit (s / 2) j * 2 ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [tg_natBit_succ, pow_succ]
      ring
    rw [Finset.sum_range_succ', hsum, ← ih']
    simp only [natBit, pow_zero, mul_one, Nat.div_one]
    omega

theorem tg_bin_rep (L s : ℕ) (hs : s < 2 ^ L) :
    s = ∑ k ∈ Finset.range L, natBit s (L - 1 - k) * 2 ^ (L - 1 - k) := by
  calc s = ∑ j ∈ Finset.range L, natBit s j * 2 ^ j := tg_bin_rep_aux L s hs
    _ = ∑ k ∈ Finset.range L, natBit s (L - 1 - k) * 2 ^ (L - 1 - k) :=
      (Finset.sum_range_reflect (fun j => natBit s j * 2 ^ j) L).symm

end GwPaper.Ct
