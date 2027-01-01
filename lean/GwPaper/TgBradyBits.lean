-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: bit expansion of the Brady path

Sub-part Tg (group Ct), package `TgBradyBits`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma FDMT-1 item 3 / `opt_r9_fast.get_brady_E` (`W_d[:, k] = (d >> (k+1)) + ((d >> k) & 1) - ...`).

## Statement
`bradyPath L d s = Σ_{k<L} bit_{L-1-k}(s) (⌊d/2^{k+1}⌋ + bit_k(d))` for `s < 2^L`, every `d`.

## Proof plan
Induction on `L` generalising `d s`. `Finset.sum_range_succ'` splits off `k = 0` (the top bit `natBit s L`, weight
`d/2 + d%2`); the remaining terms are the IH for `d/2` at `s mod 2^L`: `natBit s (L - (k+1)) = natBit (s % 2^L) (L-1-k)`
for `k < L` (`Nat.testBit`-free: `natBit` unfolds to `/`, `%`; `Nat.mod_pow_succ`, `Nat.div_div_eq_div_mul`,
`pow_add`), `(d/2)/2^{k+1} = d/2^{k+2}` (`Nat.div_div_eq_div_mul`), `natBit (d/2) k = natBit d (k+1)`.
Top bit: `natBit s L = if s < 2^L then 0 else 1` for `s < 2^{L+1}` (`Nat.div_eq_of_lt`, `Nat.div_eq_of_lt_le`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tgbb_bit_half (d k : ℕ) : natBit (d / 2) k = natBit d (k + 1) := by
  unfold natBit
  rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

private lemma tgbb_div_half (d k : ℕ) : d / 2 / 2 ^ (k + 1) = d / 2 ^ (k + 1 + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ 2 (k + 1), mul_comm]

private lemma tgbb_bit_add (L j t : ℕ) (hj : j < L) : natBit (2 ^ L + t) j = natBit t j := by
  unfold natBit
  obtain ⟨m, rfl⟩ : ∃ m, L = j + 1 + m := ⟨L - j - 1, by omega⟩
  have h : 2 ^ (j + 1 + m) = 2 ^ j * (2 * 2 ^ m) := by
    rw [show j + 1 + m = j + (1 + m) by ring, pow_add, pow_add, pow_one]
  rw [h, Nat.mul_add_div (by positivity)]
  omega

private lemma tgbb_bit_top (L t : ℕ) (ht : t < 2 ^ L) : natBit (2 ^ L + t) L = 1 := by
  unfold natBit
  rw [Nat.add_div_of_dvd_right (dvd_refl _)]; simp [Nat.div_eq_of_lt ht]

private lemma tgbb_bit_top0 (L s : ℕ) (hs : s < 2 ^ L) : natBit s L = 0 := by
  unfold natBit
  simp [Nat.div_eq_of_lt hs]

theorem tg_brady_bits (L d s : ℕ) (hs : s < 2 ^ L) :
    bradyPath L d s = ∑ k ∈ Finset.range L, natBit s (L - 1 - k) * (d / 2 ^ (k + 1) + natBit d k) := by
  induction L generalizing d s with
  | zero =>
    have h0 : s = 0 := by simpa using hs
    subst h0
    simp [bradyPath]
  | succ L ih =>
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    rw [Finset.sum_range_succ']
    have h0 : natBit d 0 = d % 2 := by simp [natBit]
    have e0 : L + 1 - 1 - 0 = L := by omega
    rw [e0, zero_add, pow_one, h0]
    by_cases hlt : s < 2 ^ L
    · simp only [bradyPath, hlt, ite_true]
      rw [ih (d / 2) s hlt, tgbb_bit_top0 L s hlt]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show L + 1 - 1 - (k + 1) = L - 1 - k by omega, tgbb_bit_half, tgbb_div_half]
    · obtain ⟨t, rfl⟩ : ∃ t, s = 2 ^ L + t := ⟨s - 2 ^ L, by omega⟩
      have ht : t < 2 ^ L := by omega
      have hnlt : ¬ (2 ^ L + t < 2 ^ L) := by omega
      simp only [bradyPath, hnlt, ite_false, Nat.add_sub_cancel_left]
      rw [ih (d / 2) t ht, tgbb_bit_top L t ht, one_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show L + 1 - 1 - (k + 1) = L - 1 - k by omega, tgbb_bit_add L _ t (by omega),
        tgbb_bit_half, tgbb_div_half]

end GwPaper.Ct
