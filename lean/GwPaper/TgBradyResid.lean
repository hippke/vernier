-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgBradyBits
import GwPaper.TgBinRep
import GwPaper.TgBradyPeriod

/-!
# Tg: the residual of the Brady path about the end-to-end drift line (R9 FDMT-1 as corrected by the R9 audit notes, m1)

Sub-part Tg (group Ct), package `TgBradyResid`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma FDMT-1 items 2-3; the R9 audit notes, m1 ("with D_e as the drift label, items 3-4 hold").

## Statement
* `tg_brady_resid`: `p_d(s) - d s/(2^L - 1) = Σ_{k<L} bit_{L-1-k}(s) · bradyW L d k` (all `d`, `L ≥ 1`).
* `tg_brady_end`: the end-to-end drift of index `c 2^L + d` (`d < 2^L`) is `D_e = c(2^L - 1) + d`.
* `tg_brady_sym`: `p(s) + p(2^L - 1 - s) = p(2^L - 1)` (R9 item 2 holds with `D_e` in place of `Δ`).
* `tg_brady_resid_De`: the residual about the line of slope `D_e/(2^L-1)` depends only on `d = Δ mod 2^L`
  (the exhaustive minimum over the `2^L` residues in the certifiers is complete).

## Proof plan
* resid: cast `tg_brady_bits` to `ℝ` (`Nat.cast_sum`, `Nat.cast_mul`, `Nat.cast_add`), substitute
  `s = Σ bit · 2^{L-1-k}` (`tg_bin_rep`, cast) into `d s/(2^L-1)`, `Finset.sum_sub_distrib`, `Finset.mul_sum`,
  `bradyW` unfolds; `(2:ℝ)^L - 1 ≠ 0` (`one_lt_two_pow`).
* end: `tg_brady_period` at `s = 2^L - 1`, and `bradyPath L d (2^L - 1) = d` for `d < 2^L` from `tg_brady_bits`
  (all bits of `2^L - 1` are 1: `natBit (2^L-1) j = 1` for `j < L`) and Legendre's identity
  `Σ_{k<L} (d/2^{k+1} + bit_k d) = d` (induction on `L` with `d = 2(d/2) + d%2`).
* sym: by `tg_brady_bits`, bits of `2^L - 1 - s` are the complements of the bits of `s` (`natBit` of
  `2^L - 1 - s`: `Nat.sub` and the binary representation, or induction on `L` with the definition of `bradyPath`
  directly: the left/right halves swap); sum = `Σ_k (d/2^{k+1} + bit_k d)` = the end value.
* resid_De: `tg_brady_period`, `tg_brady_end`, `push_cast`, `field_simp`, `ring`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tgbr_succ_lt (L d s : ℕ) (h : s < 2 ^ L) : bradyPath (L + 1) d s = bradyPath L (d / 2) s := by
  simp only [bradyPath, h, ite_true]

private lemma tgbr_succ_ge (L d t : ℕ) (_h : t < 2 ^ L) :
    bradyPath (L + 1) d (2 ^ L + t) = d / 2 + d % 2 + bradyPath L (d / 2) t := by
  have hn : ¬ (2 ^ L + t < 2 ^ L) := by omega
  simp only [bradyPath, hn, ite_false, Nat.add_sub_cancel_left]

private lemma tgbr_full (L d : ℕ) (hd : d < 2 ^ L) : bradyPath L d (2 ^ L - 1) = d := by
  induction L generalizing d with
  | zero =>
    have h0 : d = 0 := by simpa using hd
    subst h0
    simp [bradyPath]
  | succ L ih =>
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hp1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have e : 2 ^ (L + 1) - 1 = 2 ^ L + (2 ^ L - 1) := by omega
    have hih := ih (d / 2) (by omega)
    rw [e, tgbr_succ_ge L d (2 ^ L - 1) (by omega), hih]
    omega

theorem tg_brady_resid (L d s : ℕ) (hL : 1 ≤ L) (hs : s < 2 ^ L) :
    (bradyPath L d s : ℝ) - d * s / (2 ^ L - 1) = ∑ k ∈ Finset.range L, (natBit s (L - 1 - k) : ℝ) * bradyW L d k := by
  have hb : bradyPath L d s = ∑ k ∈ Finset.range L, natBit s (L - 1 - k) * (d / 2 ^ (k + 1) + natBit d k) :=
    tg_brady_bits L d s hs
  have hr : (s : ℝ) = ∑ k ∈ Finset.range L, (natBit s (L - 1 - k) : ℝ) * 2 ^ (L - 1 - k) := by
    exact_mod_cast tg_bin_rep L s hs
  have hcast : (bradyPath L d s : ℝ) = ∑ k ∈ Finset.range L,
      (natBit s (L - 1 - k) : ℝ) * (((d / 2 ^ (k + 1) : ℕ) : ℝ) + (natBit d k : ℝ)) := by
    rw [hb, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hcast]
  rw [Finset.sum_congr rfl (fun k _ => show (natBit s (L - 1 - k) : ℝ) * bradyW L d k
      = (natBit s (L - 1 - k) : ℝ) * (((d / 2 ^ (k + 1) : ℕ) : ℝ) + (natBit d k : ℝ))
        - (d : ℝ) * ((natBit s (L - 1 - k) : ℝ) * 2 ^ (L - 1 - k)) / (2 ^ L - 1) from by
          unfold bradyW; ring)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← hr]

theorem tg_brady_end (L c d : ℕ) (hd : d < 2 ^ L) : bradyPath L (c * 2 ^ L + d) (2 ^ L - 1) = c * (2 ^ L - 1) + d := by
  have hp1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [tg_brady_period L c d (2 ^ L - 1) (by omega), tgbr_full L d hd]

theorem tg_brady_sym (L d s : ℕ) (hs : s < 2 ^ L) :
    bradyPath L d s + bradyPath L d (2 ^ L - 1 - s) = bradyPath L d (2 ^ L - 1) := by
  induction L generalizing d s with
  | zero =>
    have h0 : s = 0 := by simpa using hs
    subst h0
    simp [bradyPath]
  | succ L ih =>
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hp1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have e2 : 2 ^ (L + 1) - 1 = 2 ^ L + (2 ^ L - 1) := by omega
    by_cases hA : s < 2 ^ L
    · have e1 : 2 ^ (L + 1) - 1 - s = 2 ^ L + (2 ^ L - 1 - s) := by omega
      have hlt : 2 ^ L - 1 - s < 2 ^ L := by omega
      rw [e1, e2, tgbr_succ_lt L d s hA, tgbr_succ_ge L d (2 ^ L - 1 - s) hlt,
        tgbr_succ_ge L d (2 ^ L - 1) (by omega)]
      have ih' := ih (d / 2) s hA
      omega
    · obtain ⟨t, rfl⟩ : ∃ t, s = 2 ^ L + t := ⟨s - 2 ^ L, by omega⟩
      have ht : t < 2 ^ L := by omega
      have e3 : 2 ^ (L + 1) - 1 - (2 ^ L + t) = 2 ^ L - 1 - t := by omega
      have hlt : 2 ^ L - 1 - t < 2 ^ L := by omega
      rw [e3, e2, tgbr_succ_ge L d t ht, tgbr_succ_lt L d (2 ^ L - 1 - t) hlt,
        tgbr_succ_ge L d (2 ^ L - 1) (by omega)]
      have ih' := ih (d / 2) t ht
      omega

theorem tg_brady_resid_De (L c d s : ℕ) (hL : 1 ≤ L) (hd : d < 2 ^ L) (hs : s < 2 ^ L) :
    (bradyPath L (c * 2 ^ L + d) s : ℝ) - ((c * (2 ^ L - 1) + d : ℕ) : ℝ) * s / (2 ^ L - 1) =
      (bradyPath L d s : ℝ) - d * s / (2 ^ L - 1) := by
  have hp1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hnat : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hR : (2 : ℝ) ≤ 2 ^ L := by exact_mod_cast hnat
  have hper : bradyPath L (c * 2 ^ L + d) s = c * s + bradyPath L d s := tg_brady_period L c d s hs
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := ne_of_gt (by linarith)
  have hc : ((c * (2 ^ L - 1) + d : ℕ) : ℝ) = c * ((2 : ℝ) ^ L - 1) + d := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1]
    push_cast
    ring
  rw [hper, hc]
  push_cast
  field_simp
  ring

end GwPaper.Ct
