-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcFdmtDefs

/-!
# Part Lc: closed form and end points of the Brady track (package `LcBradyClosed`)

Statements (all for the Brady track `bradyTrack L d s` of `LcFdmtDefs`, `d ∈ ℤ` arbitrary):
* `lc_ceil_half`: `(d + 1) / 2 = d - d / 2` (ceiling of `d/2` = `d` minus its floor; `Int` division).
* `lc_brady_closed`: for `s < 2^L`, `bradyTrack L d s = bradyClosed L d s`
  `= ∑_{k < L} [bit k of s] (d / 2^(L-1-k) - d / 2^(L-k))`.
* `lc_brady_zero`: `bradyTrack L d 0 = 0` (the first leaf is read unshifted).
* `lc_brady_last`: `bradyTrack L d (2^L - 1) = d - d / 2^L` (the last leaf is read `d - ⌊d/2^L⌋` bins earlier).
* `lc_brady_last_of_lt`: for `0 ≤ d < 2^L`, `bradyTrack L d (2^L - 1) = d`: the node of drift `d` reads the last
  of its `2^L` leaves exactly `d` bins away from the first (Vernier's drift strips use `0 ≤ d ≤ M - 1`, `M = 2^L`).

Proof plans.
* `lc_ceil_half`: `omega` (it handles `Int` division by the literal `2`), or `Int.ediv_add_emod` case split on `d % 2`.
* `lc_brady_zero`: induction on `L`; `0 < 2^L` (`Nat.pos_pow_of_pos`/`pow_pos`) gives the `if_pos` branch.
* `lc_brady_last`: induction on `L`. `L = 0`: `bradyTrack 0 d 0 = 0` and `d - d / 1 = 0` (`Int.ediv_one`).
  `L + 1`: `2^(L+1) - 1 ≥ 2^L` so the `else` branch; `(2^(L+1) - 1) - 2^L = 2^L - 1` (`omega` after `pow_succ`);
  IH at `d / 2`: `(d+1)/2 + (d/2 - (d/2)/2^L)`; `(d/2)/2^L = d/(2 * 2^L) = d / 2^(L+1)`
  (`Int.ediv_ediv_of_nonneg (by norm_num : (0:ℤ) ≤ 2)`, `pow_succ`, `mul_comm`); finish with `lc_ceil_half` and `ring`.
  Casts: `((2:ℕ)^L : ℤ) = (2:ℤ)^L` by `push_cast`.
* `lc_brady_last_of_lt`: `Int.ediv_eq_zero_of_lt` (`0 ≤ d`, `d < 2^L`) in `lc_brady_last`.
* `lc_brady_closed`: induction on `L` generalising `d s`. `L = 0`: both sides `0` (`Finset.range_zero`, `sum_empty`).
  `L + 1`: `Finset.sum_range_succ` splits off `k = L`, whose term is `[bit L of s] (d / 2^0 - d / 2^1) =
  [2^L ≤ s] (d - d/2)` (`Nat.testBit` of `s < 2^(L+1)`: `Nat.testBit_lt_two_pow`-type facts, or write
  `s = 2^L + s'` and use `Nat.testBit_two_pow_add_eq`; for `s < 2^L` use `Nat.testBit_eq_false_of_lt`).
  For `k < L`: `L + 1 - 1 - k = L - 1 - k + 1` and `d / 2^(m+1) = (d/2) / 2^m` (`Int.ediv_ediv_of_nonneg`, `pow_succ'`),
  so the remaining sum is `bradyClosed L (d/2) s` resp. `bradyClosed L (d/2) (s - 2^L)` (bits `k < L` of `2^L + s'`
  equal those of `s'`: `Nat.testBit_two_pow_add_gt` / `Nat.testBit_two_pow_add_eq` family, or
  `Nat.testBit` via `Nat.shiftRight` and `Nat.add_mod`). Conclude with the IH and `lc_ceil_half`.
  Numerical check of the closed form, including negative drifts.
-/

namespace GwPaper.Lc

private theorem lcb_div_pow (d : ℤ) (m : ℕ) : d / 2 / 2 ^ m = d / 2 ^ (m + 1) := by
  rw [Int.ediv_ediv_of_nonneg (by norm_num : (0:ℤ) ≤ 2), pow_succ']

theorem lc_ceil_half (d : ℤ) : (d + 1) / 2 = d - d / 2 := by
  omega

theorem lc_brady_zero (L : ℕ) (d : ℤ) : bradyTrack L d 0 = 0 := by
  induction L generalizing d with
  | zero => simp [bradyTrack]
  | succ L ih =>
    have h : (0:ℕ) < 2 ^ L := by positivity
    simp only [bradyTrack, if_pos h]
    exact ih _

theorem lc_brady_last (L : ℕ) (d : ℤ) : bradyTrack L d (2 ^ L - 1) = d - d / 2 ^ L := by
  induction L generalizing d with
  | zero => simp [bradyTrack]
  | succ L ih =>
    have h1 : ¬ (2 ^ (L + 1) - 1 < 2 ^ L) := by
      have : 0 < 2 ^ L := by positivity
      rw [pow_succ]; omega
    have h2 : 2 ^ (L + 1) - 1 - 2 ^ L = 2 ^ L - 1 := by
      have : 0 < 2 ^ L := by positivity
      rw [pow_succ]; omega
    simp only [bradyTrack, if_neg h1, h2]
    rw [ih, lcb_div_pow, lc_ceil_half]
    ring

theorem lc_brady_last_of_lt (L : ℕ) {d : ℤ} (h0 : 0 ≤ d) (hd : d < 2 ^ L) :
    bradyTrack L d (2 ^ L - 1) = d := by
  rw [lc_brady_last, Int.ediv_eq_zero_of_lt h0 hd]
  ring

theorem lc_brady_closed (L : ℕ) (d : ℤ) {s : ℕ} (hs : s < 2 ^ L) :
    bradyTrack L d s = bradyClosed L d s := by
  induction L generalizing d s with
  | zero => simp [bradyTrack, bradyClosed]
  | succ L ih =>
    -- common sum identity: the `k < L` terms of level `L + 1` are the terms of `bradyClosed L (d/2)`
    have key : ∀ s' : ℕ, (∑ k ∈ Finset.range L,
        (if s'.testBit k then d / 2 ^ (L + 1 - 1 - k) - d / 2 ^ (L + 1 - k) else 0))
        = bradyClosed L (d / 2) s' := by
      intro s'
      unfold bradyClosed
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have e1 : L + 1 - 1 - k = (L - 1 - k) + 1 := by omega
      have e2 : L + 1 - k = (L - k) + 1 := by omega
      rw [e1, e2, ← lcb_div_pow, ← lcb_div_pow]
    unfold bradyClosed
    rw [Finset.sum_range_succ]
    have top : ∀ s' : ℕ, d / 2 ^ (L + 1 - 1 - L) - d / 2 ^ (L + 1 - L) = d - d / 2 := by
      intro s'
      have e1 : L + 1 - 1 - L = 0 := by omega
      have e2 : L + 1 - L = 1 := by omega
      rw [e1, e2]; simp
    by_cases h : s < 2 ^ L
    · have hb : s.testBit L = false := Nat.testBit_eq_false_of_lt h
      simp only [bradyTrack, if_pos h, hb]
      rw [ih _ h, key s]
      simp [bradyClosed]
    · have h' : 2 ^ L ≤ s := not_lt.mp h
      obtain ⟨s', rfl⟩ : ∃ s', s = 2 ^ L + s' := ⟨s - 2 ^ L, by omega⟩
      have hs' : s' < 2 ^ L := by rw [pow_succ] at hs; omega
      have hb : (2 ^ L + s').testBit L = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hs']; rfl
      have hk : ∀ k ∈ Finset.range L, (2 ^ L + s').testBit k = s'.testBit k := fun k hk =>
        Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk) s'
      have key2 : (∑ k ∈ Finset.range L,
          (if (2 ^ L + s').testBit k then d / 2 ^ (L + 1 - 1 - k) - d / 2 ^ (L + 1 - k) else 0))
          = bradyClosed L (d / 2) s' := by
        rw [← key s']
        exact Finset.sum_congr rfl fun k hk' => by rw [hk k hk']
      have h3 : 2 ^ L + s' - 2 ^ L = s' := by omega
      simp only [bradyTrack, if_neg h, h3, hb]
      rw [ih _ hs', key2, top 0, lc_ceil_half]
      simp
      ring

end GwPaper.Lc
