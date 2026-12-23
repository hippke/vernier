-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): every non-degenerate sorted tuple has a type `(p, i, j)`

Difficulty: medium.

Statement: if `l ∈ grid8 n` is sorted and not degenerate, there are `p`, `i ≤ log₂ n` and `j < i`
with `Typ8 p i j l`.

Plan.
* `pdist_le_half`: for sorted `l`, `2 · pdist l k ≤ l 7 - l 0` (`l 0 ≤ l k ≤ l 7` from
  monotonicity, `Fin.monotone_iff_le_succ`; `pdist` is a `min`, `omega`).
* `cover_typ`: take `p` maximizing `pdist l` (`Finset.exists_max_image univ`). Non-degenerate gives
  `k` with `l 0 < l k < l 7`, so `pdist l p ≥ pdist l k ≥ 1` and `l 7 - l 0 ≥ 2`.
  `i = Nat.log 2 (l 7 - l 0)`, `j = Nat.log 2 (pdist l p)`: `Nat.pow_log_le_self`,
  `Nat.lt_pow_succ_log_self`. `i ≤ Nat.log 2 n` from `2^i ≤ l 7 - l 0 < n` (`Nat.le_log_of_pow_le`
  or `Nat.pow_le_iff_le_log`). `j < i` from `2^j ≤ pdist ≤ (l 7 - l 0)/2 < 2^i`
  (`Nat.pow_lt_pow_iff_right`).
-/

open Finset

namespace GwExponent.Algebra

/-- A sorted 8-tuple is monotone (the consecutive-entry form gives `Monotone`). -/
private theorem sorted8_mono (l : Fin 8 → ℕ) (hs : Sorted8 l) : Monotone l :=
  Fin.monotone_iff_le_succ.mpr hs

/-- For sorted `l`, every entry lies between the extremes: `l 0 ≤ l k ≤ l 7`. -/
private theorem sorted8_bounds (l : Fin 8 → ℕ) (hs : Sorted8 l) (k : Fin 8) :
    l 0 ≤ l k ∧ l k ≤ l 7 :=
  ⟨sorted8_mono l hs (Fin.zero_le k), sorted8_mono l hs (by fin_cases k <;> decide)⟩

/-- The distance of an entry to the nearer extreme is at most half the diameter. -/
theorem pdist_le_half (l : Fin 8 → ℕ) (hs : Sorted8 l) (k : Fin 8) : 2 * pdist l k ≤ l 7 - l 0 := by
  obtain ⟨h0, h7⟩ := sorted8_bounds l hs k
  unfold pdist
  omega

theorem cover_typ (n : ℕ) (l : Fin 8 → ℕ) (hl : l ∈ grid8 n) (hs : Sorted8 l) (hd : ¬ Degen8 l) :
    ∃ p : Fin 8, ∃ i ∈ range (Nat.log 2 n + 1), ∃ j ∈ range i, Typ8 p i j l := by
  -- all entries are `< n`
  have hlt : ∀ a, l a < n := by
    intro a
    have := (Fintype.mem_piFinset).mp hl a
    exact Finset.mem_range.mp this
  -- the pivot maximizes `pdist`
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image univ (pdist l) ⟨0, mem_univ _⟩
  -- a non-degenerate sorted tuple has an interior entry `k`
  obtain ⟨k, hkA, hkB⟩ : ∃ k, l k ≠ l 0 ∧ l k ≠ l 7 := by
    unfold Degen8 at hd
    simpa only [not_forall, not_or] using hd
  obtain ⟨hk0, hk7⟩ := sorted8_bounds l hs k
  have hk0' : l 0 < l k := lt_of_le_of_ne hk0 (fun h => hkA h.symm)
  have hk7' : l k < l 7 := lt_of_le_of_ne hk7 hkB
  -- the diameter is at least 2 and at most `n - 1`
  have hD2 : 2 ≤ l 7 - l 0 := by omega
  have hDn : l 7 - l 0 ≤ n := by have := hlt 7; omega
  -- the pivot has positive distance
  have hpk : 1 ≤ pdist l k := by unfold pdist; omega
  have hpp : 1 ≤ pdist l p := le_trans hpk (hp k (mem_univ _))
  have hdiam : 2 * pdist l p ≤ l 7 - l 0 := pdist_le_half l hs p
  -- the scales
  set i := Nat.log 2 (l 7 - l 0) with hi
  set j := Nat.log 2 (pdist l p) with hj
  have hi1 : 2 ^ i ≤ l 7 - l 0 := Nat.pow_log_le_self 2 (by omega)
  have hi2 : l 7 - l 0 < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hj1 : 2 ^ j ≤ pdist l p := Nat.pow_log_le_self 2 (by omega)
  have hj2 : pdist l p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  -- `i ≤ log₂ n`
  have hin : i ≤ Nat.log 2 n := Nat.log_mono_right hDn
  -- `j < i`: `2^j ≤ pdist l p < 2^i`
  have hpi : pdist l p < 2 ^ i := by
    have : 2 * pdist l p < 2 ^ (i + 1) := lt_of_le_of_lt hdiam hi2
    rw [pow_succ] at this
    omega
  have hji : j < i := by
    by_contra hcon
    have h1 : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hcon)
    omega
  refine ⟨p, i, Finset.mem_range.mpr (Nat.lt_succ_of_le hin), j, Finset.mem_range.mpr hji, ?_⟩
  exact ⟨hi1, hi2, hj1, hj2, fun k => hp k (mem_univ _)⟩

end GwExponent.Algebra
