-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcIntCount: integer points of a 1-d interval (package of sub-part Tc, group Ct)

Statements:
* `tc_card_int_diff`: a finite set of integers whose pairwise differences are `≤ ℓ` has at most `⌊ℓ⌋₊ + 1`
  elements;
* `tc_card_int_scaled`: the integers `j` with `c + α j ∈ [lo, hi]` (`α ≠ 0`) number at most
  `⌊(hi - lo)/|α|⌋₊ + 1` (for every offset `c`: every shift).
Used by `TcWinCount` and `TcRectCount`.

Proof plans.
* `tc_card_int_diff` (15-30 lines): if `T = ∅` trivial. Else let `m = T.min' hT`. The map `j ↦ (j - m).toNat` sends
  `T` into `Finset.range (⌊ℓ⌋₊ + 1)`: `0 ≤ j - m` (`Finset.min'_le`) and
  `((j - m).toNat : ℝ) = (j : ℝ) - m ≤ ℓ` (`Int.toNat_of_nonneg`, `Int.cast_sub`, `hT j hj m (min'_mem)`), so
  `(j - m).toNat ≤ ⌊ℓ⌋₊` (`Nat.le_floor`; cast via `Nat.cast_le`/`Int.cast_natCast`); it is injective on `T`
  (`Int.toNat_of_nonneg` on both sides, `omega`). Conclude with `Finset.card_le_card_of_injOn` and
  `Finset.card_range`.
* `tc_card_int_scaled` (10-20 lines): for `i, j ∈ T`, `|α| (i - j) ≤ |α| |i - j| = |(c + α i) - (c + α j)| ≤ hi - lo`
  (`abs_mul`, `abs_sub_le_iff`/`abs_le` from the two `Icc` memberships, `le_abs_self`), so
  `(i : ℝ) - j ≤ (hi - lo)/|α|` (`le_div_iff₀ (abs_pos.2 hα)`); apply `tc_card_int_diff`.
-/

namespace GwPaper.Ct

theorem tc_card_int_diff (T : Finset ℤ) (ℓ : ℝ) (hT : ∀ i ∈ T, ∀ j ∈ T, (i : ℝ) - j ≤ ℓ) :
    T.card ≤ ⌊ℓ⌋₊ + 1 := by
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h; simp
  have hmT : T.min' hne ∈ T := Finset.min'_mem T hne
  have key : ∀ j ∈ T, 0 ≤ j - T.min' hne ∧ ((j - T.min' hne).toNat : ℤ) = j - T.min' hne := by
    intro j hj
    have h1 : T.min' hne ≤ j := Finset.min'_le T j hj
    exact ⟨by omega, Int.toNat_of_nonneg (by omega)⟩
  have hmaps : Set.MapsTo (fun j : ℤ => (j - T.min' hne).toNat) (T : Set ℤ)
      (Finset.range (⌊ℓ⌋₊ + 1) : Set ℕ) := by
    intro j hj
    have hj' : j ∈ T := Finset.mem_coe.mp hj
    obtain ⟨hnn, hcast⟩ := key j hj'
    have h2 : (j : ℝ) - ((T.min' hne : ℤ) : ℝ) ≤ ℓ := hT j hj' _ hmT
    have h3 : (((j - T.min' hne).toNat : ℕ) : ℝ) = (j : ℝ) - ((T.min' hne : ℤ) : ℝ) := by
      have h5 : (((j - T.min' hne).toNat : ℕ) : ℤ) = j - T.min' hne := hcast
      have h6 : ((((j - T.min' hne).toNat : ℕ) : ℤ) : ℝ) = ((j - T.min' hne : ℤ) : ℝ) := by
        rw [h5]
      rw [Int.cast_natCast] at h6
      rw [h6]; push_cast; ring
    have hle : (((j - T.min' hne).toNat : ℕ) : ℝ) ≤ ℓ := by rw [h3]; exact h2
    have hfl : (j - T.min' hne).toNat ≤ ⌊ℓ⌋₊ := Nat.le_floor hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hfl)
  have hinj : Set.InjOn (fun j : ℤ => (j - T.min' hne).toNat) (T : Set ℤ) := by
    intro i hi j hj hij
    have hi' : i ∈ T := Finset.mem_coe.mp hi
    have hj' : j ∈ T := Finset.mem_coe.mp hj
    obtain ⟨hni, ci⟩ := key i hi'
    obtain ⟨hnj, cj⟩ := key j hj'
    have hij' : (i - T.min' hne).toNat = (j - T.min' hne).toNat := hij
    omega
  calc T.card ≤ (Finset.range (⌊ℓ⌋₊ + 1)).card :=
        Finset.card_le_card_of_injOn (fun j : ℤ => (j - T.min' hne).toNat) hmaps hinj
    _ = ⌊ℓ⌋₊ + 1 := Finset.card_range _

theorem tc_card_int_scaled (T : Finset ℤ) (c α lo hi : ℝ) (hα : α ≠ 0)
    (hT : ∀ j ∈ T, c + α * j ∈ Set.Icc lo hi) : T.card ≤ ⌊(hi - lo) / |α|⌋₊ + 1 := by
  apply tc_card_int_diff
  intro i hi' j hj
  have hA : lo ≤ c + α * (i : ℝ) := (hT i hi').1
  have hB : c + α * (i : ℝ) ≤ hi := (hT i hi').2
  have hC : lo ≤ c + α * (j : ℝ) := (hT j hj).1
  have hD : c + α * (j : ℝ) ≤ hi := (hT j hj).2
  have h1 : α * ((i : ℝ) - j) ≤ hi - lo := by linarith
  have h2 : α * ((j : ℝ) - i) ≤ hi - lo := by linarith
  have hpos : 0 < |α| := abs_pos.2 hα
  rw [le_div_iff₀ hpos]
  rcases lt_or_gt_of_ne hα with hneg | hpos'
  · rw [abs_of_neg hneg]; linarith
  · rw [abs_of_pos hpos']; linarith

end GwPaper.Ct
