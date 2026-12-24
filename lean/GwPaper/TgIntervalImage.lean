-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: interval image under iterated halving (N2 Lemma CS-1)

Sub-part Tg (group Ct), package `TgIntervalImage`. Shared definitions: `TgDefs.lean`.
Source: N2 PROOFS Lemma CS-1 (exact interval-image node bound of the column-sliced Brady trees; N2/N3 bank counts) (0 failures).

## Statement
`k` halvings `x ↦ ⌊x/2⌋` equal `x ↦ ⌊x/2^k⌋`; the image of `[A, B]` is `[⌊A/2^k⌋, ⌊B/2^k⌋]` and has at most
`⌊(B - A)/2^k⌋ + 2` elements.

## Proof plan
* iterate: induction on `k`, `Function.iterate_succ_apply'`, `Nat.div_div_eq_div_mul`, `pow_succ`.
* image: `⊆` by `Nat.div_le_div_right`; `⊇`: for `q` in the range take `x = max A (q 2^k)` (`Nat.div_mul_le_self`,
  `Nat.le_div_iff_mul_le`, `Nat.div_lt_iff_lt_mul`), `Finset.mem_image`.
* card: `Nat.card_Icc`, then `B/2^k - A/2^k ≤ (B - A)/2^k + 1` (`Nat.div_add_div_le`-type: `B = (B - A) + A`,
  `Nat.add_div_le_add_div`-free: `(a + b)/m ≤ a/m + b/m + 1`, `Nat.add_div` or `omega` after `Nat.div_add_mod`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_iter_half (k x : ℕ) : (fun y : ℕ => y / 2)^[k] x = x / 2 ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem tg_interval_image (A B k : ℕ) (hAB : A ≤ B) :
    (Finset.Icc A B).image (fun x => x / 2 ^ k) = Finset.Icc (A / 2 ^ k) (B / 2 ^ k) := by
  have hm : 0 < 2 ^ k := by positivity
  ext q
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
  · rintro ⟨h1, h2⟩
    have hqB : q * 2 ^ k ≤ B := (Nat.le_div_iff_mul_le hm).1 h2
    have hAq : A < (q + 1) * 2 ^ k := (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_of_le h1)
    refine ⟨max A (q * 2 ^ k), ⟨le_max_left _ _, max_le hAB hqB⟩, ?_⟩
    apply le_antisymm
    · exact Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hm).2 (max_lt hAq (by nlinarith)))
    · exact (Nat.le_div_iff_mul_le hm).2 (le_max_right _ _)

theorem tg_interval_image_card (A B k : ℕ) (hAB : A ≤ B) :
    ((Finset.Icc A B).image (fun x => x / 2 ^ k)).card ≤ (B - A) / 2 ^ k + 2 := by
  rw [tg_interval_image A B k hAB, Nat.card_Icc]
  obtain ⟨d, rfl⟩ : ∃ d, B = A + d := ⟨B - A, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hm : 0 < 2 ^ k := by positivity
  have key : (A + d) / 2 ^ k < A / 2 ^ k + d / 2 ^ k + 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    nlinarith [Nat.div_add_mod A (2 ^ k), Nat.div_add_mod d (2 ^ k), Nat.mod_lt A hm, Nat.mod_lt d hm]
  generalize (A + d) / 2 ^ k = g at *
  generalize A / 2 ^ k = e at *
  generalize d / 2 ^ k = f at *
  omega

end GwPaper.Ct
