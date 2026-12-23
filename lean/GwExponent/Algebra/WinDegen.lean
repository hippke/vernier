-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Degen

/-!
# Window tuples: degenerate tuples (package `WinDegen`)

Difficulty: easy.

Statement: at most `256 nA²` degenerate window 8-tuples (every entry equal to the first or the last).
Source: part-C `degen_card` (`256 n²`) transported to the window by the shift (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan.
1. `Finset.card_le_card_of_injOn (tshift a)` from `(wgrid8 a nA).filter Degen8` to `(grid8 nA).filter Degen8`.
2. Maps-to: `Finset.mem_filter`; `tshift_mem_grid8`; `(degen8_tshift hge).2` with `hge` from `mem_wgrid8`.
3. Injectivity: `(tshift_injOn a).mono` with the subset `{l | ∀ s, a ≤ l s}` (from `mem_wgrid8`).
4. Conclude with `degen_card nA` (`le_trans`).

Tested proof (compiled by the designer against the frozen statements of `WinShift`; deprecation warnings
for `Set.mem_setOf_eq` only):
`
  refine le_trans (Finset.card_le_card_of_injOn (tshift a) ?_ ?_) (degen_card nA)
  · intro l hl
    simp only [coe_filter, Set.mem_setOf_eq] at hl
    simp only [coe_filter, Set.mem_setOf_eq]
    have hge : ∀ k, a ≤ l k := fun k => (mem_wgrid8.1 hl.1 k).1
    exact ⟨tshift_mem_grid8 hl.1, (degen8_tshift hge).2 hl.2⟩
  · refine (tshift_injOn a).mono ?_
    intro l hl
    simp only [coe_filter, Set.mem_setOf_eq] at hl
    exact fun s => (mem_wgrid8.1 hl.1 s).1
`
-/

open Finset

namespace GwExponent.Algebra

theorem wdegen_card (a nA : ℕ) : ((wgrid8 a nA).filter fun l => Degen8 l).card ≤ 256 * nA ^ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn (tshift a) ?_ ?_) (degen_card nA)
  · intro l hl
    simp only [coe_filter, Set.mem_setOf_eq] at hl
    simp only [coe_filter, Set.mem_setOf_eq]
    have hge : ∀ k, a ≤ l k := fun k => (mem_wgrid8.1 hl.1 k).1
    exact ⟨tshift_mem_grid8 hl.1, (degen8_tshift hge).2 hl.2⟩
  · refine (tshift_injOn a).mono ?_
    intro l hl
    simp only [coe_filter, Set.mem_setOf_eq] at hl
    exact fun s => (mem_wgrid8.1 hl.1 s).1

end GwExponent.Algebra
