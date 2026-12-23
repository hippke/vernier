-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Others

/-!
# Window tuples: number of admissible "others" 5-tuples in the window (package `WinOthers`)

Difficulty: easy.

Statement: `|woset5 n a nA i j| ≤ 4 nA 2^{i+1} 8^{j+1}` (part C: `4 n 2^{i+1} 8^{j+1}`; the first entry now has
only `nA` choices). This is where the window gains its first factor `ρ`.
Source: part-C `oset5_card` with `n := nA`, applied to the shifted 5-tuples (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan.
1. `Finset.card_le_card_of_injOn (tshift a)` from `woset5 n a nA i j` to `oset5 nA i j`.
2. Maps-to: unfold `woset5` (`Finset.mem_filter`), `tshift_mem_oset5 hx hw`.
3. Injectivity: `(tshift_injOn a).mono`, the window bounds give `∀ s, a ≤ x s`.
4. Conclude with `oset5_card nA i j`.

Tested proof (compiled by the designer against the frozen statements of `WinShift`; deprecation warnings
for `Set.mem_setOf_eq` only):
`
  refine le_trans (Finset.card_le_card_of_injOn (tshift a) ?_ ?_) (oset5_card nA i j)
  · intro x hx
    simp only [woset5, coe_filter, Set.mem_setOf_eq] at hx
    exact tshift_mem_oset5 hx.1 hx.2
  · refine (tshift_injOn a).mono ?_
    intro x hx
    simp only [woset5, coe_filter, Set.mem_setOf_eq] at hx
    exact fun s => (hx.2 s).1
`
-/

open Finset

namespace GwExponent.Algebra

theorem woset5_card (n a nA i j : ℕ) : (woset5 n a nA i j).card ≤ 4 * nA * 2 ^ (i + 1) * 8 ^ (j + 1) := by
  refine le_trans (Finset.card_le_card_of_injOn (tshift a) ?_ ?_) (oset5_card nA i j)
  · intro x hx
    simp only [woset5, coe_filter, Set.mem_setOf_eq] at hx
    exact tshift_mem_oset5 hx.1 hx.2
  · refine (tshift_injOn a).mono ?_
    intro x hx
    simp only [woset5, coe_filter, Set.mem_setOf_eq] at hx
    exact fun s => (hx.2 s).1

end GwExponent.Algebra
