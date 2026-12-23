-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Cover

/-!
# Window tuples: every non-degenerate sorted window tuple has a type with `2^i < nA` (package `WinCover`)

Difficulty: easy.

Statement: for `l ∈ wgrid8 a nA` sorted and not degenerate there are `p`, `i ≤ log₂ nA`, `j < i` with `Typ8 p i j l`.
(The point: the diameter of a window tuple is `< nA`, so the dyadic scale `i` runs only to `log₂ nA`.)
Source: part-C `cover_typ` with `n := nA`, applied to the shifted tuple (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan.
1. `hge : ∀ k, a ≤ l k` from `mem_wgrid8`.
2. `cover_typ nA (tshift a l) (tshift_mem_grid8 hl) ((sorted8_tshift hge).2 hs)
   (fun h => hd ((degen8_tshift hge).1 h))` gives `p, i, hi, j, hj, htyp`.
3. Return them with `(typ8_tshift hge p i j).1 htyp`.

Tested proof (compiled by the designer against the frozen statements of `WinShift`; deprecation warnings
for `Set.mem_setOf_eq` only):
`
  have hge : ∀ k, a ≤ l k := fun k => (mem_wgrid8.1 hl k).1
  obtain ⟨p, i, hi, j, hj, htyp⟩ := cover_typ nA (tshift a l) (tshift_mem_grid8 hl) ((sorted8_tshift hge).2 hs)
    (fun h => hd ((degen8_tshift hge).1 h))
  exact ⟨p, i, hi, j, hj, (typ8_tshift hge p i j).1 htyp⟩
`
-/

open Finset

namespace GwExponent.Algebra

theorem wcover_typ (a nA : ℕ) (l : Fin 8 → ℕ) (hl : l ∈ wgrid8 a nA) (hs : Sorted8 l) (hd : ¬ Degen8 l) :
    ∃ p : Fin 8, ∃ i ∈ range (Nat.log 2 nA + 1), ∃ j ∈ range i, Typ8 p i j l := by
  have hge : ∀ k, a ≤ l k := fun k => (mem_wgrid8.1 hl k).1
  obtain ⟨p, i, hi, j, hj, htyp⟩ := cover_typ nA (tshift a l) (tshift_mem_grid8 hl) ((sorted8_tshift hge).2 hs)
    (fun h => hd ((degen8_tshift hge).1 h))
  exact ⟨p, i, hi, j, hj, (typ8_tshift hge p i j).1 htyp⟩

end GwExponent.Algebra
