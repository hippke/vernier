-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Proj

/-!
# Window tuples: typed window tuples are typed grid tuples; their "others" lie in the window (package `WinProj`)

Difficulty: easy.

Statements (`a + nA ≤ n`):
* `wtset8_subset`: `wtset8 n a nA e c w p i j ⊆ tset8 n e c w p i j` (a window tuple is a grid tuple);
* `wproj_mem`: for `l ∈ wtset8 …`, the five other entries `l ∘ oth p` form an element of `woset5 n a nA i j`.
Source: part-C `proj_mem_oset5` (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan.
1. `wtset8_subset`: `intro l hl`; unfold `wtset8`, `tset8` (`Finset.mem_filter`); the grid part from
   `mem_wgrid8` (`l k < a + nA ≤ n`; `grid8`, `Fintype.mem_piFinset`, `Finset.mem_range`, `omega`); the other
   three conditions are the same.
2. `wproj_mem`: unfold `woset5` (`Finset.mem_filter`): `proj_mem_oset5 (wtset8_subset h hl)` and, for each `s`,
   the window bounds of the entry `l (oth p s)` (`mem_wgrid8`, `Function.comp_apply`).
-/

open Finset

namespace GwExponent.Algebra

theorem wtset8_subset {n a nA : ℕ} (h : a + nA ≤ n) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) (p : Fin 8)
    (i j : ℕ) : wtset8 n a nA e c w p i j ⊆ tset8 n e c w p i j := by
  intro l hl
  unfold wtset8 at hl
  rw [Finset.mem_filter] at hl
  obtain ⟨hw, hsort, hbox, htyp⟩ := hl
  have hgrid : l ∈ grid8 n := by
    rw [mem_wgrid8] at hw
    unfold grid8
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_range]
    obtain ⟨-, hk⟩ := hw k
    omega
  unfold tset8
  exact Finset.mem_filter.mpr ⟨hgrid, hsort, hbox, htyp⟩

theorem wproj_mem {n a nA : ℕ} (h : a + nA ≤ n) {e : Fin 8 → Bool} {c w : Fin 3 → ℝ} {p : Fin 8} {i j : ℕ}
    {l : Fin 8 → ℕ} (hl : l ∈ wtset8 n a nA e c w p i j) : l ∘ oth p ∈ woset5 n a nA i j := by
  have hsub : wtset8 n a nA e c w p i j ⊆ tset8 n e c w p i j := wtset8_subset h e c w p i j
  have hP : l ∘ oth p ∈ oset5 n i j := proj_mem_oset5 (hsub hl)
  have hw : l ∈ wgrid8 a nA := (Finset.mem_filter.mp hl).1
  have hk := mem_wgrid8.mp hw
  unfold woset5
  rw [Finset.mem_filter]
  refine ⟨hP, fun s => ?_⟩
  exact hk (oth p s)

end GwExponent.Algebra
