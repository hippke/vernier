-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8GapSet

/-!
# Box8 (part C): number of admissible "others" 5-tuples

Difficulty: medium.

Statement: `|oset5 n i j| ≤ 4 n 2^{i+1} 8^{j+1}`.

Plan: the map `x ↦ (x 0, gap5 x)` sends `oset5 n i j` into
`range n ×ˢ (gap set of Box8GapSet)` (gaps `< 2^{i+1}` by `GapOK`), and it is injective on sorted
tuples: `x s = x 0 + ∑_{r < s} gap5 x r` (prove `x 1 = x 0 + g 0`, `x 2 = x 1 + g 1`, ... by
`Nat.add_sub_cancel'` from sortedness, `fin_cases`). `Finset.card_le_card_of_injOn`,
`Finset.card_product`, `gapset_card`, `Finset.card_range`.
-/

open Finset

namespace GwExponent.Algebra

/-- Consecutive entries of a sorted 5-tuple differ by the gap: `x (k+1) = x k + gap5 x k`. -/
private lemma succ_eq_add_gap5 (x : Fin 5 → ℕ) (hs : Sorted5 x) (k : Fin 4) :
    x k.succ = x k.castSucc + gap5 x k := by
  unfold gap5
  have := hs k
  omega

/-- The map `x ↦ (x 0, gap5 x)` is injective on sorted 5-tuples. -/
private lemma injOn_first_gap5 (n i j : ℕ) :
    Set.InjOn (fun x : Fin 5 → ℕ => (x 0, gap5 x)) (oset5 n i j : Set (Fin 5 → ℕ)) := by
  intro x hx y hy hxy
  simp only [oset5, coe_filter, Set.mem_setOf_eq] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h0, hg⟩ := hxy
  have g0 : gap5 x 0 = gap5 y 0 := congrFun hg 0
  have g1 : gap5 x 1 = gap5 y 1 := congrFun hg 1
  have g2 : gap5 x 2 = gap5 y 2 := congrFun hg 2
  have g3 : gap5 x 3 = gap5 y 3 := congrFun hg 3
  have ex1 := succ_eq_add_gap5 x hx.2.1 0
  have ex2 := succ_eq_add_gap5 x hx.2.1 1
  have ex3 := succ_eq_add_gap5 x hx.2.1 2
  have ex4 := succ_eq_add_gap5 x hx.2.1 3
  have ey1 := succ_eq_add_gap5 y hy.2.1 0
  have ey2 := succ_eq_add_gap5 y hy.2.1 1
  have ey3 := succ_eq_add_gap5 y hy.2.1 2
  have ey4 := succ_eq_add_gap5 y hy.2.1 3
  funext s
  fin_cases s <;> simp_all [Fin.succ, Fin.castSucc]

/-- Membership of the image point: `x 0 < n` and the gap vector lies in the gap set. -/
private lemma maps_oset5 (n i j : ℕ) :
    Set.MapsTo (fun x : Fin 5 → ℕ => (x 0, gap5 x)) (oset5 n i j : Set (Fin 5 → ℕ))
      ((range n ×ˢ ((Fintype.piFinset fun _ : Fin 4 => range (2 ^ (i + 1))).filter
        fun g => GapOK i j g) : Finset (ℕ × (Fin 4 → ℕ))) : Set (ℕ × (Fin 4 → ℕ))) := by
  intro x hx
  simp only [oset5, coe_filter, Set.mem_setOf_eq, grid5, Fintype.mem_piFinset, mem_range] at hx
  simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, Fintype.mem_piFinset,
    mem_range, mem_coe]
  refine ⟨hx.1 0, ?_, hx.2.2⟩
  exact hx.2.2.1

theorem oset5_card (n i j : ℕ) : (oset5 n i j).card ≤ 4 * n * 2 ^ (i + 1) * 8 ^ (j + 1) := by
  calc (oset5 n i j).card
      ≤ (range n ×ˢ ((Fintype.piFinset fun _ : Fin 4 => range (2 ^ (i + 1))).filter
          fun g => GapOK i j g)).card :=
        card_le_card_of_injOn (fun x : Fin 5 → ℕ => (x 0, gap5 x)) (maps_oset5 n i j)
          (injOn_first_gap5 n i j)
    _ = n * ((Fintype.piFinset fun _ : Fin 4 => range (2 ^ (i + 1))).filter
          fun g => GapOK i j g).card := by
        rw [card_product, card_range]
    _ ≤ n * (4 * 2 ^ (i + 1) * 8 ^ (j + 1)) := Nat.mul_le_mul_left _ (gapset_card i j)
    _ = 4 * n * 2 ^ (i + 1) * 8 ^ (j + 1) := by ring

end GwExponent.Algebra
