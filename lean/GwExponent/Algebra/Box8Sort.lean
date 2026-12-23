-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): reduction to sorted tuples

Difficulty: medium.

Statement: `cnt8 n e c w ≤ ∑_{σ : Perm (Fin 8)} scnt8 n (e ∘ σ) c w`, and `|Perm (Fin 8)| = 40320`.

Plan.
* `mom8_comp_perm`: `mom8 n (e ∘ σ) (l ∘ σ) = mom8 n e l` (`funext d`; `Equiv.sum_comp σ`).
* `sorted8_iff_monotone`: `Sorted8 l ↔ Monotone l` (`Fin.monotone_iff_le_succ`).
* `cnt8_le_sum_sorted`: for `l` in the box set let `σ = Tuple.sort l`; `l ∘ σ` is monotone
  (`Tuple.monotone_sort`), lies in `grid8 n` and in the box for the pattern `e ∘ σ`
  (`mom8_comp_perm`). So the box set is contained in
  `(univ : Finset (Perm (Fin 8))).biUnion (fun σ => (sorted set for e ∘ σ).image (· ∘ σ.symm))`;
  `Finset.card_biUnion_le`, `Finset.card_image_le`.
* `card_perm_fin8`: `Fintype.card_perm`, `Fintype.card_fin`, `decide`/`rfl` for `8! = 40320`.
-/

open Finset

namespace GwExponent.Algebra

/-- Permuting the positions of a signed tuple (and its sign pattern) leaves the moments unchanged. -/
theorem mom8_comp_perm (n : ℕ) (e : Fin 8 → Bool) (l : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) :
    mom8 n (e ∘ σ) (l ∘ σ) = mom8 n e l := by
  funext d
  unfold mom8
  simp only [Function.comp_apply]
  exact Equiv.sum_comp σ (fun k => esgn (e k) * tq n (l k) ^ ((d : ℕ) + 1))

/-- A sorted 8-tuple is exactly a monotone one (consecutive entries suffice). -/
theorem sorted8_iff_monotone (l : Fin 8 → ℕ) : Sorted8 l ↔ Monotone l := by
  exact Fin.monotone_iff_le_succ.symm

/-- Every 8-tuple of the box is a permutation of a sorted tuple lying in the box for the permuted
sign pattern: sort it with `Tuple.sort` and undo the permutation on the image. -/
theorem cnt8_le_sum_sorted (n : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) :
    cnt8 n e c w ≤ ∑ σ : Equiv.Perm (Fin 8), scnt8 n (e ∘ σ) c w := by
  classical
  unfold cnt8 scnt8
  have hsub : (grid8 n).filter (fun l => inBox c w (mom8 n e l)) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin 8))).biUnion (fun σ =>
        (((grid8 n).filter fun l => Sorted8 l ∧ inBox c w (mom8 n (e ∘ σ) l)).image
          (fun m => m ∘ σ.symm))) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨hlg, hbox⟩ := hl
    rw [Finset.mem_biUnion]
    refine ⟨Tuple.sort l, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨l ∘ Tuple.sort l, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · unfold grid8 at hlg ⊢
        rw [Fintype.mem_piFinset] at hlg ⊢
        intro k
        have hk := hlg (Tuple.sort l k)
        simpa using hk
      · exact (sorted8_iff_monotone _).2 (Tuple.monotone_sort l)
      · rw [mom8_comp_perm]
        exact hbox
    · funext k
      simp
  calc (grid8 n |>.filter (fun l => inBox c w (mom8 n e l))).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun σ _ => Finset.card_image_le

/-- The symmetric group on eight letters has `8! = 40320` elements. -/
theorem card_perm_fin8 : Fintype.card (Equiv.Perm (Fin 8)) = 40320 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

end GwExponent.Algebra
