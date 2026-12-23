-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Sort

/-!
# Window tuples: reduction to sorted tuples (package `WinSort`)

Difficulty: medium (a near-verbatim copy of part-C `cnt8_le_sum_sorted`).

Statement: `wcnt8 n a nA e c w ≤ ∑_σ wscnt8 n a nA (e ∘ σ) c w` (sum over the `8!` permutations).
Source: part-C `Box8Sort`; the window condition is permutation invariant.

Proof plan. Copy the proof of `cnt8_le_sum_sorted` (Box8Sort.lean) with `grid8 n` replaced by `wgrid8 a nA`:
1. `hsub`: the box set is contained in `⋃_σ (sorted box set for e ∘ σ).image (· ∘ σ.symm)`; for `l` take
   `σ = Tuple.sort l` and the preimage `l ∘ Tuple.sort l`.
2. Window membership of `l ∘ Tuple.sort l`: `mem_wgrid8` (`fun k => hlg (Tuple.sort l k)`) in place of the
   `grid8` step; sortedness `(sorted8_iff_monotone _).2 (Tuple.monotone_sort l)`; box by `mom8_comp_perm`.
3. `Finset.card_le_card hsub`, `Finset.card_biUnion_le`, `Finset.card_image_le`.
-/

open Finset

namespace GwExponent.Algebra

theorem wcnt8_le_sum_sorted (n a nA : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) :
    wcnt8 n a nA e c w ≤ ∑ σ : Equiv.Perm (Fin 8), wscnt8 n a nA (e ∘ σ) c w := by
  classical
  unfold wcnt8 wscnt8
  have hsub : ((wgrid8 a nA).filter fun l => inBox c w (mom8 n e l)) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin 8))).biUnion (fun σ =>
        (((wgrid8 a nA).filter fun l => Sorted8 l ∧ inBox c w (mom8 n (e ∘ σ) l)).image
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
      · rw [mem_wgrid8] at hlg ⊢
        intro k
        exact hlg (Tuple.sort l k)
      · exact (sorted8_iff_monotone _).2 (Tuple.monotone_sort l)
      · rw [mom8_comp_perm]
        exact hbox
    · funext k
      simp
  calc ((wgrid8 a nA).filter fun l => inBox c w (mom8 n e l)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun σ _ => Finset.card_image_le

end GwExponent.Algebra
