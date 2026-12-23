-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarCount

/-!
# Dbar: the flow (double counting) inequality of MSR Theorem D

Statement (`dbar_flow`): let every permutation `σ` choose a sub-matching `cr σ ⊆ graph σ` whose size lies in `W`.
Let `N_k` be the number of distinct weights of the chosen sets of size `k`. Then
`j! ≤ ∑_{k ∈ W} N_k · k! (j-k)!` (i.e. `∑_{k ∈ W} N_k / binom(j, k) ≥ 1`).

Proof plan (about 100 lines).
* `j! = |Perm (Fin j)|` (`Fintype.card_perm`, `Fintype.card_fin`) `= ∑_{k ∈ W} |{σ : |cr σ| = k}|`
  (`Finset.card_eq_sum_card_fiberwise` with `hW`).
* For fixed `k`: `{σ : |cr σ| = k} ⊆ ⋃_{β ∈ image} {σ : (β.2).image σ = β.1}` (by `dbar_block_of_sub`), so its card is
  `≤ ∑_{β ∈ image} |{σ : β.2.image σ = β.1}|` (`Finset.card_biUnion_le`), and each term is `≤ k! (j-k)!` by
  `dbar_perm_count_le` with `|β.2| = k` (`dbar_block_of_sub`, second part, for a witness `σ'` of `β`).
* `Finset.sum_le_sum`, `Finset.sum_le_card_nsmul` / `Finset.sum_const`, `smul_eq_mul`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem dbar_flow (cr : Equiv.Perm (Fin j) → Finset (DLet j))
    (hsub : ∀ σ, cr σ ⊆ dbarGraph σ) (W : Finset ℕ) (hW : ∀ σ, (cr σ).card ∈ W) :
    Nat.factorial j ≤ ∑ k ∈ W, ((univ.filter (fun σ => (cr σ).card = k)).image
      (fun σ => dbarBlock (cr σ))).card * (Nat.factorial k * Nat.factorial (j - k)) := by
  -- `j!` is the number of permutations; split them by the size of the chosen sub-matching.
  have hj : Nat.factorial j = (univ : Finset (Equiv.Perm (Fin j))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hj, Finset.card_eq_sum_card_fiberwise (f := fun σ => (cr σ).card) (t := W)
    (fun σ _ => hW σ)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm]
  -- each fibre is covered by the permutations with a fixed weight, one class per weight
  refine Finset.card_le_mul_card_image _ _ ?_
  intro β hβ
  obtain ⟨σ0, hσ0, rfl⟩ := Finset.mem_image.mp hβ
  have hk : (cr σ0).card = k := (Finset.mem_filter.mp hσ0).2
  have hC : (dbarBlock (cr σ0)).2.card = k := by
    rw [(dbar_block_of_sub σ0 (cr σ0) (hsub σ0)).2, hk]
  have hperm := dbar_perm_count_le (dbarBlock (cr σ0)).2 (dbarBlock (cr σ0)).1
  rw [hC] at hperm
  refine le_trans (Finset.card_le_card ?_) hperm
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  -- a permutation `x` with the same weight as `σ0` maps the columns onto the rows
  have h1 := (dbar_block_of_sub x (cr x) (hsub x)).1
  rw [hx.2] at h1
  exact h1.symm

end GwExponent.Algebra
