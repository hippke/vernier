-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdCount

/-!
# Cjd: the row-sum bound of the Schur test (CONJD Lemma C2, rows)

Statement (`cjd_sq_sum_le`): for any choice of sub-letter-sets `a σ ⊆ graph σ`, any size `m` and any `u`,
`∑_{σ : |a σ| = m} u(a σ)^2 ≤ (j - m)! · ∑_α u(α)^2`.

Proof plan (about 50 lines).
* `Finset.sum_fiberwise_of_maps_to` (or `Finset.sum_comp`) over the map `σ ↦ a σ` into
  `univ.filter (·.card = m)`: LHS `= ∑_{α, |α| = m} #{σ : |a σ| = m, a σ = α} · u(α)^2`.
* `#{σ : a σ = α} ≤ #{σ : α ⊆ graph σ}` (`card_le_card`, `ha`), `≤ (j - |α|)! = (j - m)!` (`cjd_count_sup`).
* Termwise `mul_le_mul_of_nonneg_right` (`sq_nonneg`), then extend the sum from `|α| = m` to all `α`
  (`Finset.sum_le_sum_of_subset_of_nonneg`), `Finset.mul_sum`. Casts: `Nat.cast_le`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_sq_sum_le (a : Equiv.Perm (Fin j) → Finset (DLet j)) (ha : ∀ σ, a σ ⊆ dbarGraph σ)
    (m : ℕ) (u : Finset (DLet j) → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = m), u (a σ) ^ 2
      ≤ (Nat.factorial (j - m) : ℝ) * ∑ α : Finset (DLet j), u α ^ 2 := by
  set S := univ.filter (fun σ : Equiv.Perm (Fin j) => (a σ).card = m) with hS
  set T := univ.filter (fun α : Finset (DLet j) => α.card = m) with hT
  have hmaps : ∀ σ ∈ S, a σ ∈ T := by
    intro σ hσ
    rw [hS, mem_filter] at hσ
    rw [hT, mem_filter]
    exact ⟨mem_univ _, hσ.2⟩
  -- group the left-hand side by the value of `a σ`
  rw [← sum_fiberwise_of_maps_to' hmaps (fun α => u α ^ 2), Finset.mul_sum]
  calc ∑ α ∈ T, ∑ σ ∈ S with a σ = α, u α ^ 2
      ≤ ∑ α ∈ T, (Nat.factorial (j - m) : ℝ) * u α ^ 2 := by
        refine sum_le_sum fun α hα => ?_
        rw [hT, mem_filter] at hα
        -- the fibre over `α` has at most `(j - m)!` elements
        have hcard : (S.filter (fun σ => a σ = α)).card ≤ Nat.factorial (j - m) := by
          calc (S.filter (fun σ => a σ = α)).card
              ≤ (univ.filter (fun σ : Equiv.Perm (Fin j) => α ⊆ dbarGraph σ)).card := by
                apply card_le_card
                intro σ hσ
                rw [mem_filter] at hσ ⊢
                refine ⟨mem_univ _, ?_⟩
                rw [← hσ.2]
                exact ha σ
            _ ≤ Nat.factorial (j - α.card) := cjd_count_sup α
            _ = Nat.factorial (j - m) := by rw [hα.2]
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ ≤ ∑ α : Finset (DLet j), (Nat.factorial (j - m) : ℝ) * u α ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end GwExponent.Algebra
