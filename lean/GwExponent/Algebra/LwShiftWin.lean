-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwDefs
import GwExponent.Algebra.CutProdFactor

/-!
# Walsh form of the shift of a window function (package `LwShiftWin`)

Statement: if `f` depends only on the letters in `W` (`DepOn W f`), then for every real `y`
  `F(y) - F(0) = ∑_{S ⊆ W, S ≠ ∅} f̂(S) ∏_{i ∈ S} yᵢ`   (`F = mlExt f`).

Source: SIGNDET.md sect. 2, proof of Prop LW ("E_mu f = sum_S c_S mu_S by independence").

Proof plan.
1. `mlExt_eq_walsh f y` and `mlExt_eq_walsh f 0` (`Walsh`). At `0` only `S = ∅` survives:
   `Finset.sum_eq_single ∅`; for `S ≠ ∅` pick `i ∈ S` (`Finset.nonempty_iff_ne_empty`) and
   `Finset.prod_eq_zero hi (by simp)`; so `mlExt f 0 = walsh f ∅` (`Finset.prod_empty`, `mul_one`).
2. `∑_S walsh f S ∏ y = walsh f ∅ + ∑_{S ∈ univ.erase ∅} …` (`Finset.add_sum_erase _ _ (Finset.mem_univ ∅)`).
3. Restrict `univ.erase ∅` to `W.powerset.filter (·.Nonempty)` with `Finset.sum_subset` (reverse direction):
   inclusion by `simp [Finset.nonempty_iff_ne_empty]`; a term outside has `¬ S ⊆ W` (else it would be in the filter,
   `Finset.mem_powerset`), hence `walsh_eq_zero_of_depOn hW hS` (`CutProdFactor`) and `zero_mul`.
4. `linarith` / `ring` to combine.

CHECKED proof script (compiles against the frozen statement, designer probe):
`lean
  have h0 : mlExt f 0 = walsh f ∅ := by
    rw [mlExt_eq_walsh, Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro S _ hS
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
      rw [Finset.prod_eq_zero hi (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, mlExt_eq_walsh, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
  simp only [Finset.prod_empty, mul_one, add_sub_cancel_left]
  symm
  apply Finset.sum_subset
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    simp [Finset.mem_erase, hS.2.ne_empty]
  · intro S hS hS'
    have hsub : ¬ S ⊆ W := by
      intro hsub
      apply hS'
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, Finset.nonempty_iff_ne_empty.2 hS⟩
    rw [walsh_eq_zero_of_depOn hW hsub, zero_mul]
`
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lw_shift_window {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f) (y : ι → ℝ) :
    mlExt f y - mlExt f 0 = ∑ S ∈ W.powerset.filter (fun S => S.Nonempty), walsh f S * ∏ i ∈ S, y i := by
  have h0 : mlExt f 0 = walsh f ∅ := by
    rw [mlExt_eq_walsh, Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro S _ hS
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
      rw [Finset.prod_eq_zero hi (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, mlExt_eq_walsh, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
  simp only [Finset.prod_empty, mul_one, add_sub_cancel_left]
  symm
  apply Finset.sum_subset
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    simp [Finset.mem_erase, hS.2.ne_empty]
  · intro S hS hS'
    have hsub : ¬ S ⊆ W := by
      intro hsub
      apply hS'
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hS
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, Finset.nonempty_iff_ne_empty.2 hS⟩
    rw [walsh_eq_zero_of_depOn hW hsub, zero_mul]

end GwExponent.Algebra
