-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwDefs

/-!
# Subset expansion of a product (package `LwExpand`)

Statement: for `W : Finset ι` and `a : ι → ℝ`,
  `∑_{S ⊆ W, S ≠ ∅} ∏_{i ∈ S} aᵢ = ∏_{i ∈ W} (1 + aᵢ) - 1`.

Source: SIGNDET.md sect. 2, Prop LW (the window factor `∏(1 + y²/r) - 1`), standard.

Proof plan.
1. `Finset.prod_one_add` (Mathlib, `Mathlib/Algebra/BigOperators/Ring`): `∏ i ∈ W, (1 + a i) = ∑ t ∈ W.powerset, ∏ i ∈ t, a i`
   (if the name differs: `Finset.prod_add` with `f = 1`-part, then `Finset.prod_const_one`, `one_mul`; or induction on `W`
   with `Finset.prod_insert`, `Finset.powerset_insert`, `Finset.sum_union` (disjointness: `Finset.disjoint_left`,
   sets containing `a` vs not), `Finset.sum_image` (`Finset.insert_inj`)).
2. Split off `t = ∅` (`∅ ∈ W.powerset`: `Finset.empty_mem_powerset`): `Finset.add_sum_erase` / `Finset.sum_erase_add`,
   `Finset.prod_empty = 1`.
3. `W.powerset.filter (·.Nonempty) = W.powerset.erase ∅`: `ext S; simp [Finset.nonempty_iff_ne_empty, and_comm]`.
   Then `linarith`.

CHECKED proof script (compiles against the frozen statement, designer probe):
`lean
  rw [Finset.prod_one_add]
  have hf : W.powerset.filter (fun S => S.Nonempty) = W.powerset.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    exact ⟨fun h => ⟨Finset.ne_empty_iff_nonempty.mpr h.2, h.1⟩,
      fun h => ⟨h.2, Finset.ne_empty_iff_nonempty.mp h.1⟩⟩
  rw [hf, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset W)]
  simp
`
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [DecidableEq ι]

theorem lw_sum_powerset_prod (W : Finset ι) (a : ι → ℝ) :
    ∑ S ∈ W.powerset.filter (fun S => S.Nonempty), ∏ i ∈ S, a i = ∏ i ∈ W, (1 + a i) - 1 := by
  rw [Finset.prod_one_add]
  have hf : W.powerset.filter (fun S => S.Nonempty) = W.powerset.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    exact ⟨fun h => ⟨Finset.ne_empty_iff_nonempty.mpr h.2, h.1⟩,
      fun h => ⟨h.2, Finset.ne_empty_iff_nonempty.mp h.1⟩⟩
  rw [hf, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset W)]
  simp

end GwExponent.Algebra
