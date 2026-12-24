-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShDefs

/-!
# ShInsts: the instants of a position list (`instsOf`), first-occurrence order


`instsOf L = (L.map Prod.fst).foldl addNew []` (Q13's `addNew`). Statements:
`instsOf_eq_foldl`, `mem_instsOf`, `nodup_instsOf`, `length_instsOf_le`, `instsOf_append`,
`instsOf_take_prefix`, `instsOf_take_succ`, `prefix_lpad`, `take_length_of_prefix`.

## Proof plan
* `instsOf_eq_foldl`: `rfl`.
* `mem_instsOf`: `Prog.mem_foldl_addNew` (Q13) gives `b ∈ [] ∨ b ∈ L.map Prod.fst`; then
  `List.mem_map` (`⟨q, hq, rfl⟩ ↦ ⟨q.2, hq⟩`, converse with `⟨(b, a), h, rfl⟩`).
* `nodup_instsOf`: `Prog.nodup_foldl_addNew _ _ List.nodup_nil`.
* `length_instsOf_le`: `Prog.length_foldl_addNew_le` + `List.length_map`.
* `instsOf_append`: `unfold instsOf; rw [List.map_append, List.foldl_append]`.
* `instsOf_take_prefix`: write `L = L.take n ++ L.drop n` (`List.take_append_drop`), apply
  `instsOf_append`, then `Prog.prefix_foldl_addNew`.
* `instsOf_take_succ`: `List.take_succ` (or `List.take_add_one`) gives
  `L.take (n+1) = L.take n ++ [t]` from `L[n]? = some t` (`Option.toList`); then `instsOf_append`
  and `List.foldl` on a singleton (`simp`).
* `prefix_lpad`: `List.prefix_append _ _` (`lpad l = l ++ …`, unfold `Prog.lpad`).
* `take_length_of_prefix`: `List.prefix_iff_eq_take.mp h` (`J = K.take J.length`), `.symm`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] {r : ℕ}

theorem instsOf_eq_foldl (L : List (B × Fin r)) : instsOf L = (L.map Prod.fst).foldl addNew [] := by
  rfl

theorem mem_instsOf (L : List (B × Fin r)) (b : B) : b ∈ instsOf L ↔ ∃ a, (b, a) ∈ L := by
  unfold instsOf
  rw [Prog.mem_foldl_addNew, List.mem_map]
  simp only [List.not_mem_nil, false_or, Prod.exists]
  constructor
  · rintro ⟨c, a, h, rfl⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨b, a, h, rfl⟩

theorem nodup_instsOf (L : List (B × Fin r)) : (instsOf L).Nodup := by
  exact Prog.nodup_foldl_addNew _ _ List.nodup_nil

theorem length_instsOf_le (L : List (B × Fin r)) : (instsOf L).length ≤ L.length := by
  have := Prog.length_foldl_addNew_le (L.map Prod.fst) []
  simpa [instsOf, List.length_map] using this

theorem instsOf_append (L₁ L₂ : List (B × Fin r)) :
    instsOf (L₁ ++ L₂) = (L₂.map Prod.fst).foldl addNew (instsOf L₁) := by
  unfold instsOf
  rw [List.map_append, List.foldl_append]

theorem instsOf_take_prefix (L : List (B × Fin r)) (n : ℕ) : instsOf (L.take n) <+: instsOf L := by
  have h : instsOf L = instsOf (L.take n ++ L.drop n) := by rw [List.take_append_drop]
  rw [h, instsOf_append]
  exact Prog.prefix_foldl_addNew _ _

theorem instsOf_take_succ (L : List (B × Fin r)) (n : ℕ) (t : B × Fin r) (ht : L[n]? = some t) :
    instsOf (L.take (n + 1)) = addNew (instsOf (L.take n)) t.1 := by
  have h1 : L.take (n + 1) = L.take n ++ [t] := by
    rw [List.take_add_one, ht]; rfl
  rw [h1, instsOf_append]
  simp

theorem prefix_lpad [Fintype B] (l : List B) : l <+: lpad l := by
  unfold Prog.lpad
  exact List.prefix_append _ _

theorem take_length_of_prefix {J K : List B} (h : J <+: K) : K.take J.length = J := by
  exact (List.prefix_iff_eq_take.mp h).symm

end GwPaper.Sg
