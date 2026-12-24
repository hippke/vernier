-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShInsts

/-!
# ShCount: touched instants versus used words versus operations (pathwise)


Statements:
* `whole_length`: a duplicate-free position list that contains, with each position, its whole block
  has `r · #instants = length`.
* `inst_cost_le`: for every program with `WF 2`, on every data vector,
  `3 · (4 · #touched instants) ≤ 8 · cost` (`#instants ≤ #used`, `3 · #used ≤ 2 · cost`).
* `inst_cost_le_whole`: if the program uses whole instants, `3 · (4 · #instants) ≤ 2 · cost`.

## Proof plan
* `whole_length`: show `L.toFinset = (instsOf L).toFinset ×ˢ Finset.univ` (`Finset.ext`;
  `⟨b, a⟩ ∈ L ↔ b ∈ instsOf L` using `mem_instsOf` and `hw`); take cards:
  `List.toFinset_card_of_nodup hnd`, `List.toFinset_card_of_nodup (nodup_instsOf L)`,
  `Finset.card_product`, `Finset.card_univ`, `Fintype.card_fin`; finish with `ring`/`mul_comm`.
* `inst_cost_le`: `length_instsOf_le (used p x)` and Q13 `cost_ge 2 p hWF x`
  (`(2 + 1) * #used ≤ 2 * cost`); `omega`.
* `inst_cost_le_whole`: `whole_length (used p x) (nodup_used p x) (hw x)` with `r = 4` gives
  `4 · #instants = #used`; then `cost_ge 2`; `omega`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem whole_length {B : Type} [DecidableEq B] {r : ℕ} (L : List (B × Fin r)) (hnd : L.Nodup)
    (hw : ∀ q ∈ L, ∀ a : Fin r, (q.1, a) ∈ L) : r * (instsOf L).length = L.length := by
  have hset : L.toFinset = (instsOf L).toFinset ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext ⟨b, a⟩
    simp only [List.mem_toFinset, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · intro h
      exact (mem_instsOf L b).2 ⟨a, h⟩
    · intro h
      obtain ⟨a', ha'⟩ := (mem_instsOf L b).1 h
      exact hw _ ha' a
  have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup (nodup_instsOf L)] at h1
  rw [← h1]
  ring

theorem inst_cost_le (p : Prog Coord) (hWF : WF 2 p) (x : Coord → ℝ) :
    3 * (4 * (instsOf (used p x)).length) ≤ 8 * cost p x := by
  have h1 := length_instsOf_le (used p x)
  have h2 := cost_ge 2 p hWF x
  have h2' : 3 * (used p x).length ≤ 2 * cost p x := by simpa using h2
  omega

theorem inst_cost_le_whole (p : Prog Coord) (hWF : WF 2 p)
    (hw : ∀ x q, q ∈ used p x → ∀ a : Fin 4, (q.1, a) ∈ used p x) (x : Coord → ℝ) :
    3 * (4 * (instsOf (used p x)).length) ≤ 2 * cost p x := by
  have hc := whole_length (used p x) (nodup_used p x) (hw x)
  have h2 := cost_ge 2 p hWF x
  have h2' : 3 * (used p x).length ≤ 2 * cost p x := by simpa using h2
  omega

end GwPaper.Sg
