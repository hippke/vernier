-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Part Lc: positions in a list sorted by stage (package `LcSortedIdx`)

Statement (`lc_sorted_index`): in a list `l` that is weakly sorted by a key `σ : α → ℕ`
(`l.Pairwise (fun a b => σ a ≤ σ b)`), every member `j` whose key is strictly smaller than the key of the entry at
position `k` occurs at a position `k' < k`.

Proof plan: `List.mem_iff_getElem` gives `k'` with `l[k'] = j`. Suppose `k ≤ k'` (`by_contra`, `not_lt`).
If `k = k'` then `j = l.get ⟨k, hk⟩` and `σ j < σ j` (`lt_irrefl`). If `k < k'`, `List.pairwise_iff_getElem`
gives `σ l[k] ≤ σ l[k'] = σ j`, contradicting `hlt` (`not_le_of_lt`/`omega`). Conclude with
`List.getElem?_eq_getElem`.
-/

namespace GwPaper.Lc

theorem lc_sorted_index {α : Type*} (σ : α → ℕ) (l : List α) (hs : l.Pairwise (fun a b => σ a ≤ σ b))
    {k : ℕ} (hk : k < l.length) {j : α} (hj : j ∈ l) (hlt : σ j < σ (l.get ⟨k, hk⟩)) :
    ∃ k' < k, l[k']? = some j := by
  obtain ⟨k', hk', hget⟩ := List.mem_iff_getElem.mp hj
  have hlt' : σ j < σ l[k] := by
    rw [List.get_eq_getElem] at hlt
    exact hlt
  have key : k' < k := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases Nat.eq_or_lt_of_le hcon with heq | hlt2
    · subst heq
      rw [hget] at hlt'
      exact lt_irrefl _ hlt'
    · have h1 := (List.pairwise_iff_getElem.mp hs) k k' hk hk' hlt2
      rw [hget] at h1
      exact absurd h1 (not_le.mpr hlt')
  refine ⟨k', key, ?_⟩
  rw [List.getElem?_eq_getElem hk', hget]

end GwPaper.Lc
