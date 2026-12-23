-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# The FIFO cache (package `RereadCache`)

Source: REREAD.md Thm 3 proof: "M' keeps a FIFO of the (address, value) pairs of the last min(t, w) steps ... When M
reads j: if j occurs in the FIFO, M' uses that value; otherwise M' probes x_j."

Statements (`c : Cache ι w = Fin w → Option (ι × Bool)`).
* `find_some`: `c.find j = some v → ∃ i, c i = some (j, v)`.
* `find_of_mem`: `c i = some (j, v) → ∃ v', c.find j = some v'`.
* `push_ofList`: `(Cache.ofList P).push e = Cache.ofList (P ++ [e])`.
* `empty_eq_ofList`: `Cache.empty = Cache.ofList []`.
* `ofList_mem`: for `i < w`, `i < P.length`: `Cache.ofList P ⟨i, _⟩ = some (P[P.length - 1 - i])`.

Proof plan.
* `find_some`: unfold `find`; `Option.map_eq_some_iff`, `List.find?_some` (the found element satisfies the
  predicate, so its address is `j`) and `List.mem_of_find?_eq_some`, `List.mem_filterMap`, `List.mem_finRange`.
* `find_of_mem`: `(j, v)` is in `(List.finRange w).filterMap c` (`List.mem_filterMap`), so `find?` with the
  predicate `e.1 = j` is not `none` (`List.find?_eq_none` gives a contradiction); take its value.
* `push_ofList`: `funext i`; `(P ++ [e]).reverse = e :: P.reverse` (`List.reverse_append`, `List.reverse_singleton`);
  case `i = 0`: `List.getElem?_cons_zero`; case `i = i' + 1`: `List.getElem?_cons_succ`, `Cache.push`, `dif_neg`.
* `empty_eq_ofList`: `funext`, `List.reverse_nil`, `List.getElem?_nil`.
* `ofList_mem`: `List.getElem?_reverse`, `List.getElem?_eq_getElem`, `omega` on the index.
-/

open Finset

namespace GwExponent.Algebra

namespace Cache

variable {ι : Type*} [DecidableEq ι] {w : ℕ}

theorem find_some (c : Cache ι w) {j : ι} {v : Bool} (h : c.find j = some v) :
    ∃ i, c i = some (j, v) := by
  obtain ⟨a, ha, hav⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some ha
  have hmem := List.mem_of_find?_eq_some ha
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hmem
  refine ⟨i, ?_⟩
  have hj : a.1 = j := by simpa using hp
  have hv : a.2 = v := hav
  rw [hi, ← hj, ← hv]

theorem find_of_mem (c : Cache ι w) {i : Fin w} {j : ι} {v : Bool} (h : c i = some (j, v)) :
    ∃ v', c.find j = some v' := by
  unfold Cache.find
  have hmem : (j, v) ∈ (List.finRange w).filterMap c :=
    List.mem_filterMap.mpr ⟨i, List.mem_finRange i, h⟩
  cases hf : ((List.finRange w).filterMap c).find? (fun e => decide (e.1 = j)) with
  | none =>
    exfalso
    have := (List.find?_eq_none.mp hf) (j, v) hmem
    simp at this
  | some a =>
    exact ⟨a.2, by simp⟩

theorem push_ofList (P : List (ι × Bool)) (e : ι × Bool) :
    (Cache.ofList P : Cache ι w).push e = Cache.ofList (P ++ [e]) := by
  funext i
  obtain ⟨i, hi⟩ := i
  unfold Cache.push Cache.ofList
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases i with
  | zero => simp
  | succ i' => simp

theorem empty_eq_ofList : (Cache.empty : Cache ι w) = Cache.ofList [] := by
  funext i
  simp [Cache.empty, Cache.ofList]

theorem ofList_mem (P : List (ι × Bool)) (i : ℕ) (hi : i < w) (hP : i < P.length) :
    (Cache.ofList P : Cache ι w) ⟨i, hi⟩ = some (P[P.length - 1 - i]'(by omega)) := by
  unfold Cache.ofList
  simp only
  rw [List.getElem?_reverse (by omega)]
  rw [List.getElem?_eq_getElem (by omega)]

end Cache

end GwExponent.Algebra
