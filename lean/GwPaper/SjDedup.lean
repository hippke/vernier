-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjSplit
import GwPaper.ShInsts

/-!
# SjDedup: first-use order commutes with splitting; instants are unchanged by splitting


Statements (Q13's `addNew acc t = if t ∈ acc then acc else acc ++ [t]`; Sh's
`instsOf L = (L.map Prod.fst).foldl addNew []`):
* `foldl_addNew_flatMap_cSplit`: deduplicating the split list = splitting the deduplicated list,
  for every accumulator of the form `A.flatMap cSplit`.
* `foldl_addNew_dup`: doubling every entry does not change the first-occurrence list.
* `instsOf_flatMap_cSplit`: `instsOf (L.flatMap cSplit) = instsOf L` (left: real coordinates,
  `r = 4`; right: complex samples, `r = 2`).

## Proof plan
* `foldl_addNew_flatMap_cSplit`: induction on `l` generalizing `A`.
  `nil`: `simp`. `cons q l ih`: `List.flatMap_cons`, `cSplit`, `List.foldl_cons`, `List.foldl_append`
  reduce the left side to `(l.flatMap cSplit).foldl addNew (addNew (addNew (A.flatMap cSplit) (cRe q)) (cIm q))`.
  Case `q ∈ A`: `cRe q ∈ A.flatMap cSplit`, `cIm q ∈ A.flatMap cSplit` (`cRe_mem_flatMap`,
  `cIm_mem_flatMap`), so both `addNew`s are the identity (`addNew`, `if_pos`), and `addNew A q = A`;
  apply `ih A`.
  Case `q ∉ A`: `cRe q ∉ A.flatMap cSplit` (so the first `addNew` appends); `cIm q ∉
  A.flatMap cSplit ++ [cRe q]` (`List.mem_append`, `cIm_mem_flatMap`, `cRe_ne_cIm`), so the second
  appends; the accumulator becomes `(A ++ [q]).flatMap cSplit` (`flatMap_cSplit_append`), and
  `addNew A q = A ++ [q]`; apply `ih (A ++ [q])`.
* `foldl_addNew_dup`: induction on `l` generalizing `acc`; the step needs
  `addNew (addNew acc b) b = addNew acc b`: `b ∈ addNew acc b` (`unfold addNew; split_ifs`, `simp`),
  then `if_pos`.
* `instsOf_flatMap_cSplit`: `rw [instsOf_eq_foldl, instsOf_eq_foldl]`;
  `(L.flatMap cSplit).map Prod.fst = (L.map Prod.fst).flatMap (fun b => [b, b])`
  (`List.map_flatMap`, `List.flatMap_map`, `simp [cSplit, cRe, cIm]`, or induction on `L`);
  then `foldl_addNew_dup`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem foldl_addNew_flatMap_cSplit : ∀ (l A : List CPos),
    (l.flatMap cSplit).foldl addNew (A.flatMap cSplit) = (l.foldl addNew A).flatMap cSplit := by
  intro l
  induction l with
  | nil => intro A; simp
  | cons q l ih =>
    intro A
    have hL : (q :: l).flatMap cSplit = cRe q :: cIm q :: l.flatMap cSplit := by
      simp [List.flatMap_cons, cSplit]
    rw [hL]
    simp only [List.foldl_cons]
    by_cases hq : q ∈ A
    · have h1 : addNew (A.flatMap cSplit) (cRe q) = A.flatMap cSplit := by
        unfold addNew
        rw [if_pos ((cRe_mem_flatMap A q).2 hq)]
      have h2 : addNew (A.flatMap cSplit) (cIm q) = A.flatMap cSplit := by
        unfold addNew
        rw [if_pos ((cIm_mem_flatMap A q).2 hq)]
      have h3 : addNew A q = A := by
        unfold addNew
        rw [if_pos hq]
      rw [h1, h2, h3]
      exact ih A
    · have h1 : addNew (A.flatMap cSplit) (cRe q) = A.flatMap cSplit ++ [cRe q] := by
        unfold addNew
        rw [if_neg (fun h => hq ((cRe_mem_flatMap A q).1 h))]
      have h2 : addNew (A.flatMap cSplit ++ [cRe q]) (cIm q)
          = A.flatMap cSplit ++ [cRe q] ++ [cIm q] := by
        unfold addNew
        rw [if_neg]
        intro h
        rw [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact hq ((cIm_mem_flatMap A q).1 h)
        · exact cRe_ne_cIm q q h.symm
      have h3 : addNew A q = A ++ [q] := by
        unfold addNew
        rw [if_neg hq]
      rw [h1, h2, h3, ← flatMap_cSplit_append A q]
      exact ih (A ++ [q])

theorem foldl_addNew_dup {B : Type} [DecidableEq B] : ∀ (l acc : List B),
    (l.flatMap fun b => [b, b]).foldl addNew acc = l.foldl addNew acc := by
  have key : ∀ (acc : List B) (b : B), addNew (addNew acc b) b = addNew acc b := by
    intro acc b
    have hb : b ∈ addNew acc b := by
      unfold addNew
      split_ifs with h <;> simp [h]
    show (if b ∈ addNew acc b then addNew acc b else addNew acc b ++ [b]) = addNew acc b
    rw [if_pos hb]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons b l ih =>
    intro acc
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    rw [key acc b]
    exact ih _

theorem instsOf_flatMap_cSplit (L : List CPos) : instsOf (L.flatMap cSplit) = instsOf L := by
  have hmap : (L.flatMap cSplit).map Prod.fst = (L.map Prod.fst).flatMap (fun b => [b, b]) := by
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, ih, cSplit, cRe, cIm,
        List.cons_append, List.nil_append, List.map_nil]
  rw [instsOf_eq_foldl, instsOf_eq_foldl, hmap]
  exact foldl_addNew_dup _ _

end GwPaper.Sg
