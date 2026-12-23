-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs

/-!
# Oracle programs: the null run (package `AdtOProg`, for ADT Thm 3.3)

Source: `ADT.md` Def 1.2.

Statements.
* `toSQ_path_null`: the queries asked on the null run of `toSQ gs A` are the functions of the queried nodes listed by
  `nullQueries gs A`.
* `prefix_nullGates`: the null-run circuit extends the starting circuit; `nullQueries_prefix`: every queried node lives
  in a prefix of the null-run circuit `nullGates gs A`.

Proof plan. All three by induction on `A` (`OProg.rec`; the `query new o k` case uses the IH for
`k (mlExt (cubeFn ⟨gs ++ new, o⟩) 0)`, generalising `gs`).
* `toSQ_path_null`: `SQTree.path`, `OProg.toSQ`, `OProg.nullQueries`, `e0Q`, `List.map_cons`.
* `prefix_nullGates`: leaf: `gs' = []` (`List.append_nil`); query: IH gives `(gs ++ new) ++ g'`; take `new ++ g'`
  (`List.append_assoc`).
* `nullQueries_prefix`: `List.mem_cons`: the head `(gs ++ new, o)` by `prefix_nullGates`; the tail by the IH.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The queries of the SQ algorithm `toSQ gs A` on the null oracle `e0Q` are the cube functions of the queried
pairs listed by `nullQueries gs A` (both follow the null run). -/
theorem toSQ_path_null (gs : List (Gate ι)) (A : OProg ι) :
    (A.toSQ gs).path e0Q = (A.nullQueries gs).map (fun q => cubeFn (⟨q.1, q.2⟩ : Circuit ι)) := by
  induction A generalizing gs with
  | leaf b => simp [OProg.toSQ, OProg.nullQueries, SQTree.path]
  | query new o k ih =>
    simp only [OProg.toSQ, OProg.nullQueries, SQTree.path, List.map_cons, e0Q]
    rw [ih (mlExt (cubeFn ⟨gs ++ new, o⟩) 0) (gs ++ new)]

/-- The null-run circuit `nullGates gs A` extends the starting circuit `gs`. -/
theorem prefix_nullGates (gs : List (Gate ι)) (A : OProg ι) : ∃ gs', gs ++ gs' = A.nullGates gs := by
  induction A generalizing gs with
  | leaf b => exact ⟨[], by simp [OProg.nullGates]⟩
  | query new o k ih =>
    obtain ⟨g', hg'⟩ := ih (mlExt (cubeFn ⟨gs ++ new, o⟩) 0) (gs ++ new)
    refine ⟨new ++ g', ?_⟩
    simp only [OProg.nullGates]
    rw [← List.append_assoc]
    exact hg'

/-- Every queried node of the null run lives in a prefix of the null-run circuit. -/
theorem nullQueries_prefix (gs : List (Gate ι)) (A : OProg ι) :
    ∀ q ∈ A.nullQueries gs, ∃ gs', q.1 ++ gs' = A.nullGates gs := by
  induction A generalizing gs with
  | leaf b => intro q hq; simp [OProg.nullQueries] at hq
  | query new o k ih =>
    intro q hq
    simp only [OProg.nullQueries, List.mem_cons] at hq
    simp only [OProg.nullGates]
    rcases hq with rfl | hq
    · exact prefix_nullGates (gs ++ new) (k (mlExt (cubeFn ⟨gs ++ new, o⟩) 0))
    · exact ih (mlExt (cubeFn ⟨gs ++ new, o⟩) 0) (gs ++ new) q hq

end GwExponent.Algebra
