-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjDefs
import GwPaper.ShCount

/-!
# SjCount: touched instants versus used complex samples versus operations (pathwise)


For a complex-word program `p` with arity condition `WF 2` on the data `cData x`:
* `cCost_ge` (Q13 `cost_ge` in complex words, the paper's "at least 1.5 M operations"):
  `3 · #used complex samples ≤ 2 · cost`.
* `cinst_cost_le` (every program): `3 · (4 · #touched instants) ≤ 8 · cost`
  (`#instants ≤ #used samples`).
* `cinst_cost_le_both` (`UsesBothDetectors`): `3 · (4 · #touched instants) ≤ 4 · cost`
  (`2 · #instants = #used samples`).
`4 · #instants` is the number of real coordinates the instant-lazy design reads, i.e. `2 · #instants`
paper samples.

## Proof plan
* `cCost_ge`: `have h := cost_ge 2 p hWF (cData x)` (`(2 + 1) * #used ≤ 2 * cost`); `omega` (or `simpa`).
* `cinst_cost_le`: `length_instsOf_le (used p (cData x))` (Sh) and `cCost_ge`; `omega`.
* `cinst_cost_le_both`: `whole_length (used p (cData x)) (nodup_used p _) (hb x)` with `r = 2`
  (Sh, generic in `B`, `r`) gives `2 · #instants = #used`; with `cCost_ge`, `omega`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem cCost_ge (p : Prog CPos) (hWF : WF 2 p) (x : Coord → ℝ) :
    3 * (used p (cData x)).length ≤ 2 * cost p (cData x) := by
  have h := cost_ge 2 p hWF (cData x)
  norm_num at h
  exact h

theorem cinst_cost_le (p : Prog CPos) (hWF : WF 2 p) (x : Coord → ℝ) :
    3 * (4 * (instsOf (used p (cData x))).length) ≤ 8 * cost p (cData x) := by
  have h1 := length_instsOf_le (used p (cData x))
  have h2 := cCost_ge p hWF x
  omega

theorem cinst_cost_le_both (p : Prog CPos) (hWF : WF 2 p) (hb : UsesBothDetectors p)
    (x : Coord → ℝ) :
    3 * (4 * (instsOf (used p (cData x))).length) ≤ 4 * cost p (cData x) := by
  have hc := whole_length (used p (cData x)) (nodup_used p (cData x)) (hb x)
  have h2 := cCost_ge p hWF x
  omega

end GwPaper.Sg
