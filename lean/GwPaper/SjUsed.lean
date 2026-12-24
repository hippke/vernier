-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjTrans
import GwPaper.SjDedup

/-!
# SjUsed: used samples, instants, measurability and power of the translated program


Statements:
* `used_toReal`: the real coordinates used by `cToReal p` on `x` are the complex samples used by
  `p` on `cData x`, each split into its two coordinates (first-use order kept).
* `insts_toReal`: both touch the same instants, in the same order.
* `measProg_toReal`: `CMeasProg p → MeasProg (cToReal p)`.
* `opPower_toReal`: `opPower (cToReal p) = cOpPower p` (Q13's population power of the translation).

## Proof plan
* `used_toReal`: `unfold used foA`; `rw [refs_toReal]`; the accumulator `[]` is `[].flatMap cSplit`
  (`List.flatMap_nil`); `exact foldl_addNew_flatMap_cSplit _ []` (after `simpa`).
* `insts_toReal`: `rw [used_toReal, instsOf_flatMap_cSplit]`.
* `measProg_toReal`: `intro l`; `simp_rw [used_toReal]`; write
  `{x | (used p (cData x)).flatMap cSplit = l} = ⋃ L ∈ {L : List CPos | L.flatMap cSplit = l}, {x | used p (cData x) = L}`
  (`ext x; simp`), then `MeasurableSet.biUnion (Set.to_countable _) (fun L _ => hp L)` (pattern of
  Q13 `measSet_used`; `List CPos` is countable since `CPos` is finite).
* `opPower_toReal`: `simp only [opPower, cOpPower, out_toReal]`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem used_toReal (p : Prog CPos) (x : Coord → ℝ) :
    used (cToReal p) x = (used p (cData x)).flatMap cSplit := by
  unfold used foA
  rw [refs_toReal]
  have h := foldl_addNew_flatMap_cSplit (refs p (cData x) [] []) []
  rw [List.flatMap_nil] at h
  exact h

theorem insts_toReal (p : Prog CPos) (x : Coord → ℝ) :
    instsOf (used (cToReal p) x) = instsOf (used p (cData x)) := by
  rw [used_toReal, instsOf_flatMap_cSplit]

theorem measProg_toReal {p : Prog CPos} (hp : CMeasProg p) : MeasProg (cToReal p) := by
  intro l
  simp_rw [used_toReal]
  have hset : {x : Coord → ℝ | (used p (cData x)).flatMap cSplit = l} =
      ⋃ L ∈ {L : List CPos | L.flatMap cSplit = l}, {x : Coord → ℝ | used p (cData x) = L} := by
    ext x
    simp
  rw [hset]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun L _ => hp L)

theorem opPower_toReal {Θ : Type*} [Fintype Θ] {d : ℕ} (p : Prog CPos) (wt : Θ → ℝ)
    (u : Θ → Coord → Fin d → ℝ) (π : Measure (Fin d → ℝ)) :
    opPower (cToReal p) wt u π = cOpPower p wt u π := by
  simp only [opPower, cOpPower, out_toReal]

end GwPaper.Sg
