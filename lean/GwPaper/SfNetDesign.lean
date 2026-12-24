-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sf package `SfNetDesign`: a concrete network-sample design (vacuity guard data)

Part Sf. Used by `SfSatisfiable`.

`sfDesign0` reads the instants in order, the four coordinates of instant `b` at reads
`4b, 4b+1, 4b+2, 4b+3` (`pos k = (k / 4, k % 4)`, independent of the data). It is a
`GwQ7.Design Coord (4 * nInst)` (predictable: constant; distinct: `k = 4 (k/4) + k % 4`;
measurable: the event `{z | pos k z = t}` does not depend on `z`) and a network design.
Definition and proofs complete (no sorry).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-- Position of read `k` in the in-order network design: instant `k / 4`, coordinate `k % 4`. -/
def sfPos0 (k : Fin (4 * nInst)) : Coord :=
  (⟨(k : ℕ) / 4, by have := k.isLt; omega⟩, ⟨(k : ℕ) % 4, Nat.mod_lt _ (by norm_num)⟩)

theorem sfPos0_injective : Function.Injective sfPos0 := by
  intro a b h
  simp only [sfPos0, Prod.mk.injEq, Fin.mk.injEq] at h
  apply Fin.ext
  have ha := Nat.div_add_mod (a : ℕ) 4
  have hb := Nat.div_add_mod (b : ℕ) 4
  omega

/-- The in-order network design (data-independent read order). -/
def sfDesign0 : GwQ7.Design Coord (4 * nInst) where
  pos k _ := sfPos0 k
  predictable _ _ _ _ := rfl
  distinct _ := sfPos0_injective
  meas _ _ := MeasurableSet.const _

theorem sfDesign0_isNet : IsNetDesign sfDesign0 := by
  intro z k
  refine ⟨rfl, fun k0 hk0 => ?_⟩
  change (sfPos0 k).1 = (sfPos0 k0).1
  simp only [sfPos0, Fin.mk.injEq]
  omega

end GwPaper.Sg
