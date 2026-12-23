-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrExpr
import GwExponent.Algebra.StrSyn

/-!
# Compiled formulas with the syntactic condition are structured (package `StrExprOK`)

Proof plan. `toCirc_structuredSyn`: `compileE_mul` with `gs = []` (`List.getElem?_nil`: first alternative impossible);
`suppOpd C t o = suppI.opd (suppI.pre C.gates t) o` by definition; the second alternative gives `(mul e1 e2).OK sp`,
whose last two conjuncts are the condition. `toCirc_evalR`: `evalR = (realI y).run`, `Interp.run` reads the output operand
at position `length`: `compileE_opd` with `hs = []`, then `evalR_evalI`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The circuit of a formula with the syntactic condition is structured: a product gate of `e.toCirc` comes from a
product node `mul e1 e2` of `e` (`compileE_mul` with the empty gate list), whose condition is the claim. -/
theorem toCirc_structuredSyn {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) (e : SExpr ι) (he : e.OK sp) :
    StructuredSyn e.toCirc sp := by
  refine ⟨hsp, fun t a b hg => ?_⟩
  have hg' : (compileE e []).1[t]? = some (Gate.mul a b) := hg
  rcases compileE_mul sp e he [] t a b hg' with h | ⟨e1, e2, hok, ha, hb⟩
  · simp at h
  · obtain ⟨_, _, hdisj, hsplit⟩ := hok
    have ha' : suppOpd e.toCirc t a = e1.supp := ha
    have hb' : suppOpd e.toCirc t b = e2.supp := hb
    rw [ha', hb']
    exact ⟨hdisj, hsplit⟩

/-- The real value of the circuit of a formula is the real value of the formula: the output operand is read at the
end of the gate list (`compileE_opd` with empty extensions), and `evalR_evalI` identifies the real interpretation. -/
theorem toCirc_evalR (e : SExpr ι) (y : ι → ℝ) : evalR e.toCirc y = e.evalR y := by
  have h := compileE_opd (realI y) e [] [] (compileE e []).1.length le_rfl (by simp)
  simp only [List.append_nil] at h
  rw [← evalR_evalI y e]
  exact h

end GwExponent.Algebra
