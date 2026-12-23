-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ROABPFactor

/-!
# Hankel rank of the sorted lift of an ROABP is at most `#vertices + 1` (package `ROABPRank`)

Source: LOWER.md Cor. 2.2, proof ("so r <= #vertices + 1").

Proof plan.
1. Generating family: `fullSorted pos (vfun v)` for `v : V`, and `deltaNil`.
2. `res (sortedLift pos f) [] = sortedLift pos f = fullSorted pos (vfun src) - f̂(∅) • deltaNil`
   (`cubeFun = vfun src`, `List.IsChain` of `[]` is true, `List.toFinset_nil`).
   For `I ≠ []`, `res (sortedLift pos f) I = res (fullSorted pos f) I` (`I ++ J ≠ []`,
   `List.append_eq_nil_iff`), in the span by `res_fullSorted_mem`.
3. `residualSpan ≤ span (range gen)` with `gen : Option V → List ι → ℝ`, `some v ↦ fullSorted pos (vfun v)`,
   `none ↦ deltaNil` (`Submodule.span_le`, `Submodule.span_mono`). `Submodule.finrank_mono` (finite-dimensionality
   from `Module.Finite.span_of_finite`), then `finrank_range_le_card` and `Fintype.card_option`. Indexing by
   `Option V` avoids `DecidableEq` on word series.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The generating family indexed by `Option V`: `some v ↦ fullSorted pos (vfun v)`, `none ↦ deltaNil`. -/
private noncomputable def gen (P : ROABP ι V) : Option V → List ι → ℝ
  | none => deltaNil
  | some v => fullSorted P.pos (P.vfun v)

/-- Every residual of the sorted lift lies in the span of the generating family. -/
private lemma res_sortedLift_mem (P : ROABP ι V) (hP : P.WF) (I : List ι) :
    res (sortedLift P.pos P.cubeFun) I ∈ Submodule.span ℝ (Set.range (gen P)) := by
  by_cases hI : I = []
  · subst hI
    -- `res (sortedLift) [] = fullSorted (vfun src) - f̂(∅) • deltaNil`
    have hfun : res (sortedLift P.pos P.cubeFun) [] =
        fullSorted P.pos (P.vfun P.src) - walsh P.cubeFun ∅ • deltaNil := by
      funext J
      by_cases hJ : J = []
      · subst hJ
        simp [res, sortedLift, fullSorted, deltaNil, ROABP.cubeFun]
      · simp [res, sortedLift, fullSorted, deltaNil, hJ, ROABP.cubeFun]
    rw [hfun]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨some P.src, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
  · -- for a nonempty prefix the sorted lift and the full sorted series have the same residual
    have hfun : res (sortedLift P.pos P.cubeFun) I = res (fullSorted P.pos P.cubeFun) I := by
      funext J
      have hne : I ++ J ≠ [] := fun h => hI (List.append_eq_nil_iff.mp h).1
      simp [res, sortedLift, hne]
    rw [hfun]
    refine Submodule.span_mono ?_ (ROABP.res_fullSorted_mem P hP I hI)
    rintro _ ⟨v, rfl⟩
    exact ⟨some v, rfl⟩

theorem ROABP.hankelRank_le (P : ROABP ι V) (hP : P.WF) :
    hankelRank (sortedLift P.pos P.cubeFun) ≤ Fintype.card V + 1 := by
  -- the residual space lies in the span of the finite family `gen P`
  have hle : residualSpan (sortedLift P.pos P.cubeFun) ≤
      Submodule.span ℝ (Set.range (gen P)) := by
    unfold residualSpan
    rw [Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    exact res_sortedLift_mem P hP I
  have hfin : Module.Finite ℝ (Submodule.span ℝ (Set.range (gen P))) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  unfold hankelRank
  calc Module.finrank ℝ (residualSpan (sortedLift P.pos P.cubeFun))
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (gen P))) :=
        Submodule.finrank_mono hle
    _ = (Set.range (gen P)).finrank ℝ := rfl
    _ ≤ Fintype.card (Option V) := finrank_range_le_card (gen P)
    _ = Fintype.card V + 1 := Fintype.card_option

end GwExponent.Algebra
