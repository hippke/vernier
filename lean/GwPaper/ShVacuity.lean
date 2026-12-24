-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShCount

/-!
# ShVacuity: the hypotheses of the ops headlines are satisfiable; the counting is tight


* `ops_hyps_sat`: the program `halt 0` satisfies all program hypotheses of `ops_of_cert` and
  `ops_whole_of_cert` (arity, measurability, statistical test, size `0`, cost `0`, whole instants).
* `exWhole`: a program that reads the four coordinates of instant `0` and applies one counted
  operation of weight `2` with these four operands (a thresholded sum): it uses whole instants,
  satisfies `WF 2`, is measurable, and costs exactly `6` (= `1.5 ×` its `4` used words), so the
  constant `3` of `ops_whole_of_cert` (6 word-operations per instant = 3 per paper sample) is the
  exact rate of the reduction.
* `exSparse`: a program that reads coordinate `0` of instants `0` and `1` and applies one binary
  operation of weight `1`: cost `3`, two touched instants, so `inst_cost_le` holds with equality
  (`3 · (4 · 2) = 8 · 3`): the constant `3/4` of `ops_of_cert` is the exact rate of the reduction.

## Proof plan
* Instants `0, 1 : Fin nInst` from `0 < nInst`, `1 < nInst` (`by unfold nInst rate TobsS; norm_num`).
* `ops_hyps_sat`: `WF 2 (halt 0) = True`; `used (halt 0) x = []` (`simp [used, foA, refs]`), so the
  sets in `MeasProg` are `Set.univ` or `∅` (`by_cases l = []`, `MeasurableSet.univ`/`.empty`);
  `out = 0`: `measurable_const`, `Set.mem_Icc`; integrals of `0` (`integral_zero`/`simp`);
  `cost = 0` (`simp [cost, readList, nops]`), `integrable_zero`.
* `exWhole`/`exSparse`: evaluate `used`, `cost` with
  `simp [used, foA, refs, opRefs, catFin, opdPos, addNew, cost, readList, nops, out, opv]`
  (`Fin.ext_iff`/`Prod.ext_iff` decide the membership tests); `WF` by `simp [WF]`/`norm_num`;
  `MeasProg` since `used` is constant (as above); `UsesWholeInstants`: membership in the explicit
  4-element list, `fin_cases a`. For `exSparse`: `instsOf` of the explicit used list has length 2
  (`simp [instsOf, addNew]`, instants `0 ≠ 1`).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem nInst_gt_one : 1 < nInst := by
  unfold nInst rate TobsS
  norm_num

/-- Instant `0`. -/
def inst0 : Fin nInst := ⟨0, by have := nInst_gt_one; omega⟩

/-- Instant `1`. -/
def inst1 : Fin nInst := ⟨1, nInst_gt_one⟩

theorem shVac_inst01 : inst1 ≠ inst0 := by
  intro h
  have := congrArg Fin.val h
  simp [inst0, inst1] at this

/-- A program whose used list is the same fixed list `L` for every data vector is measurable. -/
theorem shVac_measProg_const {p : Prog Coord} {L : List Coord} (h : ∀ x, used p x = L) :
    MeasProg p := by
  intro l
  by_cases hl : L = l
  · have : {x : Coord → ℝ | used p x = l} = Set.univ := by
      ext x
      simp [h, hl]
    rw [this]
    exact MeasurableSet.univ
  · have : {x : Coord → ℝ | used p x = l} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [h x]
      exact hl
    rw [this]
    exact MeasurableSet.empty

/-- Example program using a whole instant: thresholded sum of the four coordinates of instant 0. -/
def exWholeProg : Prog Coord :=
  .read (inst0, 0) <| .read (inst0, 1) <| .read (inst0, 2) <| .read (inst0, 3) <|
    .op 4 2 (fun v => if 0 < v 0 + v 1 + v 2 + v 3 then 1 else 0) (fun i => Operand.rd i)
      (fun v => .halt v)

/-- Example program touching two instants with one word each: sign test of `x(0,0) + x(1,0)`. -/
def exSparseProg : Prog Coord :=
  .read (inst0, 0) <| .read (inst1, 0) <|
    .op 2 1 (fun v => if 0 < v 0 + v 1 then 1 else 0) (fun i => Operand.rd i) (fun v => .halt v)

theorem ops_hyps_sat :
    WF 2 (Prog.halt 0 : Prog Coord) ∧ MeasProg (Prog.halt 0 : Prog Coord) ∧
      (∀ x q, q ∈ used (Prog.halt 0 : Prog Coord) x → ∀ a : Fin 4,
        (q.1, a) ∈ used (Prog.halt 0 : Prog Coord) x) ∧
      TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out (Prog.halt 0 : Prog Coord) x [] []) ∧
      ∫ x, out (Prog.halt 0 : Prog Coord) x [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100 ∧
      Integrable (fun x => (cost (Prog.halt 0 : Prog Coord) x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ)) ∧
      ∫ x, (cost (Prog.halt 0 : Prog Coord) x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) = 0 := by
  have hu : ∀ x : Coord → ℝ, used (Prog.halt 0 : Prog Coord) x = [] :=
    fun x => foA_halt 0 x [] [] []
  have hφ : (fun x : Coord → ℝ => out (Prog.halt 0 : Prog Coord) x [] []) = fun _ => 0 :=
    funext fun x => by simp [out]
  have hc : (fun x : Coord → ℝ => (cost (Prog.halt 0 : Prog Coord) x : ℝ)) = fun _ => 0 :=
    funext fun x => by simp [cost, readList, nops]
  refine ⟨by simp [WF], shVac_measProg_const hu, fun x q hq => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu x] at hq
    simp at hq
  · rw [hφ]
    exact ⟨measurable_const, fun x => by simp⟩
  · rw [hφ]
    simp
  · rw [hc]
    exact integrable_zero _ _ _
  · rw [hc]
    simp

theorem exWhole :
    WF 2 exWholeProg ∧ MeasProg exWholeProg ∧
      (∀ x q, q ∈ used exWholeProg x → ∀ a : Fin 4, (q.1, a) ∈ used exWholeProg x) ∧
      ∀ x, cost exWholeProg x = 6 ∧ (used exWholeProg x).length = 4 := by
  have hu : ∀ x : Coord → ℝ, used exWholeProg x =
      [(inst0, 0), (inst0, 1), (inst0, 2), (inst0, 3)] := fun x => by
    simp [used, foA, refs, opRefs, catFin, opdPos, addNew, exWholeProg]
  refine ⟨by simp [WF, exWholeProg], shVac_measProg_const hu, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro x q hq a
    rw [hu x] at hq ⊢
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> fin_cases a <;> simp
  · simp [cost, readList, nops, exWholeProg]
  · rw [hu x]
    rfl

theorem exSparse :
    WF 2 exSparseProg ∧ MeasProg exSparseProg ∧
      ∀ x, cost exSparseProg x = 3 ∧ (instsOf (used exSparseProg x)).length = 2 ∧
        3 * (4 * (instsOf (used exSparseProg x)).length) = 8 * cost exSparseProg x := by
  have hu : ∀ x : Coord → ℝ, used exSparseProg x = [(inst0, 0), (inst1, 0)] := fun x => by
    simp [used, foA, refs, opRefs, catFin, opdPos, addNew, exSparseProg, shVac_inst01]
  have hc : ∀ x, cost exSparseProg x = 3 := fun x => by
    simp [cost, readList, nops, exSparseProg]
  refine ⟨(by simp [WF, exSparseProg]), shVac_measProg_const hu, fun x => ⟨hc x, ?_, ?_⟩⟩
  · rw [hu x]
    simp [instsOf, addNew, shVac_inst01]
  · rw [hu x, hc x]
    simp [instsOf, addNew, shVac_inst01]

end GwPaper.Sg
