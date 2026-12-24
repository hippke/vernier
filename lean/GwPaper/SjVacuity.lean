-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjDefs
import GwPaper.ShInsts

/-!
# SjVacuity: the complex-word hypotheses are satisfiable; the reduction rates are attained


* `cops_hyps_sat`: `halt 0` satisfies every program hypothesis of `cops_of_cert` and
  `cops_both_of_cert` (arity, measurability, both detectors, statistical test, size 0, cost 0).
* `exBothC_spec`: the program `exBothC` reads both complex samples of instant `0` and applies one
  two-operand operation of weight 1 (thresholded network power `|z₁|² + |z₂|²`): it satisfies
  `WF 2`, `CMeasProg`, `UsesBothDetectors`, costs exactly `3` for its `2` used samples and one
  touched instant, so `cinst_cost_le_both` holds with equality (`3 · (4 · 1) = 4 · 3`): the constant
  `3/2` of `cops_both_of_cert` is the exact rate of the reduction (1.5 operations per paper sample).
* `exSparseC_spec`: `exSparseC` reads the detector-1 sample of instants `0` and `1` and applies one
  two-operand operation: cost `3`, two touched instants, `cinst_cost_le` holds with equality
  (`3 · (4 · 2) = 8 · 3`): the constant `3/4` of `cops_of_cert` is the exact rate for general programs.
* `knee_budget_lt_full`: the knee budget `4.32e10` operations is below `1.5 ×` the number
  `2 · nInst ≈ 9.33e10` of complex samples in the data, so the knee headline is not about programs
  that read everything (`cCost_ge`: such programs cost at least `1.4e11`).

## Proof plan
* `sjI0`, `sjI1`: defined below with `by unfold nInst rate TobsS; norm_num`.
* `cops_hyps_sat`: `WF 2 (halt 0) = True` (`trivial`/`simp [WF]`); `used (halt 0) y = []`
  (`simp [used, foA, refs]`), so every set in `CMeasProg` is `Set.univ` or `∅`
  (`by_cases hl : l = []`, `simp [hl]`, `MeasurableSet.univ`/`.empty`); `UsesBothDetectors`:
  membership in `[]` is false; `out = 0` (`simp [out]`): `measurable_const`, `Set.mem_Icc`;
  `integral_zero`/`simp`; `cost = 0` (`simp [cost, readList, nops]`), `integrable_zero`.
* `exBothC_spec`/`exSparseC_spec`: evaluate `used`, `cost`, `instsOf` with
  `simp [exBothC, used, foA, refs, opRefs, catFin, opdPos, addNew, cost, readList, nops, opv,
  instsOf]` (decide the membership tests with `Prod.ext_iff`, `Fin.ext_iff`, `sjI0`, `sjI1`;
  `sjI1 ≠ sjI0` by `Fin.ext_iff`/`decide` on the values `1 ≠ 0`); the used list is the constant
  `[(sjI0, 0), (sjI0, 1)]` (resp. `[(sjI0, 0), (sjI1, 0)]`), so `CMeasProg` as above (sets `univ`/`∅`);
  `WF 2`: `simp [WF]` (`2 ≤ 2 * 1`); `UsesBothDetectors`: `fin_cases δ`, membership in the explicit list.
* `knee_budget_lt_full`: `unfold nInst rate TobsS; norm_num`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

/-- Instant `0` (Sj copy). -/
def sjI0 : Fin nInst := ⟨0, by unfold nInst rate TobsS; norm_num⟩

/-- Instant `1` (Sj copy). -/
def sjI1 : Fin nInst := ⟨1, by unfold nInst rate TobsS; norm_num⟩

/-- Example program using both detectors: thresholded network power of instant 0. -/
def exBothC : Prog CPos :=
  .read (sjI0, 0) <| .read (sjI0, 1) <|
    .op 2 1 (fun v => if 10 < Complex.normSq (cEnc.symm (v 0)) + Complex.normSq (cEnc.symm (v 1))
        then 1 else 0)
      (fun i => Operand.rd i) (fun v => .halt v)

/-- Example program touching two instants with one complex sample each (detector 1). -/
def exSparseC : Prog CPos :=
  .read (sjI0, 0) <| .read (sjI1, 0) <|
    .op 2 1 (fun v => if 10 < Complex.normSq (cEnc.symm (v 0)) + Complex.normSq (cEnc.symm (v 1))
        then 1 else 0)
      (fun i => Operand.rd i) (fun v => .halt v)

private lemma sj_ne : sjI1 ≠ sjI0 := by
  intro h
  have := congrArg Fin.val h
  simp [sjI0, sjI1] at this

/-- A program whose used list does not depend on the data is measurable. -/
private lemma sj_meas_of_const {p : Prog CPos} {L : List CPos}
    (h : ∀ x : Coord → ℝ, used p (cData x) = L) : CMeasProg p := by
  intro l
  simp only [h]
  exact MeasurableSet.const _

private lemma sj_used_halt : ∀ x : Coord → ℝ, used (Prog.halt 0 : Prog CPos) (cData x) = [] := by
  intro x
  simp [used, foA, refs]

private lemma sj_used_both : ∀ x : Coord → ℝ,
    used exBothC (cData x) = [(sjI0, (0 : Fin 2)), (sjI0, (1 : Fin 2))] := by
  intro x
  simp [exBothC, used, foA, refs, opRefs, catFin, opdPos, addNew]

private lemma sj_used_sparse : ∀ x : Coord → ℝ,
    used exSparseC (cData x) = [(sjI0, (0 : Fin 2)), (sjI1, (0 : Fin 2))] := by
  intro x
  simp [exSparseC, used, foA, refs, opRefs, catFin, opdPos, addNew, sj_ne]

theorem cops_hyps_sat :
    WF 2 (Prog.halt 0 : Prog CPos) ∧ CMeasProg (Prog.halt 0 : Prog CPos) ∧
      UsesBothDetectors (Prog.halt 0 : Prog CPos) ∧
      TauCeti.IsStatisticalTest (fun x : Coord → ℝ => out (Prog.halt 0 : Prog CPos) (cData x) [] []) ∧
      ∫ x, out (Prog.halt 0 : Prog CPos) (cData x) [] [] ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤ 1 / 100 ∧
      Integrable (fun x => (cost (Prog.halt 0 : Prog CPos) (cData x) : ℝ))
        (GwQ7.dataLaw (0 : Coord → ℝ)) ∧
      ∫ x, (cost (Prog.halt 0 : Prog CPos) (cData x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) = 0 := by
  have hout : (fun x : Coord → ℝ => out (Prog.halt 0 : Prog CPos) (cData x) [] []) =
      fun _ => (0 : ℝ) := funext fun x => rfl
  have hc : (fun x : Coord → ℝ => (cost (Prog.halt 0 : Prog CPos) (cData x) : ℝ)) =
      fun _ => (0 : ℝ) := funext fun x => by simp [cost, readList, nops]
  refine ⟨trivial, sj_meas_of_const sj_used_halt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x q hq
    rw [sj_used_halt x] at hq
    exact absurd hq (List.not_mem_nil)
  · rw [hout]
    exact ⟨measurable_const, fun x => by norm_num⟩
  · rw [hout, integral_zero]
    norm_num
  · rw [hc]
    exact integrable_const _
  · rw [hc, integral_zero]

theorem exBothC_spec :
    WF 2 exBothC ∧ CMeasProg exBothC ∧ UsesBothDetectors exBothC ∧
      ∀ x : Coord → ℝ, cost exBothC (cData x) = 3 ∧ (used exBothC (cData x)).length = 2 ∧
        (instsOf (used exBothC (cData x))).length = 1 ∧
        3 * (4 * (instsOf (used exBothC (cData x))).length) = 4 * cost exBothC (cData x) := by
  have hc : ∀ x : Coord → ℝ, cost exBothC (cData x) = 3 := fun x => by
    simp [cost, exBothC, readList, nops]
  refine ⟨?_, sj_meas_of_const sj_used_both, ?_, fun x => ?_⟩
  · simp [WF, exBothC]
  · intro x q hq δ
    rw [sj_used_both x] at hq ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> fin_cases δ <;> simp
  · refine ⟨hc x, ?_, ?_, ?_⟩
    · rw [sj_used_both x]; rfl
    · rw [sj_used_both x]; simp [instsOf, addNew]
    · rw [sj_used_both x, hc x]; simp [instsOf, addNew]

theorem exSparseC_spec :
    WF 2 exSparseC ∧ CMeasProg exSparseC ∧
      ∀ x : Coord → ℝ, cost exSparseC (cData x) = 3 ∧
        (instsOf (used exSparseC (cData x))).length = 2 ∧
        3 * (4 * (instsOf (used exSparseC (cData x))).length) = 8 * cost exSparseC (cData x) := by
  have hc : ∀ x : Coord → ℝ, cost exSparseC (cData x) = 3 := fun x => by
    simp [cost, exSparseC, readList, nops]
  refine ⟨?_, sj_meas_of_const sj_used_sparse, fun x => ?_⟩
  · simp [WF, exSparseC]
  · refine ⟨hc x, ?_, ?_⟩
    · rw [sj_used_sparse x]; simp [instsOf, addNew, sj_ne]
    · rw [sj_used_sparse x, hc x]; simp [instsOf, addNew, sj_ne]

theorem knee_budget_lt_full : (432 * 10 ^ 8 : ℝ) < 3 / 2 * (2 * (nInst : ℝ)) := by
  unfold nInst rate TobsS
  norm_num

end GwPaper.Sg
