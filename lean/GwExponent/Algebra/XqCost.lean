-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqRun
import GwExponent.Stability.QuadMGF

/-!
# Part Xq: expected cost of a symmetric search (package `XqCost`)

Source: `TREESHARED.md` sect. 4 (COMPOSE Cor 2.2 (a): `E₀ #tests ≥ |J0| P₀(no alarm)`).
* `xq_measurableSet_xqSet`: positive events over symmetric gates are measurable (closed) sets.
* `xq_empty_not_mem`: if the null alarm probability is `< 1`, the alarm event has no empty clause.
* `xq_cost_ge`: `#uncond · (1 - γ d (alarm event)) ≤ E₀[cost]`.

Proof plan.
* `xq_measurableSet_xqSet`: copy `PosEvent.measurableSet_set` (Lemmas.lean): `xqSet = ⋃_{c ∈ clauses} ⋂_{i ∈ c} {b - u ≤ score}`,
  each `{b - u ≤ qf A x - tr A}` closed (`isClosed_le continuous_const`, `QuadMGF.continuous_qf`),
  `Finset.measurableSet_biUnion`, `Finset.measurableSet_biInter`.
* `xq_empty_not_mem`: if `∅ ∈ clauses` then `xqSet = univ` (vacuous clause), `γ d univ = 1` (probability measure).
* `xq_cost_ge`: pointwise `(compl alarmSet).indicator (fun _ => #uncond) x ≤ cost x` (`xq_uncond_le_cost`,
  `Nat.cast_le`); `lintegral_mono`, `lintegral_indicator_const (meas.compl)`, `measure_compl` (`prob_compl_eq_one_sub`),
  `measure_univ`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centred score of a symmetric gate is continuous (a polynomial in the coordinates). -/
private theorem xq_continuous_score (g : XqGate d) : Continuous g.score := by
  unfold XqGate.score GwExponent.qf
  fun_prop

theorem xq_measurableSet_xqSet (E : PosEvent ι) (bank : ι → XqGate d) (u : ℝ) :
    MeasurableSet (E.xqSet bank u) := by
  have hset : E.xqSet bank u =
      ⋃ c ∈ E.clauses, ⋂ i ∈ c, {x : Sp d | (bank i).b - u ≤ (bank i).score x} := by
    ext x
    simp [PosEvent.xqSet, PosEvent.xqHolds, XqGate.Pass]
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun c _ => Finset.measurableSet_biInter _ fun i _ => ?_
  exact measurableSet_le measurable_const (xq_continuous_score (bank i)).measurable

theorem xq_empty_not_mem (S : XqSearch d ι) (h : γ d (S.alarmEv.xqSet S.bank 0) < 1) :
    ∅ ∉ S.alarmEv.clauses := by
  intro hmem
  have huniv : S.alarmEv.xqSet S.bank 0 = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact ⟨∅, hmem, fun i hi => by simp at hi⟩
  rw [huniv, measure_univ] at h
  exact lt_irrefl _ h

theorem xq_cost_ge (S : XqSearch d ι) :
    (S.uncond.card : ℝ≥0∞) * (1 - γ d (S.alarmEv.xqSet S.bank 0)) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  have hmeas : MeasurableSet (S.alarmEv.xqSet S.bank 0) :=
    xq_measurableSet_xqSet S.alarmEv S.bank 0
  have hle : ∫⁻ x, (S.alarmEv.xqSet S.bank 0)ᶜ.indicator
      (fun _ => (S.uncond.card : ℝ≥0∞)) x ∂(γ d) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ (S.alarmEv.xqSet S.bank 0)ᶜ
    · rw [Set.indicator_of_mem hx]
      have hnot : ¬ S.alarmEv.xqHolds S.bank 0 x := hx
      exact_mod_cast xq_uncond_le_cost S hnot
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  rw [lintegral_indicator_const hmeas.compl, prob_compl_eq_one_sub hmeas] at hle
  exact hle

end GwExponent.Algebra
