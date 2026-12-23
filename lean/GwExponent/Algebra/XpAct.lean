-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs
import GwExponent.Algebra.GaussEquiv

/-!
# Part Xp: the search bound for positive-activation searches (package `XpAct`)

Purpose: the same bound as `xpSearch_bound` for the paper's search model (`GwExponent.Search`, positive activation,
data-dependent evaluation order), with tests in place of gates. Here the fail path is the set `uncond` of
unconditionally activated tests and the null budget for the cost is the alarm-event probability, exactly as in
`exponent_twelve` (and as in part Xq, `XqRun.lean`/`XqCost.lean`, whose gates are quadratic).

* `xpAct_alarm_uncond`: if `∅ ∉ alarmEv.clauses`, an alarm forces some unconditional test to pass.
  Plan: the alarm clause is nonempty, its tests pass and are evaluated (`alarm_witness`). Among the positions `k` of
  `run x` whose test passes at `x` take the least (`Nat.find`); its witness clause (`witness`) consists of passing
  tests evaluated at earlier positions, so by minimality the clause is empty, i.e. `∅ ∈ act (run x)[k]` and the test
  is in `uncond` (`Finset.mem_filter`). (Copy of the Xq proof `xq_alarm_uncond`, XqRun.lean.)
* `xpAct_alarmSet_measurable`: finite union over clauses of finite intersections (`Finset.measurableSet_biUnion`,
  `Finset.measurableSet_biInter`).
* `xpAct_cost_ge`: `#uncond · (1 - P₀(alarm event)) ≤ E₀[cost]`.
  Plan: outside `alarmSet` every unconditional test is activated (empty clause) hence evaluated (`exhaustive`);
  `run_nodup` gives `#uncond ≤ (run x).length` (`List.toFinset_card_of_nodup`, `Finset.card_le_card`);
  `lintegral_mono` with the indicator of `alarmSetᶜ`, `lintegral_indicator_const`, `prob_compl_eq_one_sub`.
* `xpAct_bound`: with footprints `(E j, c, ξ)` of mass `≤ δ` for the unconditional tests, budget
  `∑_{uncond} P₀(pass j) ≤ α̂`, alarm-event probability `≤ α`, power `≥ π`:
  `(1 - α)₊ (π - c α̂)₊ ≤ (δ + ξ) E₀[cost]`.
  Plan: if `α ≥ 1` the left side is `0`. Else `∅ ∉ alarmEv.clauses` (otherwise `alarmSet = univ` has probability
  `1 > α`). Power: as `xpSearch_power_le` (XpSearchCore) with `uncond` in place of `failSet`, using
  `xpAct_alarm_uncond` pointwise (copy that proof). Cost: `xpAct_cost_ge` and `ofReal(1-α) ≤ 1 - P₀(alarmSet)`.
  Combine as in `xpSearch_bound` (XpSearchBound).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xpAct_alarm_uncond {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : XpActSearch d ι)
    (hne : ∅ ∉ S.alarmEv.clauses) {x : Sp d} (h : S.alarm x) :
    ∃ j ∈ S.uncond, x ∈ S.pass j := by
  classical
  obtain ⟨c, hc, hcp⟩ := S.alarm_witness x h
  have hcne : c.Nonempty := by
    refine Finset.nonempty_of_ne_empty ?_
    rintro rfl
    exact hne hc
  obtain ⟨j0, hj0⟩ := hcne
  obtain ⟨hj0p, hj0r⟩ := hcp j0 hj0
  -- positions of passing tests in the run
  have hex : ∃ k, ∃ hk : k < (S.run x).length, x ∈ S.pass ((S.run x).get ⟨k, hk⟩) := by
    obtain ⟨⟨k, hk⟩, hkj⟩ := List.get_of_mem hj0r
    exact ⟨k, hk, by rw [hkj]; exact hj0p⟩
  have hk := Nat.find_spec hex
  obtain ⟨hklt, hkp⟩ := hk
  set k := Nat.find hex with hkdef
  obtain ⟨c', hc', hc'p⟩ := S.witness x k hklt
  have hemp : c' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hjp, k', hk'lt, hk'j⟩ := hc'p j hj
    have hk'len : k' < (S.run x).length := by
      have := (List.getElem?_eq_some_iff.mp hk'j).1
      exact this
    have hmin := Nat.find_min hex hk'lt
    apply hmin
    refine ⟨hk'len, ?_⟩
    have : (S.run x).get ⟨k', hk'len⟩ = j := by
      have := (List.getElem?_eq_some_iff.mp hk'j).2
      simpa using this
    rw [this]; exact hjp
  subst hemp
  refine ⟨(S.run x).get ⟨k, hklt⟩, ?_, hkp⟩
  simp only [XpActSearch.uncond, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hc'

theorem xpAct_alarmSet_measurable {d : ℕ} {ι : Type*} (S : XpActSearch d ι)
    (hpass : ∀ j, MeasurableSet (S.pass j)) : MeasurableSet S.alarmSet := by
  classical
  have : S.alarmSet = ⋃ c ∈ S.alarmEv.clauses, ⋂ j ∈ c, S.pass j := by
    ext x; simp [XpActSearch.alarmSet]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun c _ => Finset.measurableSet_biInter _ fun j _ => hpass j

theorem xpAct_cost_ge {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : XpActSearch d ι)
    (hpass : ∀ j, MeasurableSet (S.pass j)) :
    (S.uncond.card : ℝ≥0∞) * (1 - γ d S.alarmSet) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  have hA := xpAct_alarmSet_measurable S hpass
  calc (S.uncond.card : ℝ≥0∞) * (1 - γ d S.alarmSet)
      = (S.uncond.card : ℝ≥0∞) * γ d S.alarmSetᶜ := by rw [prob_compl_eq_one_sub hA]
    _ = ∫⁻ x, S.alarmSetᶜ.indicator (fun _ => (S.uncond.card : ℝ≥0∞)) x ∂(γ d) := by
        rw [lintegral_indicator_const hA.compl, mul_comm]
    _ ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S.alarmSetᶜ
        · rw [Set.indicator_of_mem hx]
          have hsub : S.uncond ⊆ (S.run x).toFinset := by
            intro i hi
            rw [List.mem_toFinset]
            simp only [XpActSearch.uncond, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact S.exhaustive x hx i ⟨∅, hi, by simp⟩
          have := (Finset.card_le_card hsub).trans_eq (List.toFinset_card_of_nodup (S.run_nodup x))
          exact_mod_cast this
        · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- `xpAct_bound` under the additional hypotheses `0 ≤ αh` (necessary, see the note below) and `0 ≤ α`. -/
theorem xpAct_bound_of_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Type*} [MeasurableSpace Λ]
    (S : XpActSearch d ι) (hpass : ∀ j, MeasurableSet (S.pass j)) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (E : ι → Set Λ) (hE : ∀ j, MeasurableSet (E j))
    {c ξ δ α αh π : ℝ} (hα0 : 0 ≤ α) (hαh0 : 0 ≤ αh) (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    (hmass : ∀ j ∈ S.uncond, μ (E j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ j ∈ S.uncond, ∀ l ∉ E j,
      γ d {x | x + s l ∈ S.pass j} ≤ ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)
    (hαh : ∑ j ∈ S.uncond, γ d (S.pass j) ≤ ENNReal.ofReal αh)
    (hα : γ d S.alarmSet ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * αh) ≤
      ENNReal.ofReal (δ + ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  classical
  by_cases hα1 : 1 ≤ α
  · have : ENNReal.ofReal (1 - α) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [this, zero_mul]; exact zero_le
  push Not at hα1
  -- no empty alarm clause
  have hne : ∅ ∉ S.alarmEv.clauses := by
    intro hmem
    have hall : S.alarmSet = Set.univ := by
      ext x; simp only [XpActSearch.alarmSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨∅, hmem, by simp⟩
    rw [hall, measure_univ] at hα
    linarith [ENNReal.one_le_ofReal.mp hα]
  set N : ℝ≥0∞ := (S.uncond.card : ℝ≥0∞) with hN
  -- power
  have hpow : ENNReal.ofReal π ≤ ENNReal.ofReal (c * αh) + N * ENNReal.ofReal (δ + ξ) := by
    refine hπ.trans ?_
    have hpt : ∀ l, γ d {x | S.alarm (x + s l)} ≤
        ∑ j ∈ S.uncond, ((E j).indicator (fun _ => (1 : ℝ≥0∞)) l +
          (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)) := by
      intro l
      calc γ d {x | S.alarm (x + s l)}
          ≤ γ d (⋃ j ∈ S.uncond, {x | x + s l ∈ S.pass j}) := by
            refine measure_mono fun x hx => ?_
            obtain ⟨j, hj, hjp⟩ := xpAct_alarm_uncond S hne (x := x + s l) hx
            simp only [Set.mem_iUnion]
            exact ⟨j, hj, hjp⟩
        _ ≤ ∑ j ∈ S.uncond, γ d {x | x + s l ∈ S.pass j} := measure_biUnion_finset_le _ _
        _ ≤ _ := by
            refine Finset.sum_le_sum fun j hj => ?_
            by_cases hl : l ∈ E j
            · rw [Set.indicator_of_mem hl]
              exact (prob_le_one).trans le_self_add
            · rw [Set.indicator_of_notMem hl, zero_add]
              exact hfoot j hj l hl
    calc ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ
        ≤ ∫⁻ l, ∑ j ∈ S.uncond, ((E j).indicator (fun _ => (1 : ℝ≥0∞)) l +
          (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)) ∂μ := lintegral_mono hpt
      _ = ∑ j ∈ S.uncond, (μ (E j) +
          (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)) := by
          rw [lintegral_finsetSum S.uncond (f := fun j l => (E j).indicator (fun _ => (1 : ℝ≥0∞)) l +
            (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)) (fun j _ =>
            (measurable_const.indicator (hE j)).add measurable_const)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_add_left (measurable_const.indicator (hE j)),
            lintegral_indicator_const (hE j), lintegral_const, measure_univ]
          simp
      _ ≤ ∑ j ∈ S.uncond, (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal (δ + ξ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [ENNReal.ofReal_add hδ hξ]
          calc μ (E j) + (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)
              ≤ ENNReal.ofReal δ + (ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ) :=
                add_le_add_left (hmass j hj) _
            _ = _ := by ring
      _ = ENNReal.ofReal c * ∑ j ∈ S.uncond, γ d (S.pass j) + N * ENNReal.ofReal (δ + ξ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (c * αh) + N * ENNReal.ofReal (δ + ξ) := by
          rw [ENNReal.ofReal_mul hc]
          gcongr
  have hpow' : ENNReal.ofReal (π - c * αh) ≤ N * ENNReal.ofReal (δ + ξ) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg hc hαh0)]
    exact tsub_le_iff_left.mpr hpow
  -- cost
  have hcost : N * ENNReal.ofReal (1 - α) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
    refine le_trans ?_ (xpAct_cost_ge S hpass)
    gcongr
    rw [ENNReal.ofReal_sub _ hα0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hα _
  calc ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * αh)
      ≤ ENNReal.ofReal (1 - α) * (N * ENNReal.ofReal (δ + ξ)) := by gcongr
    _ = ENNReal.ofReal (δ + ξ) * (N * ENNReal.ofReal (1 - α)) := by ring
    _ ≤ _ := by gcongr


/-- Translates of `γ d`-null sets are `γ d`-null (Gaussian shifts have the same null sets as `N(0, I)`:
`gShift_eq_pi`, `pi_gauss_ac` of `GaussEquiv`, transported by `map_pi_eq_stdGaussian`). -/
theorem xpAct_gauss_translate_null {d : ℕ} {A : Set (Sp d)} (hA : MeasurableSet A) (h0 : γ d A = 0)
    (v : Sp d) : γ d {x | x + v ∈ A} = 0 := by
  have hγ : γ d = (gNull (Fin d)).map (WithLp.toLp 2) := by
    rw [gNull, ProbabilityTheory.map_pi_eq_stdGaussian]
  have hmeas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Sp d) := by fun_prop
  have hB : MeasurableSet (WithLp.toLp 2 ⁻¹' A) := hmeas hA
  have hA' : MeasurableSet {x : Sp d | x + v ∈ A} := (measurable_add_const v) hA
  rw [hγ, Measure.map_apply hmeas hA']
  rw [hγ, Measure.map_apply hmeas hA] at h0
  have hS : gShift (WithLp.ofLp v) ≪ gNull (Fin d) := by
    rw [gShift_eq_pi]; exact pi_gauss_ac _ 0
  have h1 := hS h0
  rw [gShift, Measure.map_apply (by fun_prop) hB] at h1
  convert h1 using 2
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithLp.toLp_add, WithLp.toLp_ofLp]

/-- `xpAct_bound` (statement repaired 2026-12-23: hypothesis `hαh0 : 0 ≤ αh` added).

The originally frozen statement (without `hαh0`) is FALSE when `αh < 0` and `c > 0`: counterexample
`xpAct_bound_counterexample` below (`ι = Empty`, the empty search, `c = 1`, `π = α = δ = ξ = 0`, `αh = -100`:
left side `100`, right side `0`). No hypothesis on `α` is needed: for `α ≥ 0` this is `xpAct_bound_of_nonneg`; for
`α < 0` the alarm event is `γ`-null, hence so are its translates (`xpAct_gauss_translate_null`), the power is `0`,
`π ≤ 0` and the left side vanishes. -/
theorem xpAct_bound {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : Type*} [MeasurableSpace Λ]
    (S : XpActSearch d ι) (hpass : ∀ j, MeasurableSet (S.pass j)) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (E : ι → Set Λ) (hE : ∀ j, MeasurableSet (E j))
    {c ξ δ α αh π : ℝ} (hc : 0 ≤ c) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    (hmass : ∀ j ∈ S.uncond, μ (E j) ≤ ENNReal.ofReal δ)
    (hfoot : ∀ j ∈ S.uncond, ∀ l ∉ E j,
      γ d {x | x + s l ∈ S.pass j} ≤ ENNReal.ofReal c * γ d (S.pass j) + ENNReal.ofReal ξ)
    (hαh0 : 0 ≤ αh)
    (hαh : ∑ j ∈ S.uncond, γ d (S.pass j) ≤ ENNReal.ofReal αh)
    (hα : γ d S.alarmSet ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * αh) ≤
      ENNReal.ofReal (δ + ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  rcases le_or_gt 0 α with hα0 | hα0
  · exact xpAct_bound_of_nonneg S hpass μ s E hE hα0 hαh0 hc hξ hδ hmass hfoot hαh hα hπ
  -- `α < 0`: the alarm event is null, so is every translate, and the power vanishes
  have hA0 : γ d S.alarmSet = 0 := by
    rw [ENNReal.ofReal_of_nonpos hα0.le] at hα
    exact nonpos_iff_eq_zero.mp hα
  have hAm := xpAct_alarmSet_measurable S hpass
  have hnull : ∀ l, γ d {x | S.alarm (x + s l)} = 0 := fun l =>
    measure_mono_null (fun x hx => by
      obtain ⟨c', hc', hcp⟩ := S.alarm_witness _ hx
      exact ⟨c', hc', fun j hj => (hcp j hj).1⟩) (xpAct_gauss_translate_null hAm hA0 (s l))
  have hπ0 : π ≤ 0 := by
    simp only [hnull, lintegral_zero] at hπ
    exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hπ)
  have h0 : ENNReal.ofReal (π - c * αh) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (by nlinarith [mul_nonneg hc hαh0])
  rw [h0, mul_zero]
  exact zero_le

/-- The empty positive-activation search on `ι = Empty` (no tests, no alarm clause, empty run). -/
def xpActEmptySearch (d : ℕ) : XpActSearch d Empty where
  pass := fun _ => ∅
  act := fun _ => ⟨∅⟩
  alarmEv := ⟨∅⟩
  run := fun _ => []
  alarm := fun _ => False
  run_nodup := fun _ => List.nodup_nil
  witness := fun _ _ hk => absurd hk (by simp)
  alarm_witness := fun _ h => h.elim
  exhaustive := fun _ _ i _ => i.elim

/-- Machine-checked counterexample to the frozen `xpAct_bound`: for the empty search, `c = 1`, `π = α = δ = ξ = 0`
and `αh = -100` every hypothesis holds, but the left side is `100` and the right side `0`. -/
theorem xpAct_bound_counterexample :
    ¬ (∀ (S : XpActSearch 1 Empty) (μ : Measure Unit) [IsProbabilityMeasure μ] (s : Unit → Sp 1)
        (E : Empty → Set Unit) (c ξ δ α αh π : ℝ), 0 ≤ c → 0 ≤ ξ → 0 ≤ δ →
      (∀ j ∈ S.uncond, μ (E j) ≤ ENNReal.ofReal δ) →
      (∀ j ∈ S.uncond, ∀ l ∉ E j,
        γ 1 {x | x + s l ∈ S.pass j} ≤ ENNReal.ofReal c * γ 1 (S.pass j) + ENNReal.ofReal ξ) →
      (∑ j ∈ S.uncond, γ 1 (S.pass j) ≤ ENNReal.ofReal αh) →
      (γ 1 S.alarmSet ≤ ENNReal.ofReal α) →
      (ENNReal.ofReal π ≤ ∫⁻ l, γ 1 {x | S.alarm (x + s l)} ∂μ) →
      ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - c * αh) ≤
        ENNReal.ofReal (δ + ξ) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ 1)) := by
  intro h
  have := h (xpActEmptySearch 1) (Measure.dirac ()) (fun _ => 0) (fun _ => ∅) 1 0 0 0 (-100) 0
    (by norm_num) le_rfl le_rfl (fun j => j.elim) (fun j => j.elim)
    (by rw [Finset.eq_empty_of_isEmpty (xpActEmptySearch 1).uncond]; simp)
    (by simp [XpActSearch.alarmSet, xpActEmptySearch]) (by simp)
  norm_num at this

end GwExponent.Algebra
