-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcUnionChains

/-!
# Part Lc: the null probability of the ladder's alarm event (package `LcFalseAlarm`)

The search theorem needs a bound `γ(alarm event) ≤ α` for the enlarged alarm event `L.lcAlarmEv`. This package gives
the bound by the quantities of Vernier's pre-run certificate: the union bound over the final bank, the early-alarm
tests, and for every capped stage the Markov term `E₀ #{templates with a passing full chain} / (c + 1)` (Vernier's
`twins_select.py`: `P₀(#surv > cap) ≤ E₀ #surv / cap`).

Statements:
* `lc_pass_measurable`: `{x | g.Pass u x}` is measurable for every gate.
* `lc_chainSet_measurable`: `L.lcChainSet k v` is measurable.
* `lc_markov_count`: for measurable `A v` (`v ∈ s`) and `c : ℕ`,
  `γ {x | c + 1 ≤ #{v ∈ s | x ∈ A v}} ≤ (∑_{v ∈ s} γ (A v)) / (c + 1)`.
* `lc_alarmEv_le`: `γ (L.lcAlarmEvSet) ≤ ∑_{v ∈ bank K} γ{gate K v passes}
   + ∑_{k ≤ K} ∑_{v ∈ bank k} [egate k v = some g] γ{g passes}
   + ∑_{k ≤ K} [cap k = some c] (∑_{v ∈ bank k} γ(L.lcChainSet k v)) / (c + 1)`.

Proof plans.
* `lc_pass_measurable`: `{x | g.b - u ≤ g.score x}` with `g.score` continuous (`qf` is a finite sum of products of
  coordinates: `continuous_finset_sum`, `Continuous.mul`, `EuclideanSpace.proj`/`PiLp.continuous_apply`), so the set is
  closed (`isClosed_le continuous_const`), hence measurable (`IsClosed.measurableSet`).
* `lc_chainSet_measurable`: finite union over `cl ∈ lcFull k v` of finite intersections
  (`Finset.measurableSet_biUnion`, `Finset.measurableSet_biInter`, `lc_pass_measurable`); rewrite the set first
  (`Set.ext`, `Set.mem_iUnion₂`, `Set.mem_iInter₂`).
* `lc_markov_count`: put `f x := ∑_{v ∈ s} (A v).indicator 1 x` (`ℝ≥0∞`); `#{v ∈ s | x ∈ A v} = f x`
  (`Finset.card_filter`, `Set.indicator_apply`, `Nat.cast_sum`); `meas_ge_le_lintegral_div` (or
  `mul_meas_ge_le_lintegral₀`) with `ε = c + 1 ≠ 0, ≠ ⊤`; `lintegral_finset_sum`, `lintegral_indicator_one`.
* `lc_alarmEv_le`: `L.lcAlarmEvSet ⊆ (⋃_{v ∈ bank K} pass K v) ∪ (⋃_{k,v,g} egate pass) ∪
  (⋃_{k ≤ K, cap k = some c} {x | c + 1 ≤ #{v ∈ bank k | x ∈ lcChainSet k v}})`:
  a final full chain contains `lcGi K v false` (`lc_bank_false` with `K ≤ K`); an early chain contains
  `lcGi k v true` (`lc_bank_true`, `Option.isSome_iff_exists`); an overflow clause is `C.biUnion f` with
  `#C = c + 1`, `f v ∈ lcFull k v` (`lc_unionChains_mem`), so every `v ∈ C` has a passing full chain and
  `C ⊆ {v ∈ bank k | x ∈ lcChainSet k v}` (`Finset.card_le_card`). Then `measure_mono`, `measure_union_le`,
  `measure_biUnion_finset_le`, and `lc_markov_count`.
-/

open MeasureTheory GwExponent
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_pass_measurable {d : ℕ} (g : Gate d) (u : ℝ) : MeasurableSet {x : Sp d | g.Pass u x} := by
  have hc : Continuous (fun x : Sp d => g.score x) := by
    unfold Gate.score qf
    fun_prop
  have : {x : Sp d | g.Pass u x} = {x : Sp d | g.b - u ≤ g.score x} := rfl
  rw [this]
  exact (isClosed_le continuous_const hc).measurableSet

open Classical in
theorem lc_markov_count {d : ℕ} {V : Type} [DecidableEq V] (s : Finset V) (A : V → Set (Sp d))
    (hA : ∀ v ∈ s, MeasurableSet (A v)) (c : ℕ) :
    γ d {x | c + 1 ≤ (s.filter (fun v => x ∈ A v)).card} ≤ (∑ v ∈ s, γ d (A v)) / ((c : ℝ≥0∞) + 1) := by
  set f : Sp d → ℝ≥0∞ := fun x => ∑ v ∈ s, (A v).indicator 1 x with hf
  have hfm : Measurable f := Finset.measurable_sum _ (fun v hv => measurable_one.indicator (hA v hv))
  have hcard : ∀ x, ((s.filter (fun v => x ∈ A v)).card : ℝ≥0∞) = f x := by
    intro x
    simp only [hf, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : x ∈ A v <;> simp [h]
  have hset : {x | c + 1 ≤ (s.filter (fun v => x ∈ A v)).card} ⊆ {x | ((c : ℝ≥0∞) + 1) ≤ f x} := by
    intro x hx
    have : ((c + 1 : ℕ) : ℝ≥0∞) ≤ ((s.filter (fun v => x ∈ A v)).card : ℝ≥0∞) := by exact_mod_cast hx
    rw [hcard] at this
    simpa using this
  refine (measure_mono hset).trans ?_
  refine (meas_ge_le_lintegral_div hfm.aemeasurable (by simp) (by simp)).trans ?_
  gcongr
  rw [hf, lintegral_finsetSum _ (fun v hv => measurable_one.indicator (hA v hv))]
  refine Finset.sum_le_sum (fun v hv => le_of_eq ?_)
  rw [lintegral_indicator_one (hA v hv)]

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_chainSet_measurable (k : ℕ) (v : V) : MeasurableSet (L.lcChainSet k v) := by
  have : L.lcChainSet k v = ⋃ cl ∈ L.lcFull k v, ⋂ i ∈ cl, {x : Sp d | (L.lcBank i).Pass 0 x} := by
    ext x
    simp [lcChainSet]
  rw [this]
  exact Finset.measurableSet_biUnion _ (fun cl _ =>
    Finset.measurableSet_biInter _ (fun i _ => lc_pass_measurable _ _))

theorem lc_alarmEv_le :
    γ d L.lcAlarmEvSet ≤
      ∑ v ∈ L.bank K, γ d {x | (L.gate K v).Pass 0 x} +
      ∑ k ∈ Finset.range (K + 1), ∑ v ∈ L.bank k, (L.egate k v).elim 0 (fun g => γ d {x | g.Pass 0 x}) +
      ∑ k ∈ Finset.range (K + 1),
        (L.cap k).elim 0 (fun c => (∑ v ∈ L.bank k, γ d (L.lcChainSet k v)) / ((c : ℝ≥0∞) + 1)) := by
  classical
  -- the three families of sets
  let E : ℕ → V → Set (Sp d) := fun k v => (L.egate k v).elim ∅ (fun g => {x | g.Pass 0 x})
  let T : ℕ → Set (Sp d) := fun k => (L.cap k).elim ∅
    (fun c => {x | c + 1 ≤ ((L.bank k).filter (fun v => x ∈ L.lcChainSet k v)).card})
  have hsub : L.lcAlarmEvSet ⊆ (⋃ v ∈ L.bank K, {x | (L.gate K v).Pass 0 x}) ∪
      (⋃ k ∈ Finset.range (K + 1), ⋃ v ∈ L.bank k, E k v) ∪ (⋃ k ∈ Finset.range (K + 1), T k) := by
    intro x hx
    obtain ⟨cl, hcl, hpass⟩ := hx
    simp only [lcAlarmEv, Finset.mem_union, Finset.mem_biUnion] at hcl
    rcases hcl with (⟨v, hv, hcl⟩ | ⟨k, hk, v, hv, hcl⟩) | ⟨k, hk, hcl⟩
    · refine Or.inl (Or.inl ?_)
      simp only [Set.mem_iUnion]
      refine ⟨v, hv, ?_⟩
      have hmem : lcGi K v false ∈ cl := by
        simp only [lcFull, Finset.mem_image] at hcl
        obtain ⟨a, _, rfl⟩ := hcl
        exact Finset.mem_insert_self _ _
      have := hpass _ hmem
      rwa [L.lc_bank_false (le_refl K)] at this
    · refine Or.inl (Or.inr ?_)
      simp only [Set.mem_iUnion]
      refine ⟨k, hk, v, hv, ?_⟩
      have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [lcEFull] at hcl
      split_ifs at hcl with hs
      swap
      · exact absurd hcl (Finset.notMem_empty _)
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
      simp only [Finset.mem_image] at hcl
      obtain ⟨a, _, rfl⟩ := hcl
      have := hpass (lcGi k v true) (Finset.mem_insert_self _ _)
      rw [L.lc_bank_true hk' hg] at this
      simp only [E, hg, Option.elim]
      exact this
    · refine Or.inr ?_
      simp only [Set.mem_iUnion]
      refine ⟨k, hk, ?_⟩
      simp only [lcDeclCl] at hcl
      rcases hc : L.cap k with _ | c
      · rw [hc] at hcl
        simp at hcl
      · rw [hc] at hcl
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard] at hcl
        obtain ⟨C, ⟨⟨hCsub, hCcard⟩, _⟩, hcl⟩ := hcl
        obtain ⟨f, hf, rfl⟩ := L.lc_unionChains_mem k C hcl
        simp only [T, hc, Option.elim, Set.mem_ofPred_eq]
        have : C ⊆ (L.bank k).filter (fun v => x ∈ L.lcChainSet k v) := by
          intro v hv
          rw [Finset.mem_filter]
          refine ⟨hCsub hv, f v, hf v hv, fun i hi => hpass i ?_⟩
          exact Finset.mem_biUnion.mpr ⟨v, hv, hi⟩
        calc c + 1 = C.card := hCcard.symm
          _ ≤ _ := Finset.card_le_card this
  have hE : ∀ k v, γ d (E k v) = (L.egate k v).elim 0 (fun g => γ d {x | g.Pass 0 x}) := by
    intro k v
    rcases h : L.egate k v with _ | g <;> simp [E, h]
  have hT : ∀ k, γ d (T k) ≤ (L.cap k).elim 0
      (fun c => (∑ v ∈ L.bank k, γ d (L.lcChainSet k v)) / ((c : ℝ≥0∞) + 1)) := by
    intro k
    rcases h : L.cap k with _ | c
    · simp [T, h]
    · simp only [T, h, Option.elim]
      exact lc_markov_count _ _ (fun v _ => L.lc_chainSet_measurable k v) c
  calc γ d L.lcAlarmEvSet ≤ γ d ((⋃ v ∈ L.bank K, {x | (L.gate K v).Pass 0 x}) ∪
      (⋃ k ∈ Finset.range (K + 1), ⋃ v ∈ L.bank k, E k v) ∪ (⋃ k ∈ Finset.range (K + 1), T k)) :=
        measure_mono hsub
    _ ≤ (γ d (⋃ v ∈ L.bank K, {x | (L.gate K v).Pass 0 x}) +
      γ d (⋃ k ∈ Finset.range (K + 1), ⋃ v ∈ L.bank k, E k v)) + γ d (⋃ k ∈ Finset.range (K + 1), T k) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ _ := by
      gcongr with k hk
      · exact measure_biUnion_finset_le _ _
      · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
        refine (measure_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun v _ => hE k v)))
      · exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (fun k _ => hT k))

end Ladder

end GwPaper.Lc
