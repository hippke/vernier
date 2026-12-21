-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Threshold-pruning tree search: false alarm, expected cost and detection guarantees

A threshold-pruning tree search has levels `0, 1, ..., K`. Level `k` has a finite template bank `bank k`, a statistic
`S k v ω` for every template `v` (a random variable on the sample space `Ω`), and a threshold `x k`. Every template of
level 0 is evaluated. A level-`k` template *survives* if it was evaluated and `x k ≤ S k v ω`. The children
`ch k p` of every surviving level-`k` template `p` are evaluated at level `k + 1`. The search raises an alarm if some
template of the final bank `bank K` survives. The cost is the number of evaluations: all of `bank 0`, then at each level
`k + 1` the union of the children of the level-`k` survivors (each evaluated template counted once).

Main results (no measurability is needed except for the expected cost):
* `false_alarm`: `μ (alarm K) ≤ Σ_{v ∈ bank K} μ {x K ≤ S K v}` (union bound over the final templates).
* `expected_cost`: `∫⁻ cost dμ ≤ |bank 0| + Σ_{k < K} Σ_{p ∈ bank k} |ch k p| μ {x k ≤ S k p}` (first moment per level).
* `detection`: for every chain `σ` (`σ k ∈ bank k`, `σ (k+1) ∈ ch k (σ k)`),
 `1 - Σ_{k ≤ K} μ {S k (σ k) < x k} ≤ μ (alarm K)` (union bound over the levels, any joint law).
* `nearest_chain`: overlapping child sets (`c` is a child of `p` whenever their cells meet) make the chain of the
 cells containing any fixed parameter point a child chain.
* `guarantees`: the three bounds with the numerical inputs (tail bounds, child counts, per-level miss bounds)
 as hypotheses.
* `population_detection`: the mixture over a finite source population, with truncated subtraction (clipping at 0).
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PruneTree

/-- The data of a threshold-pruning tree search on the sample space `Ω` with template type `V`. -/
structure Search (Ω V : Type*) where
  /-- template bank of level `k` -/
  bank : ℕ → Finset V
  /-- children (evaluated at level `k + 1`) of a level-`k` template -/
  ch : ℕ → V → Finset V
  /-- statistic of template `v` at level `k` -/
  S : ℕ → V → Ω → ℝ
  /-- threshold of level `k` -/
  x : ℕ → ℝ

variable {Ω V : Type*}

/-- `surv P k v ω`: template `v` is evaluated at level `k` and passes the level-`k` threshold. -/
def surv (P : Search Ω V) : ℕ → V → Ω → Prop
  | 0, v, ω => v ∈ P.bank 0 ∧ P.x 0 ≤ P.S 0 v ω
  | k + 1, v, ω => (∃ p ∈ P.bank k, surv P k p ω ∧ v ∈ P.ch k p) ∧ P.x (k + 1) ≤ P.S (k + 1) v ω

/-- The alarm event: some template of the final bank survives. -/
def alarm (P : Search Ω V) (K : ℕ) : Set Ω := {ω | ∃ v ∈ P.bank K, surv P K v ω}

open Classical in
/-- Number of evaluations: the whole level-0 bank, then the union of the children of the level-`k` survivors at
every level `k + 1 ≤ K`. -/
noncomputable def cost [DecidableEq V] (P : Search Ω V) (K : ℕ) (ω : Ω) : ℕ :=
  (P.bank 0).card + ∑ k ∈ range K, (((P.bank k).filter (fun p => surv P k p ω)).biUnion (P.ch k)).card

lemma surv_le (P : Search Ω V) {k : ℕ} {v : V} {ω : Ω} (h : surv P k v ω) : P.x k ≤ P.S k v ω := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2

/-! ## False alarm -/

theorem false_alarm [MeasurableSpace Ω] (P : Search Ω V) (μ : Measure Ω) (K : ℕ) :
    μ (alarm P K) ≤ ∑ v ∈ P.bank K, μ {ω | P.x K ≤ P.S K v ω} := by
  have hsub : alarm P K ⊆ ⋃ v ∈ P.bank K, {ω | P.x K ≤ P.S K v ω} := by
    intro ω hω
    obtain ⟨v, hv, hs⟩ := hω
    exact Set.mem_biUnion hv (surv_le P hs)
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

/-! ## Expected cost -/

lemma cost_le_nat [DecidableEq V] (P : Search Ω V) (K : ℕ) (ω : Ω) :
    cost P K ω ≤ (P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
      (if P.x k ≤ P.S k p ω then (P.ch k p).card else 0) := by
  classical
  unfold cost
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro k _
  refine (Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  by_cases hs : surv P k p ω
  · simp [hs, surv_le P hs]
  · simp [hs]

lemma cost_le_ennreal [DecidableEq V] (P : Search Ω V) (K : ℕ) (ω : Ω) :
    (cost P K ω : ℝ≥0∞) ≤ (P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
      ((P.ch k p).card : ℝ≥0∞) * ({ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω) := by
  have h := cost_le_nat P K ω
  have h' : (cost P K ω : ℝ≥0∞) ≤ (((P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
      (if P.x k ≤ P.S k p ω then (P.ch k p).card else 0) : ℕ) : ℝ≥0∞) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hx : P.x k ≤ P.S k p ω
  · simp [hx, Set.indicator]
  · simp [hx, Set.indicator]

theorem expected_cost [MeasurableSpace Ω] [DecidableEq V] (P : Search Ω V) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hS : ∀ k p, Measurable (P.S k p)) (K : ℕ) :
    ∫⁻ ω, (cost P K ω : ℝ≥0∞) ∂μ ≤ (P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
      ((P.ch k p).card : ℝ≥0∞) * μ {ω | P.x k ≤ P.S k p ω} := by
  have hset : ∀ k p, MeasurableSet {ω | P.x k ≤ P.S k p ω} := fun k p =>
    measurableSet_le measurable_const (hS k p)
  have hmeas : ∀ k p, Measurable (fun ω => ((P.ch k p).card : ℝ≥0∞) *
      ({ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω)) := fun k p =>
    (measurable_one.indicator (hset k p)).const_mul _
  calc ∫⁻ ω, (cost P K ω : ℝ≥0∞) ∂μ
      ≤ ∫⁻ ω, ((P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
          ((P.ch k p).card : ℝ≥0∞) * ({ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω)) ∂μ :=
        lintegral_mono (fun ω => cost_le_ennreal P K ω)
    _ = (P.bank 0).card + ∑ k ∈ range K, ∑ p ∈ P.bank k,
          ((P.ch k p).card : ℝ≥0∞) * μ {ω | P.x k ≤ P.S k p ω} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rw [lintegral_finsetSum _ (fun k _ => Finset.measurable_sum _ fun p _ => hmeas k p)]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [lintegral_finsetSum _ (fun p _ => hmeas k p)]
        apply Finset.sum_congr rfl
        intro p _
        rw [lintegral_const_mul _ ((measurable_one.indicator (hset k p))),
          lintegral_indicator_one (hset k p)]

/-! ## Detection along a child chain -/

/-- If every level of a child chain passes its threshold, the final template of the chain survives. -/
lemma chain_survives (P : Search Ω V) (σ : ℕ → V) (K : ℕ)
    (hbank : ∀ k ≤ K, σ k ∈ P.bank k) (hch : ∀ k < K, σ (k + 1) ∈ P.ch k (σ k)) (ω : Ω)
    (hpass : ∀ k ≤ K, P.x k ≤ P.S k (σ k) ω) : ∀ n ≤ K, surv P n (σ n) ω := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hbank 0 (Nat.zero_le _), hpass 0 (Nat.zero_le _)⟩
  | succ n ih =>
    intro hn
    exact ⟨⟨σ n, hbank n (by omega), ih (by omega), hch n (by omega)⟩, hpass (n + 1) hn⟩

theorem detection [MeasurableSpace Ω] (P : Search Ω V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → V) (K : ℕ) (hbank : ∀ k ≤ K, σ k ∈ P.bank k) (hch : ∀ k < K, σ (k + 1) ∈ P.ch k (σ k)) :
    1 - ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k) ω < P.x k} ≤ μ (alarm P K) := by
  have hsub : (Set.univ : Set Ω) ⊆ alarm P K ∪ ⋃ k ∈ range (K + 1), {ω | P.S k (σ k) ω < P.x k} := by
    intro ω _
    by_cases h : ∀ k ≤ K, P.x k ≤ P.S k (σ k) ω
    · exact Or.inl ⟨σ K, hbank K le_rfl, chain_survives P σ K hbank hch ω h K le_rfl⟩
    · push_neg at h
      obtain ⟨k, hk, hlt⟩ := h
      exact Or.inr (Set.mem_biUnion (Finset.mem_range.2 (by omega)) hlt)
  have h1 : (1 : ℝ≥0∞) ≤ μ (alarm P K) + ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k) ω < P.x k} := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ (alarm P K ∪ ⋃ k ∈ range (K + 1), {ω | P.S k (σ k) ω < P.x k}) := measure_mono hsub
      _ ≤ μ (alarm P K) + μ (⋃ k ∈ range (K + 1), {ω | P.S k (σ k) ω < P.x k}) := measure_union_le _ _
      _ ≤ μ (alarm P K) + ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k) ω < P.x k} :=
        add_le_add le_rfl (measure_biUnion_finset_le _ _)
  exact tsub_le_iff_right.2 h1

/-! ## Overlapping child sets contain the nearest-template chain -/

/-- If `c` is a child of `p` whenever the level-`(k+1)` cell of `c` meets the level-`k` cell of `p`, then the
templates whose cells contain a fixed point `θ` form a child chain. -/
theorem nearest_chain {Θ : Type*} (P : Search Ω V) (cell : ℕ → V → Set Θ)
    (hch : ∀ k p c, c ∈ P.bank (k + 1) → (cell (k + 1) c ∩ cell k p).Nonempty → c ∈ P.ch k p)
    (θ : Θ) (σ : ℕ → V) (hmem : ∀ k, σ k ∈ P.bank k) (hcell : ∀ k, θ ∈ cell k (σ k)) :
    ∀ k, σ (k + 1) ∈ P.ch k (σ k) :=
  fun k => hch k (σ k) (σ (k + 1)) (hmem (k + 1)) ⟨θ, hcell (k + 1), hcell k⟩

/-! ## The guarantees with numerical inputs as hypotheses -/

theorem guarantees [MeasurableSpace Ω] [DecidableEq V] (P : Search Ω V) (μ0 μ1 : Measure Ω)
    [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1] (hS : ∀ k p, Measurable (P.S k p)) (K : ℕ)
    (s m δ : ℕ → ℝ≥0∞)
    (hs : ∀ k ≤ K, ∀ p ∈ P.bank k, μ0 {ω | P.x k ≤ P.S k p ω} ≤ s k)
    (hm : ∀ k < K, ∀ p ∈ P.bank k, ((P.ch k p).card : ℝ≥0∞) ≤ m k)
    (σ : ℕ → V) (hbank : ∀ k ≤ K, σ k ∈ P.bank k) (hch : ∀ k < K, σ (k + 1) ∈ P.ch k (σ k))
    (hδ : ∀ k ≤ K, μ1 {ω | P.S k (σ k) ω < P.x k} ≤ δ k) :
    μ0 (alarm P K) ≤ (P.bank K).card * s K ∧
    ∫⁻ ω, (cost P K ω : ℝ≥0∞) ∂μ0 ≤ (P.bank 0).card + ∑ k ∈ range K, (P.bank k).card * (m k * s k) ∧
    1 - ∑ k ∈ range (K + 1), δ k ≤ μ1 (alarm P K) := by
  refine ⟨?_, ?_, ?_⟩
  · calc μ0 (alarm P K) ≤ ∑ v ∈ P.bank K, μ0 {ω | P.x K ≤ P.S K v ω} := false_alarm P μ0 K
      _ ≤ ∑ v ∈ P.bank K, s K := Finset.sum_le_sum fun v hv => hs K le_rfl v hv
      _ = (P.bank K).card * s K := by rw [Finset.sum_const, nsmul_eq_mul]
  · refine (expected_cost P μ0 hS K).trans ?_
    gcongr with k hk
    calc ∑ p ∈ P.bank k, ((P.ch k p).card : ℝ≥0∞) * μ0 {ω | P.x k ≤ P.S k p ω}
        ≤ ∑ p ∈ P.bank k, m k * s k := Finset.sum_le_sum fun p hp =>
          mul_le_mul' (hm k (Finset.mem_range.1 hk) p hp) (hs k (Finset.mem_range.1 hk).le p hp)
      _ = (P.bank k).card * (m k * s k) := by rw [Finset.sum_const, nsmul_eq_mul]
  · calc 1 - ∑ k ∈ range (K + 1), δ k ≤ 1 - ∑ k ∈ range (K + 1), μ1 {ω | P.S k (σ k) ω < P.x k} :=
          tsub_le_tsub_left (Finset.sum_le_sum fun k hk =>
            hδ k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) _
      _ ≤ μ1 (alarm P K) := detection P μ1 σ K hbank hch

/-! ## Population: a finite mixture of sources -/

/-- Population detection: if source `i` (weight `w i`) is detected with probability at least `1 - Σ_k δ k i`
(truncated at 0, as `ℝ≥0∞` subtraction does), the population-averaged detection probability is at least the
weighted average of the clipped bounds. -/
theorem population_detection {ι : Type*} (I : Finset ι) (w : ι → ℝ≥0∞) (pdet : ι → ℝ≥0∞)
    (δ : ℕ → ι → ℝ≥0∞) (K : ℕ) (h : ∀ i ∈ I, 1 - ∑ k ∈ range (K + 1), δ k i ≤ pdet i) :
    ∑ i ∈ I, w i * (1 - ∑ k ∈ range (K + 1), δ k i) ≤ ∑ i ∈ I, w i * pdet i :=
  Finset.sum_le_sum fun i hi => mul_le_mul' le_rfl (h i hi)

end PruneTree
