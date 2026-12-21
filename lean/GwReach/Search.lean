-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import PruneTree.Random

/-!
# The logical core of a multistage design — search, size, detection, cost

The search is `PruneTree.RSearch` (`PruneTree/Random.lean`): stages `0, …, K`, banks
`bank k ω` and child sets `ch k ω p` that may depend on the outcome `ω` (internal random shifts), statistics
`S k v ω`, thresholds `x k`. A stage-`k` template survives (`rsurv`) if it was evaluated, lies in the stage-`k` bank and
passes `x k ≤ S k v ω`; the children of the survivors are evaluated at stage `k + 1`; the search declares
(`ralarm`) if some template of the FINAL bank survives (an evaluated child outside the final bank never declares).

Here, on the sample space `U × N` (internal randomness `u`, data `n`):
* `fa_section`, `size_every_shift`, `size_joint`: for every value of the shifts, `P0(declare | u) ≤ Σ_{v ∈ B u}
 P0(x_K ≤ S_K v)` over any finite set `B u` containing the final bank (union bound: any dependence between the
 statistics, any pruning before the last stage); hence `≤ N_K q_K`, also after averaging over the shifts.
* `detection_prod`: lineage (the source's rule chain is a child chain for every outcome) gives
 `power ≥ 1 - Σ_{k ≤ K} P(miss at stage k)`, the probabilities under the joint law of shifts and data.
* `evalSet`, `survSet`, `opCost`: the evaluated statistics, the spawning survivors and the operation count
 `c0 + Σ_k (a_k #eval_k + b_k #surv_k)` with unit prices `a_k` (per evaluated statistic) and `b_k` (per survivor);
 `expected_opCost`: `E[cost] = c0 + Σ_k (a_k E #eval_k + b_k E #surv_k)` (linearity);
 `exp_surv_le_tail`, `exp_eval_succ_le`, `exp_eval_succ_le_indep`: per-stage first-moment bounds
 (`E #surv_k ≤ N_k q_k`, `E #surv_k ≤ E #eval_k`, `E #eval_{k+1} ≤ m_k E #surv_k`, or with random child counts that
 are independent of the parent's pass event `E #eval_{k+1} ≤ Σ_p P(pass_p) E #ch_p`).
-/

open MeasureTheory Finset PruneTree
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace GwReach

variable {Ω V : Type*}

/-! ## Evaluated statistics and survivors -/

open Classical in
/-- The templates whose statistic is evaluated at stage `k`: the whole stage-0 bank, then the children of the
stage-`k` survivors (`survSet`). -/
noncomputable def evalSet (P : RSearch Ω V) : ℕ → Ω → Finset V
  | 0, ω => P.bank 0 ω
  | k + 1, ω => ((evalSet P k ω).filter (fun p => p ∈ P.bank k ω ∧ P.x k ≤ P.S k p ω)).biUnion (P.ch k ω)

open Classical in
/-- The stage-`k` survivors: evaluated, in the stage-`k` bank, and passing the threshold. -/
noncomputable def survSet (P : RSearch Ω V) (k : ℕ) (ω : Ω) : Finset V :=
  (evalSet P k ω).filter (fun p => p ∈ P.bank k ω ∧ P.x k ≤ P.S k p ω)

lemma evalSet_zero (P : RSearch Ω V) (ω : Ω) : evalSet P 0 ω = P.bank 0 ω := rfl

open Classical in
lemma evalSet_succ (P : RSearch Ω V) (k : ℕ) (ω : Ω) :
    evalSet P (k + 1) ω = (survSet P k ω).biUnion (P.ch k ω) := rfl

lemma mem_survSet (P : RSearch Ω V) {k : ℕ} {ω : Ω} {v : V} :
    v ∈ survSet P k ω ↔ v ∈ evalSet P k ω ∧ v ∈ P.bank k ω ∧ P.x k ≤ P.S k v ω := by
  classical
  unfold survSet
  rw [Finset.mem_filter]

/-- `rsurv` (the survival predicate of `PruneTree.RSearch`) is "evaluated and passing". -/
theorem rsurv_iff (P : RSearch Ω V) (ω : Ω) :
    ∀ k v, rsurv P k v ω ↔ v ∈ evalSet P k ω ∧ P.x k ≤ P.S k v ω := by
  classical
  intro k
  induction k with
  | zero =>
    intro v
    show (v ∈ P.bank 0 ω ∧ P.x 0 ≤ P.S 0 v ω) ↔ v ∈ P.bank 0 ω ∧ P.x 0 ≤ P.S 0 v ω
    exact Iff.rfl
  | succ k ih =>
    intro v
    show ((∃ p ∈ P.bank k ω, rsurv P k p ω ∧ v ∈ P.ch k ω p) ∧ P.x (k + 1) ≤ P.S (k + 1) v ω) ↔
      v ∈ evalSet P (k + 1) ω ∧ P.x (k + 1) ≤ P.S (k + 1) v ω
    rw [evalSet_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨p, hpb, hps, hv⟩, hx⟩
      exact ⟨⟨p, (mem_survSet P).2 ⟨((ih p).1 hps).1, hpb, ((ih p).1 hps).2⟩, hv⟩, hx⟩
    · rintro ⟨⟨p, hp, hv⟩, hx⟩
      obtain ⟨hpe, hpb, hpx⟩ := (mem_survSet P).1 hp
      exact ⟨⟨p, hpb, (ih p).2 ⟨hpe, hpx⟩, hv⟩, hx⟩

/-- The search declares iff the final stage has a survivor. -/
theorem mem_ralarm_iff (P : RSearch Ω V) (K : ℕ) (ω : Ω) :
    ω ∈ ralarm P K ↔ (survSet P K ω).Nonempty := by
  constructor
  · rintro ⟨v, hv, hs⟩
    exact ⟨v, (mem_survSet P).2 ⟨((rsurv_iff P ω K v).1 hs).1, hv, ((rsurv_iff P ω K v).1 hs).2⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨he, hb, hx⟩ := (mem_survSet P).1 hv
    exact ⟨v, hb, (rsurv_iff P ω K v).2 ⟨he, hx⟩⟩

/-! ## (1) Size: union bound over the final bank, for every value of the shifts -/

section Size

variable {U N : Type*} [MeasurableSpace N]

/-- For a fixed shift value `u`, the false alarm is at most the sum of the final-stage tail probabilities over any
finite set `B` that contains the final bank (whatever the data). Any dependence between the statistics. -/
theorem fa_section (P : RSearch (U × N) V) (μ0 : Measure N) (K : ℕ) (u : U) (B : Finset V)
    (hB : ∀ n, P.bank K (u, n) ⊆ B) :
    μ0 {n | (u, n) ∈ ralarm P K} ≤ ∑ v ∈ B, μ0 {n | P.x K ≤ P.S K v (u, n)} := by
  have hsub : {n | (u, n) ∈ ralarm P K} ⊆ ⋃ v ∈ B, {n | P.x K ≤ P.S K v (u, n)} := by
    rintro n ⟨v, hv, hs⟩
    exact Set.mem_biUnion (hB n hv) (rsurv_le P hs)
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

/-- Size for every shift value: `|B u| ≤ NK`, every tail `≤ q`, `NK q ≤ α` give `P0(declare | u) ≤ α`. -/
theorem size_every_shift (P : RSearch (U × N) V) (μ0 : Measure N) (K : ℕ) (B : U → Finset V)
    (hB : ∀ u n, P.bank K (u, n) ⊆ B u) (NK q α : ℝ≥0∞) (hN : ∀ u, ((B u).card : ℝ≥0∞) ≤ NK)
    (hq : ∀ u, ∀ v ∈ B u, μ0 {n | P.x K ≤ P.S K v (u, n)} ≤ q) (hα : NK * q ≤ α) (u : U) :
    μ0 {n | (u, n) ∈ ralarm P K} ≤ α := by
  calc μ0 {n | (u, n) ∈ ralarm P K} ≤ ∑ v ∈ B u, μ0 {n | P.x K ≤ P.S K v (u, n)} :=
        fa_section P μ0 K u (B u) (hB u)
    _ ≤ ∑ v ∈ B u, q := Finset.sum_le_sum fun v hv => hq u v hv
    _ = (B u).card * q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ NK * q := by gcongr; exact hN u
    _ ≤ α := hα

/-- Averaging over the internal randomness: if the size is `≤ α` for every shift value, it is `≤ α` under the
joint law of shifts and data. -/
theorem size_joint [MeasurableSpace U] (P : RSearch (U × N) V) (ν : Measure U) [IsProbabilityMeasure ν]
    (μ0 : Measure N) [SFinite μ0] (K : ℕ) (hA : MeasurableSet (ralarm P K)) (α : ℝ≥0∞)
    (h : ∀ u, μ0 {n | (u, n) ∈ ralarm P K} ≤ α) : (ν.prod μ0) (ralarm P K) ≤ α := by
  rw [Measure.prod_apply hA]
  calc ∫⁻ u, μ0 (Prod.mk u ⁻¹' ralarm P K) ∂ν ≤ ∫⁻ _u, α ∂ν := lintegral_mono fun u => h u
    _ = α := by rw [lintegral_const, measure_univ, mul_one]

end Size

/-! ## (2) Detection along the rule chain (lineage) -/

section Detection

variable {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]

/-- Lineage: if, for every outcome, the source's rule chain `σ k u` (it depends on the shifts only) is a child
chain of the banks, the detection probability under the joint law of shifts and data is at least one minus the sum
of the per-stage miss probabilities of the rule templates. -/
theorem detection_prod (P : RSearch (U × N) V) (ν : Measure U) [IsProbabilityMeasure ν] (Pθ : Measure N)
    [IsProbabilityMeasure Pθ] (σ : ℕ → U → V) (K : ℕ)
    (hc : ∀ u n, IsRChain P (fun k ω => σ k ω.1) K (u, n)) :
    1 - ∑ k ∈ range (K + 1), (ν.prod Pθ) {ω | P.S k (σ k ω.1) ω < P.x k} ≤ (ν.prod Pθ) (ralarm P K) :=
  r_detection P (ν.prod Pθ) (fun k ω => σ k ω.1) K (fun ω => hc ω.1 ω.2)

/-- The stage-`k` miss probability under the joint law is the average over the shifts of the miss probability
given the shifts (Tonelli). -/
theorem miss_eq_avg (P : RSearch (U × N) V) (ν : Measure U) (Pθ : Measure N) [SFinite Pθ] (σ : ℕ → U → V)
    (k : ℕ) (hm : MeasurableSet {ω : U × N | P.S k (σ k ω.1) ω < P.x k}) :
    (ν.prod Pθ) {ω | P.S k (σ k ω.1) ω < P.x k} = ∫⁻ u, Pθ {n | P.S k (σ k u) (u, n) < P.x k} ∂ν := by
  rw [Measure.prod_apply hm]
  rfl

end Detection

/-! ## (4) Operation count and its expectation -/

section Cost

/-- Operations of one run: a deterministic part `c0` (data read, spectra, tables, offsets), `a k` per evaluated
stage-`k` statistic and `b k` per stage-`k` survivor (per-parent work such as child enumeration or a per-parent
FFT), stages `0 … K`. -/
noncomputable def opCost (P : RSearch Ω V) (K : ℕ) (c0 : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  c0 + ∑ k ∈ range (K + 1), (a k * (evalSet P k ω).card + b k * (survSet P k ω).card)

variable [MeasurableSpace Ω]

/-- Linearity: the expected cost is `c0 + Σ_k (a_k E #eval_k + b_k E #surv_k)`. -/
theorem expected_opCost (P : RSearch Ω V) (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℕ) (c0 : ℝ≥0∞)
    (a b : ℕ → ℝ≥0∞) (hE : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hS : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    ∫⁻ ω, opCost P K c0 a b ω ∂μ = c0 + ∑ k ∈ range (K + 1),
      (a k * ∫⁻ ω, ((evalSet P k ω).card : ℝ≥0∞) ∂μ + b k * ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ) := by
  unfold opCost
  have hm : ∀ k, Measurable fun ω => a k * ((evalSet P k ω).card : ℝ≥0∞) + b k * (survSet P k ω).card :=
    fun k => ((hE k).const_mul _).add ((hS k).const_mul _)
  rw [lintegral_add_left (measurable_const : Measurable fun _ : Ω => c0), lintegral_const, measure_univ,
    mul_one, lintegral_finsetSum _ fun k _ => hm k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_add_left ((hE k).const_mul _), lintegral_const_mul _ (hE k), lintegral_const_mul _ (hS k)]

lemma card_surv_le_eval (P : RSearch Ω V) (k : ℕ) (ω : Ω) : (survSet P k ω).card ≤ (evalSet P k ω).card := by
  classical
  unfold survSet
  exact Finset.card_filter_le _ _

/-- `E #surv_k ≤ E #eval_k`. -/
theorem exp_surv_le_eval (P : RSearch Ω V) (μ : Measure Ω) (k : ℕ) :
    ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ ≤ ∫⁻ ω, ((evalSet P k ω).card : ℝ≥0∞) ∂μ :=
  lintegral_mono fun ω => by exact_mod_cast card_surv_le_eval P k ω

lemma card_eval_succ_le (P : RSearch Ω V) (k : ℕ) (ω : Ω) :
    (evalSet P (k + 1) ω).card ≤ ∑ p ∈ survSet P k ω, (P.ch k ω p).card := by
  classical
  rw [evalSet_succ]
  exact Finset.card_biUnion_le

/-- Deterministic child bound: `#ch ≤ m` for every bank template gives `#eval_{k+1} ≤ m #surv_k`. -/
lemma card_eval_succ_le_mul (P : RSearch Ω V) (k : ℕ) (ω : Ω) (m : ℕ)
    (hm : ∀ p ∈ P.bank k ω, (P.ch k ω p).card ≤ m) :
    (evalSet P (k + 1) ω).card ≤ m * (survSet P k ω).card := by
  refine (card_eval_succ_le P k ω).trans ?_
  calc ∑ p ∈ survSet P k ω, (P.ch k ω p).card ≤ ∑ _p ∈ survSet P k ω, m :=
        Finset.sum_le_sum fun p hp => hm p ((mem_survSet P).1 hp).2.1
    _ = m * (survSet P k ω).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `E #eval_{k+1} ≤ m_k E #surv_k` under a deterministic child bound `m_k`. -/
theorem exp_eval_succ_le (P : RSearch Ω V) (μ : Measure Ω) (k : ℕ) (m : ℕ)
    (hm : ∀ ω, ∀ p ∈ P.bank k ω, (P.ch k ω p).card ≤ m)
    (hS : Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    ∫⁻ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ∂μ ≤ m * ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ := by
  rw [← lintegral_const_mul _ hS]
  exact lintegral_mono fun ω => by exact_mod_cast card_eval_succ_le_mul P k ω m (hm ω)

open Classical in
/-- Pointwise: the survivors are among the passing templates of any finite superset `B` of the bank. -/
lemma card_surv_le_pass (P : RSearch Ω V) (k : ℕ) (ω : Ω) (B : Finset V) (hB : P.bank k ω ⊆ B) :
    ((survSet P k ω).card : ℝ≥0∞) ≤ ∑ p ∈ B, {ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω := by
  have h1 : survSet P k ω ⊆ B.filter (fun p => P.x k ≤ P.S k p ω) := by
    intro p hp
    obtain ⟨_, hb, hx⟩ := (mem_survSet P).1 hp
    exact Finset.mem_filter.2 ⟨hB hb, hx⟩
  have h2 : ((B.filter (fun p => P.x k ≤ P.S k p ω)).card : ℝ≥0∞) =
      ∑ p ∈ B, {ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hx : P.x k ≤ P.S k p ω
    · simp [hx, Set.indicator]
    · simp [hx, Set.indicator]
  rw [← h2]
  exact_mod_cast Finset.card_le_card h1

/-- First moment with a fixed bank superset: `E #surv_k ≤ Σ_{p ∈ B} P(x_k ≤ S_k p)`. -/
theorem exp_surv_le_sum (P : RSearch Ω V) (μ : Measure Ω) (k : ℕ) (B : Finset V)
    (hB : ∀ ω, P.bank k ω ⊆ B) (hSm : ∀ p, Measurable (P.S k p)) :
    ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ ≤ ∑ p ∈ B, μ {ω | P.x k ≤ P.S k p ω} := by
  have hset : ∀ p, MeasurableSet {ω | P.x k ≤ P.S k p ω} := fun p =>
    measurableSet_le measurable_const (hSm p)
  calc ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ
      ≤ ∫⁻ ω, ∑ p ∈ B, {ω' | P.x k ≤ P.S k p ω'}.indicator 1 ω ∂μ :=
        lintegral_mono fun ω => card_surv_le_pass P k ω B (hB ω)
    _ = ∑ p ∈ B, μ {ω | P.x k ≤ P.S k p ω} := by
        rw [lintegral_finsetSum _ fun p _ => measurable_one.indicator (hset p)]
        exact Finset.sum_congr rfl fun p _ => lintegral_indicator_one (hset p)

open Classical in
/-- Random child counts: `E #eval_{k+1} ≤ Σ_{p ∈ B} E[1{p passes} #ch_p]`, and if the pass event of `p` and its
child count are independent (e.g. the child count is fixed by the next stage's independent shift),
`E #eval_{k+1} ≤ Σ_{p ∈ B} P(p passes) E #ch_p`. -/
theorem exp_eval_succ_le_indep (P : RSearch Ω V) (μ : Measure Ω) (k : ℕ) (B : Finset V)
    (hB : ∀ ω, P.bank k ω ⊆ B) (hSm : ∀ p, Measurable (P.S k p))
    (hch : ∀ p ∈ B, Measurable fun ω => ((P.ch k ω p).card : ℝ≥0∞))
    (hind : ∀ p ∈ B, ProbabilityTheory.IndepFun ({ω | P.x k ≤ P.S k p ω}.indicator (1 : Ω → ℝ≥0∞))
      (fun ω => ((P.ch k ω p).card : ℝ≥0∞)) μ) :
    ∫⁻ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ∂μ ≤
      ∑ p ∈ B, μ {ω | P.x k ≤ P.S k p ω} * ∫⁻ ω, ((P.ch k ω p).card : ℝ≥0∞) ∂μ := by
  have hset : ∀ p, MeasurableSet {ω | P.x k ≤ P.S k p ω} := fun p =>
    measurableSet_le measurable_const (hSm p)
  have hpt : ∀ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ≤
      ∑ p ∈ B, {ω' | P.x k ≤ P.S k p ω'}.indicator (1 : Ω → ℝ≥0∞) ω * ((P.ch k ω p).card : ℝ≥0∞) := by
    intro ω
    have h1 : ((evalSet P (k + 1) ω).card : ℝ≥0∞) ≤ ∑ p ∈ survSet P k ω, ((P.ch k ω p).card : ℝ≥0∞) := by
      exact_mod_cast card_eval_succ_le P k ω
    refine h1.trans ?_
    have hsub : survSet P k ω ⊆ B := fun p hp => hB ω ((mem_survSet P).1 hp).2.1
    calc ∑ p ∈ survSet P k ω, ((P.ch k ω p).card : ℝ≥0∞)
        = ∑ p ∈ survSet P k ω, {ω' | P.x k ≤ P.S k p ω'}.indicator (1 : Ω → ℝ≥0∞) ω *
            ((P.ch k ω p).card : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hx : P.x k ≤ P.S k p ω := ((mem_survSet P).1 hp).2.2
          simp [Set.indicator, hx]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  calc ∫⁻ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ∂μ
      ≤ ∫⁻ ω, ∑ p ∈ B, {ω' | P.x k ≤ P.S k p ω'}.indicator (1 : Ω → ℝ≥0∞) ω *
          ((P.ch k ω p).card : ℝ≥0∞) ∂μ := lintegral_mono hpt
    _ = ∑ p ∈ B, ∫⁻ ω, {ω' | P.x k ≤ P.S k p ω'}.indicator (1 : Ω → ℝ≥0∞) ω *
          ((P.ch k ω p).card : ℝ≥0∞) ∂μ :=
        lintegral_finsetSum _ fun p hp => (measurable_one.indicator (hset p)).mul (hch p hp)
    _ = ∑ p ∈ B, μ {ω | P.x k ≤ P.S k p ω} * ∫⁻ ω, ((P.ch k ω p).card : ℝ≥0∞) ∂μ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← lintegral_indicator_one (hset p)]
        exact ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (measurable_one.indicator (hset p)) (hch p hp) (hind p hp)

end Cost

end GwReach
