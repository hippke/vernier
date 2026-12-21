-- SPDX-License-Identifier: GPL-3.0-or-later
import GwReach.Search
import GwReach.Shift

/-!
# The assembled guarantee of a multistage design

`design_guarantee`: a multistage search on `U × N` (internal shifts `u ~ ν`, data `n`) with
* (size) final banks inside finite sets `B K u` of size `≤ N_K`, every final statistic's H0 tail `≤ q_K` for every
 shift, `N_K q_K ≤ α` ⟹ `P0(declare | u) ≤ α` for EVERY shift value `u`;
* (power) for every source `θ` a rule chain that is a child chain for every outcome (lineage), stage offsets
 `off θ k u` with a law `ρ k` that does not depend on `θ` (the random-shift lemma of `Shift.lean`), per-stage miss
 probabilities given the shifts bounded by a function `m θ c k` of the offset (for amplitude parameter `c`), whose
 offset averages are `≤ β k c`, and `π ≤ ∫ (1 - Σ_k β k c) dγ(c)` ⟹ the power `∫ P_{θ,c}(declare) dγ(c) ≥ π`
 for EVERY source `θ`, the probability over data and internal shifts;
* (cost) unit prices `a k` per evaluated statistic and `b k` per survivor, a deterministic part `c0`, child counts
 `≤ mch k` per bank template, and numbers `E k`, `Sv k` with `N_0 ≤ E 0`, `Sv k ≥ min(N_k q_k, E k)` (either bound),
 `E (k+1) ≥ mch k Sv k`, `c0 + Σ_k (a k E k + b k Sv k) ≤ C` ⟹ expected H0 operations `≤ C`.

The numerical inputs (tail bounds, miss bounds, child counts, prices, bank sizes) are explicit hypotheses.
A Vernier certificate supplies them as exact rationals; `vernier lean-emit` writes a Lean file that instantiates this
theorem with those numbers, and Lean checks the arithmetic that combines them (size `≤ α`, power `≥ π`,
cost `≤ C`) and the logical reductions.
-/

open MeasureTheory Finset PruneTree
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GwReach

section Design

variable {U N V Θ Cm : Type*} [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Cm]

lemma indicator_section (s : Set (U × N)) (u : U) (n : N) :
    s.indicator (1 : U × N → ℝ≥0∞) (u, n) = (Prod.mk u ⁻¹' s).indicator 1 n := by
  by_cases h : (u, n) ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show n ∈ Prod.mk u ⁻¹' s from h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show n ∉ Prod.mk u ⁻¹' s from h)]

/-- Expected number of stage-`k` survivors under H0 with shift-dependent banks: `≤ N_k q_k`. -/
theorem exp_surv_le_tail (P : RSearch (U × N) V) (ν : Measure U) [IsProbabilityMeasure ν] (μ0 : Measure N)
    [IsProbabilityMeasure μ0] (k : ℕ) (B : U → Finset V) (hB : ∀ u n, P.bank k (u, n) ⊆ B u) (Nk q : ℝ≥0∞)
    (hN : ∀ u, ((B u).card : ℝ≥0∞) ≤ Nk) (hq : ∀ u, ∀ v ∈ B u, μ0 {n | P.x k ≤ P.S k v (u, n)} ≤ q)
    (hSm : ∀ v, Measurable (P.S k v)) (hS : Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂(ν.prod μ0) ≤ Nk * q := by
  rw [lintegral_prod _ hS.aemeasurable]
  have hset : ∀ v, MeasurableSet {ω : U × N | P.x k ≤ P.S k v ω} := fun v =>
    measurableSet_le measurable_const (hSm v)
  calc ∫⁻ u, ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂μ0 ∂ν ≤ ∫⁻ _u, Nk * q ∂ν := by
        refine lintegral_mono fun u => ?_
        calc ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂μ0
            ≤ ∫⁻ n, ∑ v ∈ B u, (Prod.mk u ⁻¹' {ω : U × N | P.x k ≤ P.S k v ω}).indicator 1 n ∂μ0 := by
              refine lintegral_mono fun n => ?_
              refine (card_surv_le_pass P k (u, n) (B u) (hB u n)).trans (le_of_eq ?_)
              exact Finset.sum_congr rfl fun v _ => indicator_section _ u n
          _ = ∑ v ∈ B u, μ0 (Prod.mk u ⁻¹' {ω : U × N | P.x k ≤ P.S k v ω}) := by
              rw [lintegral_finsetSum _ fun v _ =>
                measurable_one.indicator (measurable_prodMk_left (hset v))]
              exact Finset.sum_congr rfl fun v _ =>
                lintegral_indicator_one (measurable_prodMk_left (hset v))
          _ ≤ ∑ _v ∈ B u, q := Finset.sum_le_sum fun v hv => hq u v hv
          _ = (B u).card * q := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Nk * q := by gcongr; exact hN u
    _ = Nk * q := by rw [lintegral_const, measure_univ, mul_one]

/-- **The assembled guarantee of a reachable design** (size for every shift, power for every source, expected H0
cost), with every numerical input an explicit hypothesis. -/
theorem design_guarantee (P : RSearch (U × N) V) (K : ℕ)
    (ν : Measure U) [IsProbabilityMeasure ν] (P0 : Measure N) [IsProbabilityMeasure P0]
    (Pθ : Θ → Cm → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    (γ : Measure Cm) [IsProbabilityMeasure γ]
    -- banks, H0 tails, size
    (B : ℕ → U → Finset V) (hB : ∀ k u n, P.bank k (u, n) ⊆ B k u) (NB : ℕ → ℝ≥0∞)
    (hNB : ∀ k ≤ K, ∀ u, ((B k u).card : ℝ≥0∞) ≤ NB k) (q : ℕ → ℝ≥0∞)
    (hq : ∀ k ≤ K, ∀ u, ∀ v ∈ B k u, P0 {n | P.x k ≤ P.S k v (u, n)} ≤ q k)
    (α : ℝ≥0∞) (hα : NB K * q K ≤ α)
    -- lineage, offsets, per-stage misses, power
    (σ : Θ → ℕ → U → V) (hc : ∀ θ u n, IsRChain P (fun k ω => σ θ k ω.1) K (u, n))
    {D : ℕ → Type*} [∀ k, MeasurableSpace (D k)] (off : Θ → (k : ℕ) → U → D k)
    (hoff : ∀ θ k, Measurable (off θ k)) (ρ : (k : ℕ) → Measure (D k))
    (hmap : ∀ θ k, k ≤ K → ν.map (off θ k) = ρ k)
    (m : Θ → Cm → (k : ℕ) → D k → ℝ≥0∞) (hm : ∀ θ c k, Measurable (m θ c k))
    (hmiss : ∀ θ c k, k ≤ K → ∀ u, Pθ θ c {n | P.S k (σ θ k u) (u, n) < P.x k} ≤ m θ c k (off θ k u))
    (hmissm : ∀ θ k, k ≤ K → MeasurableSet {ω : U × N | P.S k (σ θ k ω.1) ω < P.x k})
    (β : ℕ → Cm → ℝ≥0∞) (hβ : ∀ θ c k, k ≤ K → ∫⁻ d, m θ c k d ∂ρ k ≤ β k c)
    (π : ℝ≥0∞) (hπ : π ≤ ∫⁻ c, (1 - ∑ k ∈ range (K + 1), β k c) ∂γ)
    -- operation count
    (c0 : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) (mch : ℕ → ℕ)
    (hch : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), (P.ch k (u, n) p).card ≤ mch k)
    (hSm : ∀ k v, Measurable (P.S k v))
    (hEm : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞))
    (E Sv : ℕ → ℝ≥0∞) (hE0 : NB 0 ≤ E 0) (hSv : ∀ k ≤ K, NB k * q k ≤ Sv k ∨ E k ≤ Sv k)
    (hEs : ∀ k < K, (mch k : ℝ≥0∞) * Sv k ≤ E (k + 1)) (C : ℝ≥0∞)
    (hC : c0 + ∑ k ∈ range (K + 1), (a k * E k + b k * Sv k) ≤ C) :
    (∀ u, P0 {n | (u, n) ∈ ralarm P K} ≤ α) ∧
    (∀ θ, π ≤ ∫⁻ c, (ν.prod (Pθ θ c)) (ralarm P K) ∂γ) ∧
    ∫⁻ ω, opCost P K c0 a b ω ∂(ν.prod P0) ≤ C := by
  refine ⟨?_, ?_, ?_⟩
  · -- size, for every shift value
    exact size_every_shift P P0 K (B K) (fun u n => hB K u n) (NB K) (q K) α (hNB K le_rfl)
      (fun u v hv => hq K le_rfl u v hv) hα
  · -- power, for every source
    intro θ
    refine hπ.trans (lintegral_mono fun c => ?_)
    have hdet := detection_prod P ν (Pθ θ c) (σ θ) K (hc θ)
    refine le_trans ?_ hdet
    refine tsub_le_tsub_left (Finset.sum_le_sum fun k hk => ?_) _
    have hk' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [miss_eq_avg P ν (Pθ θ c) (σ θ) k (hmissm θ k hk')]
    calc ∫⁻ u, Pθ θ c {n | P.S k (σ θ k u) (u, n) < P.x k} ∂ν ≤ ∫⁻ u, m θ c k (off θ k u) ∂ν :=
          lintegral_mono fun u => hmiss θ c k hk' u
      _ = ∫⁻ d, m θ c k d ∂ρ k :=
          lintegral_offset ν (ρ k) (off θ k) (hoff θ k) (hmap θ k hk') (m θ c k) (hm θ c k)
      _ ≤ β k c := hβ θ c k hk'
  · -- expected H0 cost
    set μ0 := ν.prod P0 with hμ0
    have hchω : ∀ k < K, ∀ ω : U × N, ∀ p ∈ P.bank k ω, (P.ch k ω p).card ≤ mch k :=
      fun k hk ω p hp => hch k hk ω.1 ω.2 p hp
    have he0 : ∫⁻ ω, ((evalSet P 0 ω).card : ℝ≥0∞) ∂μ0 ≤ E 0 := by
      calc ∫⁻ ω, ((evalSet P 0 ω).card : ℝ≥0∞) ∂μ0 ≤ ∫⁻ _ω, NB 0 ∂μ0 := by
            refine lintegral_mono fun ω => ?_
            rw [evalSet_zero]
            calc ((P.bank 0 ω).card : ℝ≥0∞) ≤ (B 0 ω.1).card := by
                  exact_mod_cast Finset.card_le_card (hB 0 ω.1 ω.2)
              _ ≤ NB 0 := hNB 0 (Nat.zero_le K) ω.1
        _ = NB 0 := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ E 0 := hE0
    have hsurv : ∀ k ≤ K, ∫⁻ ω, ((evalSet P k ω).card : ℝ≥0∞) ∂μ0 ≤ E k →
        ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ0 ≤ Sv k := by
      intro k hk he
      rcases hSv k hk with h | h
      · exact (exp_surv_le_tail P ν P0 k (B k) (hB k) (NB k) (q k) (hNB k hk) (hq k hk) (hSm k)
          (hSvm k)).trans h
      · exact ((exp_surv_le_eval P μ0 k).trans he).trans h
    have hall : ∀ k ≤ K, ∫⁻ ω, ((evalSet P k ω).card : ℝ≥0∞) ∂μ0 ≤ E k ∧
        ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ0 ≤ Sv k := by
      intro k
      induction k with
      | zero => intro hk; exact ⟨he0, hsurv 0 hk he0⟩
      | succ k ih =>
        intro hk
        have hk' : k ≤ K := Nat.le_of_succ_le hk
        have hek : ∫⁻ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ∂μ0 ≤ E (k + 1) :=
          calc ∫⁻ ω, ((evalSet P (k + 1) ω).card : ℝ≥0∞) ∂μ0
              ≤ (mch k : ℝ≥0∞) * ∫⁻ ω, ((survSet P k ω).card : ℝ≥0∞) ∂μ0 :=
                exp_eval_succ_le P μ0 k (mch k) (hchω k hk) (hSvm k)
            _ ≤ (mch k : ℝ≥0∞) * Sv k := by gcongr; exact (ih hk').2
            _ ≤ E (k + 1) := hEs k hk
        exact ⟨hek, hsurv (k + 1) hk hek⟩
    rw [expected_opCost P μ0 K c0 a b hEm hSvm]
    refine le_trans ?_ hC
    gcongr with k hk
    · exact (hall k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1
    · exact (hall k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).2

end Design

end GwReach
