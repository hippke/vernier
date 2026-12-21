-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import PruneTree.Basic

/-!
# Randomly shifted banks, averaged mismatch, capped cost

Extension of `PruneTree.Basic`. New statements:
* `phase_loss`: for weights `w ≥ 0` with `Σ w = 1` and real phases `X`,
 `1 - |Σ w e^{iX}|² ≤ Σ w (X - X̄)²` (written with real and imaginary parts). This is the rigorous bound of the TRUE
 fractional SNR loss of a template by its metric mismatch (the weighted variance of the phase error over the
 samples), valid for every offset, not only in the quadratic (metric) approximation.
* `RSearch`: a threshold-pruning search whose banks and child sets depend on the outcome `ω` (for example on a random
 lattice shift that is part of the sample space), and whose statistics are arbitrary random variables.
* `r_chain_survives`, `r_detection`: if, for every outcome, `σ k ω` is a child chain of the banks of that outcome
 (the nearest-template chain of the shifted lattices), the alarm probability is at least
 `1 - Σ_{k ≤ K} μ {S_k (σ_k) < x_k}`; the per-level miss probabilities are taken under the joint law of noise and
 shift, i.e. they are AVERAGED over the random offset of the signal inside its cell.
* `r_false_alarm`: the alarm probability is at most the expected number of final templates that pass the final
 threshold (first moment; any correlations, any random banks).
* `r_cost_le_nat`: pointwise cost bound with random banks (the expected cost then follows by `lintegral_mono`).
* `capped_false_alarm`, `capped_detection`, `markov_cost`: a search that is stopped (and declares nothing) once its
 cost exceeds a cap `C` has cost at most `C` always, false alarm at most the uncapped one, and detection at least the
 uncapped detection minus `μ₁ (C < cost)`; Markov: `μ (C < cost) ≤ E cost / C`.
-/

open MeasureTheory Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace PruneTree

/-! ## The phase-loss inequality -/

theorem phase_loss {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) :
    1 - ((∑ i ∈ s, w i * Real.cos (X i)) ^ 2 + (∑ i ∈ s, w i * Real.sin (X i)) ^ 2)
      ≤ ∑ i ∈ s, w i * (X i - ∑ j ∈ s, w j * X j) ^ 2 := by
  set m := ∑ j ∈ s, w j * X j with hm
  set Cc := ∑ i ∈ s, w i * Real.cos (X i) with hC
  set Ss := ∑ i ∈ s, w i * Real.sin (X i) with hS
  set V := ∑ i ∈ s, w i * (X i - m) ^ 2 with hV
  have hP : Cc * Real.cos m + Ss * Real.sin m = ∑ i ∈ s, w i * Real.cos (X i - m) := by
    simp only [hC, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.cos_sub]; ring
  have hlow : 1 - V / 2 ≤ ∑ i ∈ s, w i * Real.cos (X i - m) := by
    have e : 1 - V / 2 = ∑ i ∈ s, w i * (1 - (X i - m) ^ 2 / 2) := by
      have : ∑ i ∈ s, w i * (1 - (X i - m) ^ 2 / 2) = ∑ i ∈ s, w i - (∑ i ∈ s, w i * (X i - m) ^ 2) / 2 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this, h1]
    rw [e]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos) (hw i hi)
  have hCS : (Cc * Real.cos m + Ss * Real.sin m) ^ 2 ≤ Cc ^ 2 + Ss ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq m, sq_nonneg (Cc * Real.sin m - Ss * Real.cos m)]
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  by_cases h : V ≤ 2
  · have h0 : 0 ≤ 1 - V / 2 := by linarith
    have hP' : 1 - V / 2 ≤ Cc * Real.cos m + Ss * Real.sin m := by rw [hP]; exact hlow
    have hsq : (1 - V / 2) ^ 2 ≤ (Cc * Real.cos m + Ss * Real.sin m) ^ 2 := by nlinarith
    nlinarith [sq_nonneg V]
  · have : 0 ≤ Cc ^ 2 + Ss ^ 2 := by positivity
    linarith

/-! ## Searches with random banks -/

/-- A threshold-pruning search whose banks and child sets depend on the outcome. -/
structure RSearch (Ω V : Type*) where
  bank : ℕ → Ω → Finset V
  ch : ℕ → Ω → V → Finset V
  S : ℕ → V → Ω → ℝ
  x : ℕ → ℝ

variable {Ω V : Type*}

/-- `rsurv P k v ω`: template `v` is evaluated at level `k` in outcome `ω` and passes the threshold. -/
def rsurv (P : RSearch Ω V) : ℕ → V → Ω → Prop
  | 0, v, ω => v ∈ P.bank 0 ω ∧ P.x 0 ≤ P.S 0 v ω
  | k + 1, v, ω => (∃ p ∈ P.bank k ω, rsurv P k p ω ∧ v ∈ P.ch k ω p) ∧ P.x (k + 1) ≤ P.S (k + 1) v ω

def ralarm (P : RSearch Ω V) (K : ℕ) : Set Ω := {ω | ∃ v ∈ P.bank K ω, rsurv P K v ω}

lemma rsurv_le (P : RSearch Ω V) {k : ℕ} {v : V} {ω : Ω} (h : rsurv P k v ω) : P.x k ≤ P.S k v ω := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2

/-- An outcome-dependent chain `σ k ω` is a child chain in outcome `ω` up to level `K`. -/
def IsRChain (P : RSearch Ω V) (σ : ℕ → Ω → V) (K : ℕ) (ω : Ω) : Prop :=
  (∀ k ≤ K, σ k ω ∈ P.bank k ω) ∧ (∀ k < K, σ (k + 1) ω ∈ P.ch k ω (σ k ω))

theorem r_chain_survives (P : RSearch Ω V) (σ : ℕ → Ω → V) (ω : Ω) :
    ∀ K, IsRChain P σ K ω → (∀ k ≤ K, P.x k ≤ P.S k (σ k ω) ω) → rsurv P K (σ K ω) ω := by
  intro K
  induction K with
  | zero =>
    intro hc hx
    exact ⟨hc.1 0 le_rfl, hx 0 le_rfl⟩
  | succ K ih =>
    intro hc hx
    have hc' : IsRChain P σ K ω :=
      ⟨fun k hk => hc.1 k (Nat.le_succ_of_le hk), fun k hk => hc.2 k (Nat.lt_succ_of_lt hk)⟩
    have hs := ih hc' (fun k hk => hx k (Nat.le_succ_of_le hk))
    exact ⟨⟨σ K ω, hc.1 K (Nat.le_succ K), hs, hc.2 K (Nat.lt_succ_self K)⟩, hx (K + 1) le_rfl⟩

/-- Detection with random banks: the per-level misses are taken under the joint law (noise and shift). -/
theorem r_detection [MeasurableSpace Ω] (P : RSearch Ω V) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : ℕ → Ω → V) (K : ℕ) (hc : ∀ ω, IsRChain P σ K ω) :
    1 - ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k ω) ω < P.x k} ≤ μ (ralarm P K) := by
  have hsub : (ralarm P K)ᶜ ⊆ ⋃ k ∈ range (K + 1), {ω | P.S k (σ k ω) ω < P.x k} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, not_exists, not_lt] at hn
    apply hω
    refine ⟨σ K ω, (hc ω).1 K le_rfl, r_chain_survives P σ ω K (hc ω) ?_⟩
    intro k hk
    exact hn k (Nat.lt_succ_of_le hk)
  have h1 : μ (ralarm P K)ᶜ ≤ ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k ω) ω < P.x k} :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have h2 : (1 : ℝ≥0∞) ≤ μ (ralarm P K) + μ (ralarm P K)ᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self (ralarm P K)]
    exact measure_union_le _ _
  have h3 : (1 : ℝ≥0∞) ≤ μ (ralarm P K) + ∑ k ∈ range (K + 1), μ {ω | P.S k (σ k ω) ω < P.x k} :=
    h2.trans (by gcongr)
  rw [tsub_le_iff_right]
  first
  | exact h3
  | (rw [add_comm]; exact h3)

open Classical in
/-- number of final templates that pass the final threshold in outcome `ω` -/
noncomputable def npass (P : RSearch Ω V) (K : ℕ) (ω : Ω) : ℕ :=
  ((P.bank K ω).filter (fun v => P.x K ≤ P.S K v ω)).card

lemma ralarm_le_npass (P : RSearch Ω V) (K : ℕ) (ω : Ω) :
    (ralarm P K).indicator (1 : Ω → ℝ≥0∞) ω ≤ (npass P K ω : ℝ≥0∞) := by
  classical
  by_cases h : ω ∈ ralarm P K
  · rw [Set.indicator_of_mem h]
    obtain ⟨v, hv, hs⟩ := h
    have : 0 < npass P K ω := by
      unfold npass
      apply Finset.card_pos.mpr
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, rsurv_le P hs⟩⟩
    simp only [Pi.one_apply]
    exact_mod_cast this
  · rw [Set.indicator_of_notMem h]; exact bot_le

/-- False alarm with random banks: at most the expected number of passing final templates. -/
theorem r_false_alarm [MeasurableSpace Ω] (P : RSearch Ω V) (μ : Measure Ω) (K : ℕ)
    (hA : MeasurableSet (ralarm P K)) :
    μ (ralarm P K) ≤ ∫⁻ ω, (npass P K ω : ℝ≥0∞) ∂μ := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_mono (fun ω => ralarm_le_npass P K ω)

open Classical in
noncomputable def rcost [DecidableEq V] (P : RSearch Ω V) (K : ℕ) (ω : Ω) : ℕ :=
  (P.bank 0 ω).card + ∑ k ∈ range K, (((P.bank k ω).filter (fun p => rsurv P k p ω)).biUnion (P.ch k ω)).card

lemma r_cost_le_nat [DecidableEq V] (P : RSearch Ω V) (K : ℕ) (ω : Ω) :
    rcost P K ω ≤ (P.bank 0 ω).card + ∑ k ∈ range K, ∑ p ∈ P.bank k ω,
      (if P.x k ≤ P.S k p ω then (P.ch k ω p).card else 0) := by
  classical
  unfold rcost
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro k _
  refine (Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  by_cases hs : rsurv P k p ω
  · simp [hs, rsurv_le P hs]
  · simp [hs]

/-! ## Capped cost -/

theorem capped_false_alarm [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (c : Ω → ℝ≥0∞) (C : ℝ≥0∞) :
    μ (A ∩ {ω | c ω ≤ C}) ≤ μ A :=
  measure_mono Set.inter_subset_left

theorem capped_detection [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (c : Ω → ℝ≥0∞) (C : ℝ≥0∞) :
    μ A - μ {ω | C < c ω} ≤ μ (A ∩ {ω | c ω ≤ C}) := by
  have hsub : A ⊆ (A ∩ {ω | c ω ≤ C}) ∪ {ω | C < c ω} := by
    intro ω hω
    by_cases h : c ω ≤ C
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr (not_le.mp h)
  rw [tsub_le_iff_right]
  exact (measure_mono hsub).trans (measure_union_le _ _)

theorem markov_cost [MeasurableSpace Ω] (μ : Measure Ω) (c : Ω → ℝ≥0∞) (hc : AEMeasurable c μ)
    {C : ℝ≥0∞} (hC : C ≠ 0) (hC' : C ≠ ∞) :
    μ {ω | C ≤ c ω} ≤ (∫⁻ ω, c ω ∂μ) / C :=
  meas_ge_le_lintegral_div hc hC hC'

end PruneTree
