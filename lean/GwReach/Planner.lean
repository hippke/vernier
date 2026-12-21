-- SPDX-License-Identifier: GPL-3.0-or-later
import GwReach.Design

/-!
# Survivor bounds for every shift (planner and atlas certificates)

The planner bounds the expected number of stage-`k` survivors under H0 in one of four ways, each for every value
`u` of the internal shifts:
* `surv_tail_u`: the stage bank lies in a set of `≤ N_k` templates with tails `≤ q_k`: `E0[#surv_k | u] ≤ N_k q_k`;
* `eval_succ_u` and `surv_le_eval_u`: `E0[#surv_{k+1} | u] ≤ E0[#eval_{k+1} | u] ≤ m_k E0[#surv_k | u]`;
* `surv_pair_u`: every stage-`k` survivor has a surviving stage-`j` ancestor `p` (`rsurv_anc`); if the
 `(k - j)`-step descendants of `p` lie in a set of `≤ desc` templates and every (ancestor, descendant) pair passes
 both thresholds with probability `≤ p`, then `E0[#surv_k | u] ≤ N_j desc p`;
* `surv_triple_u`: the same with linked triples `(stage j1, stage j2, stage k)` in a set of `≤ T` triples, each
 passing all three thresholds with probability `≤ p`: `E0[#surv_k | u] ≤ T p`.
All four are instances of `surv_witness` (an injective cover of the survivors by witnesses, union bound).
`alarm_le_surv_u` (`P0(declare | u) ≤ E0[#surv_K | u]`) and `cap_le_u` (Markov) turn them into size terms.
-/

open MeasureTheory Finset PruneTree
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GwReach

section Planner

variable {Ω U N V : Type*} [MeasurableSpace U] [MeasurableSpace N]

/-- `IsDescR P ω k0 d p v`: `v` is reached from the stage-`k0` template `p` in `d` child steps through bank templates
in outcome `ω`. -/
def IsDescR (P : RSearch Ω V) (ω : Ω) (k0 : ℕ) : ℕ → V → V → Prop
  | 0, p, v => v = p
  | d + 1, p, v => ∃ w ∈ P.bank (k0 + d) ω, IsDescR P ω k0 d p w ∧ v ∈ P.ch (k0 + d) ω w

/-- Every stage-`(k0 + d)` survivor has a surviving stage-`k0` ancestor. -/
lemma rsurv_anc (P : RSearch Ω V) (ω : Ω) (k0 : ℕ) :
    ∀ d v, v ∈ P.bank (k0 + d) ω → rsurv P (k0 + d) v ω →
      ∃ p ∈ P.bank k0 ω, rsurv P k0 p ω ∧ IsDescR P ω k0 d p v := by
  intro d
  induction d with
  | zero =>
    intro v hvb hv
    exact ⟨v, hvb, hv, rfl⟩
  | succ d ih =>
    intro v _ hv
    rcases hv.1 with ⟨w, hwb, hws, hvw⟩
    rcases ih w hwb hws with ⟨p, hpb, hps, hpw⟩
    exact ⟨p, hpb, hps, ⟨w, hwb, hpw, hvw⟩⟩

lemma surv_mem (P : RSearch Ω V) {k : ℕ} {ω : Ω} {v : V} (h : v ∈ survSet P k ω) :
    v ∈ P.bank k ω ∧ rsurv P k v ω := by
  obtain ⟨he, hb, hx⟩ := (mem_survSet P).1 h
  exact ⟨hb, (rsurv_iff P ω k v).2 ⟨he, hx⟩⟩

lemma mset_pass (P : RSearch (U × N) V) (hSm : ∀ k v, Measurable (P.S k v)) (k : ℕ) (v : V) (u : U) :
    MeasurableSet {n : N | P.x k ≤ P.S k v (u, n)} :=
  measurable_prodMk_left (measurableSet_le measurable_const (hSm k v))

/-- Witness cover: if every survivor `v` is `tgt w` for a witness `w ∈ Wit` whose event holds, then
`E0[#surv_k | u] ≤ #Wit sup_w P0(event w)`. -/
theorem surv_witness (P : RSearch (U × N) V) (P0 : Measure N) (k : ℕ) (u : U) {W : Type*} (Wit : Finset W)
    (tgt : W → V) (ev : W → Set N) (hevm : ∀ w, MeasurableSet (ev w))
    (hcov : ∀ n, ∀ v ∈ survSet P k (u, n), ∃ w ∈ Wit, tgt w = v ∧ n ∈ ev w)
    (NW p : ℝ≥0∞) (hN : (Wit.card : ℝ≥0∞) ≤ NW) (hp : ∀ w ∈ Wit, P0 (ev w) ≤ p) :
    ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0 ≤ NW * p := by
  classical
  have hpt : ∀ n, ((survSet P k (u, n)).card : ℝ≥0∞) ≤ ∑ w ∈ Wit, (ev w).indicator (1 : N → ℝ≥0∞) n := by
    intro n
    have hsub : survSet P k (u, n) ⊆ (Wit.filter (fun w => n ∈ ev w)).image tgt := by
      intro v hv
      obtain ⟨w, hw, hwt, hn⟩ := hcov n v hv
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hn⟩, hwt⟩
    have h2 : (((Wit.filter (fun w => n ∈ ev w))).card : ℝ≥0∞) =
        ∑ w ∈ Wit, (ev w).indicator (1 : N → ℝ≥0∞) n := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : n ∈ ev w
      · simp [h, Set.indicator]
      · simp [h, Set.indicator]
    calc ((survSet P k (u, n)).card : ℝ≥0∞) ≤ ((Wit.filter (fun w => n ∈ ev w)).image tgt).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (Wit.filter (fun w => n ∈ ev w)).card := by exact_mod_cast Finset.card_image_le
      _ = _ := h2
  calc ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0
      ≤ ∫⁻ n, ∑ w ∈ Wit, (ev w).indicator (1 : N → ℝ≥0∞) n ∂P0 := lintegral_mono hpt
    _ = ∑ w ∈ Wit, P0 (ev w) := by
        rw [lintegral_finsetSum _ fun w _ => measurable_one.indicator (hevm w)]
        exact Finset.sum_congr rfl fun w _ => lintegral_indicator_one (hevm w)
    _ ≤ ∑ _w ∈ Wit, p := Finset.sum_le_sum hp
    _ = Wit.card * p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ NW * p := by gcongr

/-- Tail bound for one shift: `E0[#surv_k | u] ≤ N_k q_k`. -/
theorem surv_tail_u (P : RSearch (U × N) V) (P0 : Measure N) (hSm : ∀ k v, Measurable (P.S k v)) (k : ℕ)
    (u : U) (B : Finset V) (hB : ∀ n, P.bank k (u, n) ⊆ B) (Nk q : ℝ≥0∞) (hN : (B.card : ℝ≥0∞) ≤ Nk)
    (hq : ∀ v ∈ B, P0 {n | P.x k ≤ P.S k v (u, n)} ≤ q) :
    ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0 ≤ Nk * q :=
  surv_witness P P0 k u B id (fun v => {n | P.x k ≤ P.S k v (u, n)}) (fun v => mset_pass P hSm k v u)
    (fun n v hv => by
      obtain ⟨_, hb, hx⟩ := (mem_survSet P).1 hv
      exact ⟨v, hB n hb, rfl, hx⟩) Nk q hN hq

theorem eval0_u (P : RSearch (U × N) V) (P0 : Measure N) [IsProbabilityMeasure P0] (u : U) (B : Finset V)
    (hB : ∀ n, P.bank 0 (u, n) ⊆ B) (N0 : ℝ≥0∞) (hN : (B.card : ℝ≥0∞) ≤ N0) :
    ∫⁻ n, ((evalSet P 0 (u, n)).card : ℝ≥0∞) ∂P0 ≤ N0 := by
  calc ∫⁻ n, ((evalSet P 0 (u, n)).card : ℝ≥0∞) ∂P0 ≤ ∫⁻ _n, N0 ∂P0 := by
        refine lintegral_mono fun n => ?_
        rw [evalSet_zero]
        have h1 : ((P.bank 0 (u, n)).card : ℝ≥0∞) ≤ B.card := by exact_mod_cast Finset.card_le_card (hB n)
        exact h1.trans hN
    _ = N0 := by rw [lintegral_const, measure_univ, mul_one]

theorem surv_le_eval_u (P : RSearch (U × N) V) (P0 : Measure N) (k : ℕ) (u : U) :
    ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0 ≤ ∫⁻ n, ((evalSet P k (u, n)).card : ℝ≥0∞) ∂P0 :=
  lintegral_mono fun n => by exact_mod_cast card_surv_le_eval P k (u, n)

/-- `E0[#eval_{k+1} | u] ≤ m_k E0[#surv_k | u]` under a deterministic child bound. -/
theorem eval_succ_u (P : RSearch (U × N) V) (P0 : Measure N)
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) (k : ℕ) (u : U) (m : ℕ)
    (hm : ∀ n, ∀ p ∈ P.bank k (u, n), (P.ch k (u, n) p).card ≤ m) :
    ∫⁻ n, ((evalSet P (k + 1) (u, n)).card : ℝ≥0∞) ∂P0 ≤
      (m : ℝ≥0∞) * ∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0 := by
  have hmeas : Measurable fun n => ((survSet P k (u, n)).card : ℝ≥0∞) :=
    (hSvm k).comp measurable_prodMk_left
  rw [← lintegral_const_mul _ hmeas]
  exact lintegral_mono fun n => by exact_mod_cast card_eval_succ_le_mul P k (u, n) m (hm n)

/-- Ancestor-pair bound for one shift: `E0[#surv_{j+d} | u] ≤ N_j desc p`. -/
theorem surv_pair_u (P : RSearch (U × N) V) (P0 : Measure N) (hSm : ∀ k v, Measurable (P.S k v)) (j d : ℕ)
    (u : U) (B : Finset V) (hB : ∀ n, P.bank j (u, n) ⊆ B) (Dset : V → Finset V)
    (hD : ∀ n, ∀ p ∈ P.bank j (u, n), ∀ v, IsDescR P (u, n) j d p v → v ∈ Dset p)
    (Nj desc pp : ℝ≥0∞) (hN : (B.card : ℝ≥0∞) ≤ Nj) (hDc : ∀ p ∈ B, ((Dset p).card : ℝ≥0∞) ≤ desc)
    (hpp : ∀ p ∈ B, ∀ v ∈ Dset p,
      P0 {n | P.x j ≤ P.S j p (u, n) ∧ P.x (j + d) ≤ P.S (j + d) v (u, n)} ≤ pp) :
    ∫⁻ n, ((survSet P (j + d) (u, n)).card : ℝ≥0∞) ∂P0 ≤ Nj * desc * pp := by
  classical
  set Wit : Finset (V × V) := B.biUnion (fun p => (Dset p).image (fun v => (p, v))) with hWit
  have hcard : (Wit.card : ℝ≥0∞) ≤ Nj * desc := by
    calc (Wit.card : ℝ≥0∞) ≤ ∑ p ∈ B, (((Dset p).image (fun v => (p, v))).card : ℝ≥0∞) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ B, desc := Finset.sum_le_sum fun p hp =>
          (by exact_mod_cast Finset.card_image_le : (((Dset p).image (fun v => (p, v))).card : ℝ≥0∞) ≤
            (Dset p).card).trans (hDc p hp)
      _ = B.card * desc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nj * desc := by gcongr
  have hmem : ∀ w ∈ Wit, w.1 ∈ B ∧ w.2 ∈ Dset w.1 := by
    intro w hw
    rcases Finset.mem_biUnion.1 hw with ⟨p, hp, hw'⟩
    rcases Finset.mem_image.1 hw' with ⟨v, hv, rfl⟩
    exact ⟨hp, hv⟩
  refine surv_witness P P0 (j + d) u Wit Prod.snd
    (fun w => {n | P.x j ≤ P.S j w.1 (u, n) ∧ P.x (j + d) ≤ P.S (j + d) w.2 (u, n)})
    (fun w => (mset_pass P hSm j w.1 u).inter (mset_pass P hSm (j + d) w.2 u)) ?_ (Nj * desc) pp hcard
    (fun w hw => hpp w.1 (hmem w hw).1 w.2 (hmem w hw).2)
  intro n v hv
  obtain ⟨hvb, hvs⟩ := surv_mem P hv
  obtain ⟨p, hpb, hps, hpv⟩ := rsurv_anc P (u, n) j d v hvb hvs
  exact ⟨(p, v), Finset.mem_biUnion.2 ⟨p, hB n hpb, Finset.mem_image.2 ⟨v, hD n p hpb v hpv, rfl⟩⟩, rfl,
    rsurv_le P hps, rsurv_le P hvs⟩

/-- Linked-triple bound for one shift: `E0[#surv_{j1+d1+d2} | u] ≤ T p`. -/
theorem surv_triple_u (P : RSearch (U × N) V) (P0 : Measure N) (hSm : ∀ k v, Measurable (P.S k v))
    (j1 d1 d2 : ℕ) (u : U) (Tset : Finset (V × V × V))
    (hT : ∀ n, ∀ p1 ∈ P.bank j1 (u, n), ∀ p2 v, IsDescR P (u, n) j1 d1 p1 p2 →
      IsDescR P (u, n) (j1 + d1) d2 p2 v → (p1, p2, v) ∈ Tset)
    (T pp : ℝ≥0∞) (hTc : (Tset.card : ℝ≥0∞) ≤ T)
    (hp : ∀ τ ∈ Tset, P0 {n | P.x j1 ≤ P.S j1 τ.1 (u, n) ∧ P.x (j1 + d1) ≤ P.S (j1 + d1) τ.2.1 (u, n) ∧
      P.x (j1 + d1 + d2) ≤ P.S (j1 + d1 + d2) τ.2.2 (u, n)} ≤ pp) :
    ∫⁻ n, ((survSet P (j1 + d1 + d2) (u, n)).card : ℝ≥0∞) ∂P0 ≤ T * pp := by
  refine surv_witness P P0 (j1 + d1 + d2) u Tset (fun τ => τ.2.2)
    (fun τ => {n | P.x j1 ≤ P.S j1 τ.1 (u, n) ∧ P.x (j1 + d1) ≤ P.S (j1 + d1) τ.2.1 (u, n) ∧
      P.x (j1 + d1 + d2) ≤ P.S (j1 + d1 + d2) τ.2.2 (u, n)})
    (fun τ => (mset_pass P hSm j1 τ.1 u).inter ((mset_pass P hSm (j1 + d1) τ.2.1 u).inter
      (mset_pass P hSm (j1 + d1 + d2) τ.2.2 u))) ?_ T pp hTc hp
  intro n v hv
  obtain ⟨hvb, hvs⟩ := surv_mem P hv
  obtain ⟨p2, hp2b, hp2s, h2v⟩ := rsurv_anc P (u, n) (j1 + d1) d2 v hvb hvs
  obtain ⟨p1, hp1b, hp1s, h12⟩ := rsurv_anc P (u, n) j1 d1 p2 hp2b hp2s
  exact ⟨(p1, p2, v), hT n p1 hp1b p2 v h12 h2v, rfl, rsurv_le P hp1s, rsurv_le P hp2s, rsurv_le P hvs⟩

/-- `IsChainR P ω k0 d c`: `c 0, …, c d` is a child chain through the banks of stages `k0, …, k0 + d`. -/
def IsChainR (P : RSearch Ω V) (ω : Ω) (k0 d : ℕ) (c : ℕ → V) : Prop :=
  c 0 ∈ P.bank k0 ω ∧ ∀ i < d, c (i + 1) ∈ P.bank (k0 + i + 1) ω ∧ c (i + 1) ∈ P.ch (k0 + i) ω (c i)

/-- Every stage-`(k0 + d)` survivor ends a chain of survivors that starts at stage `k0`. -/
lemma rsurv_chain (P : RSearch Ω V) (ω : Ω) (k0 : ℕ) :
    ∀ d v, v ∈ P.bank (k0 + d) ω → rsurv P (k0 + d) v ω →
      ∃ c : ℕ → V, IsChainR P ω k0 d c ∧ c d = v ∧ ∀ i ≤ d, P.x (k0 + i) ≤ P.S (k0 + i) (c i) ω := by
  classical
  intro d
  induction d with
  | zero =>
    intro v hvb hv
    exact ⟨fun _ => v, ⟨hvb, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl,
      fun i hi => by rw [Nat.le_zero.1 hi]; exact rsurv_le P hv⟩
  | succ d ih =>
    intro v hvb hv
    rcases hv.1 with ⟨w, hwb, hws, hvw⟩
    rcases ih w hwb hws with ⟨c, ⟨hc0, hcs⟩, hcd, hcx⟩
    refine ⟨fun i => if i = d + 1 then v else c i, ⟨?_, ?_⟩, by simp, ?_⟩
    · simp only [Nat.zero_ne_add_one, ite_false]
      exact hc0
    · intro i hi
      by_cases hid : i = d
      · subst hid
        simp only [ite_true, show ¬ (i = i + 1) from Nat.ne_add_one i, ite_false]
        exact ⟨hvb, hcd ▸ hvw⟩
      · have hi' : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hid
        simp only [show ¬ (i + 1 = d + 1) from fun h => hid (Nat.succ.inj h),
          show ¬ (i = d + 1) from by omega, ite_false]
        exact hcs i hi'
    · intro i hi
      by_cases hid : i = d + 1
      · subst hid
        simp only [ite_true]
        exact rsurv_le P hv
      · simp only [hid, ite_false]
        exact hcx i (by omega)

/-- Chain bound for one shift: if every survivor chain from stage `j` agrees on `0..d` with a member of a set of
`≤ Ch` chains, each passing all `d + 1` thresholds with probability `≤ p`, then `E0[#surv_{j+d} | u] ≤ Ch p`. -/
theorem surv_chain_u (P : RSearch (U × N) V) (P0 : Measure N) (hSm : ∀ k v, Measurable (P.S k v)) (j d : ℕ)
    (u : U) (Cset : Finset (ℕ → V))
    (hC : ∀ n c, IsChainR P (u, n) j d c → ∃ c' ∈ Cset, ∀ i ≤ d, c' i = c i)
    (Ch pp : ℝ≥0∞) (hCc : (Cset.card : ℝ≥0∞) ≤ Ch)
    (hp : ∀ c ∈ Cset, P0 {n | ∀ i ≤ d, P.x (j + i) ≤ P.S (j + i) (c i) (u, n)} ≤ pp) :
    ∫⁻ n, ((survSet P (j + d) (u, n)).card : ℝ≥0∞) ∂P0 ≤ Ch * pp := by
  refine surv_witness P P0 (j + d) u Cset (fun c => c d)
    (fun c => {n | ∀ i ≤ d, P.x (j + i) ≤ P.S (j + i) (c i) (u, n)}) (fun c => ?_) ?_ Ch pp hCc hp
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mset_pass P hSm (j + i) (c i) u
  · intro n v hv
    obtain ⟨hvb, hvs⟩ := surv_mem P hv
    obtain ⟨c, hch, hcd, hcx⟩ := rsurv_chain P (u, n) j d v hvb hvs
    obtain ⟨c', hc', hag⟩ := hC n c hch
    refine ⟨c', hc', by rw [hag d le_rfl, hcd], fun i hi => ?_⟩
    rw [hag i hi]
    exact hcx i hi

/-- `P0(declare | u) ≤ E0[#surv_K | u]` (Markov at 1). -/
theorem alarm_le_surv_u (P : RSearch (U × N) V) (P0 : Measure N) (K : ℕ) (u : U)
    (hSvm : Measurable fun ω => ((survSet P K ω).card : ℝ≥0∞)) :
    P0 {n | (u, n) ∈ ralarm P K} ≤ ∫⁻ n, ((survSet P K (u, n)).card : ℝ≥0∞) ∂P0 := by
  have hsub : {n | (u, n) ∈ ralarm P K} ⊆ {n | (1 : ℝ≥0∞) ≤ ((survSet P K (u, n)).card : ℝ≥0∞)} := by
    rintro n ⟨v, hvb, hvs⟩
    have hv : v ∈ survSet P K (u, n) := by
      obtain ⟨he, hx⟩ := (rsurv_iff P (u, n) K v).1 hvs
      exact (mem_survSet P).2 ⟨he, hvb, hx⟩
    have hpos : 0 < (survSet P K (u, n)).card := Finset.card_pos.2 ⟨v, hv⟩
    show (1 : ℝ≥0∞) ≤ ((survSet P K (u, n)).card : ℝ≥0∞)
    exact_mod_cast hpos
  refine (measure_mono hsub).trans ?_
  have hm := markov_cost P0 (fun n => ((survSet P K (u, n)).card : ℝ≥0∞))
    ((hSvm.comp measurable_prodMk_left).aemeasurable) one_ne_zero ENNReal.one_ne_top
  rw [div_one] at hm
  exact hm

/-- Cap overflow for one shift (Markov): `P0(#surv_k ≥ c | u) ≤ E0[#surv_k | u] / c`. -/
theorem cap_le_u (P : RSearch (U × N) V) (P0 : Measure N) (k : ℕ) (u : U) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hSvm : Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    P0 {n | (u, n) ∈ {ω : U × N | c ≤ ((survSet P k ω).card : ℝ≥0∞)}} ≤
      (∫⁻ n, ((survSet P k (u, n)).card : ℝ≥0∞) ∂P0) / c :=
  markov_cost P0 (fun n => ((survSet P k (u, n)).card : ℝ≥0∞)) ((hSvm.comp measurable_prodMk_left).aemeasurable)
    hc0 hct

theorem union_u (P0 : Measure N) (u : U) (X Y : Set (U × N)) :
    P0 {n | (u, n) ∈ X ∪ Y} ≤ P0 {n | (u, n) ∈ X} + P0 {n | (u, n) ∈ Y} :=
  measure_union_le {n | (u, n) ∈ X} {n | (u, n) ∈ Y}

/-- A bound for every shift value holds under the joint law. -/
theorem joint_le (ν : Measure U) [IsProbabilityMeasure ν] (P0 : Measure N) [IsProbabilityMeasure P0]
    (f : U × N → ℝ≥0∞) (hf : Measurable f) (c : ℝ≥0∞) (h : ∀ u, ∫⁻ n, f (u, n) ∂P0 ≤ c) :
    ∫⁻ ω, f ω ∂(ν.prod P0) ≤ c := by
  rw [lintegral_prod _ hf.aemeasurable]
  calc ∫⁻ u, ∫⁻ n, f (u, n) ∂P0 ∂ν ≤ ∫⁻ _u, c ∂ν := lintegral_mono h
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

end Planner

end GwReach
