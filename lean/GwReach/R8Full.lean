-- SPDX-License-Identifier: GPL-3.0-or-later
import GwReach.Design
import GwReach.R8Shifts

/-!
# Concrete two-stage StackSlide instance with explicit shift space

`the accompanying analysis` instantiates `design_guarantee` on a two-stage StackSlide chain (budget `10^16` operations) with
its internal randomness made explicit: `ν = r8ShiftLaw δ0 δ1 (n D1) M` (independent uniform frequency shifts of both
stages, one common spin-down shift on the coarse cell, one sub-bin shift per segment), the stage offsets `r8Off`, and
their law `r8Rho`. The offset-law hypothesis (`hmap`) and measurability of the offsets are proved here for
every source. What remains as hypotheses are numerical or model inputs: bank sizes, tail bounds, per-stage miss
probability `m` as a function of the offsets, its certified offset average `β`, the orientation average `≥ 0.9`,
child counts, and event measurability.
-/

open MeasureTheory Set PruneTree
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GwReach

section TwoStage

variable {U N V Θ Cm : Type*} [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Cm]

/-- A stage-indexed sequence with value `a` at stage 0 and `b` at subsequent stages. -/
def two {α : Type*} (a b : α) : ℕ → α := fun k => if k = 0 then a else b

@[simp] lemma two_zero {α : Type*} (a b : α) : two a b 0 = a := rfl
@[simp] lemma two_one {α : Type*} (a b : α) : two a b 1 = b := rfl

/-- Deterministic operations of the two-stage StackSlide design. -/
def r8Fixed : ℕ := 2 * 1328 * 2 ^ 25 + 1328 * 27 * (231 * 2 ^ 25 + 316) + 3 * 2 ^ 25
  + 5 * 2 * 24582 * 23 * 325 * 2 + 5 * 4 * 98325 * 736 * 1328 * 2

lemma r8Fixed_eq : r8Fixed = 281859555124136 := by norm_num [r8Fixed]

/-- Arithmetic of the two-stage cost bound. -/
lemma r8_cost_arith :
    ((281859555124136 : ℝ≥0) + 325 * 13230852901581 + 1348 * (512 * (13230852901581 * (48000000000047 / 10 ^ 17))))
      ≤ 8965062971607962 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem r8_S2_1e16 (P : RSearch (U × N) V) (ν : Measure U) [IsProbabilityMeasure ν] (P0 : Measure N)
    [IsProbabilityMeasure P0] (Pθ : Θ → Cm → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    (γ : Measure Cm) [IsProbabilityMeasure γ]
    (B : ℕ → U → Finset V) (hB : ∀ k u n, P.bank k (u, n) ⊆ B k u)
    (hK0 : ∀ u, (B 0 u).card ≤ 13230852901581) (hK1 : ∀ u, (B 1 u).card ≤ 3284781688591823)
    (q1 : ℝ≥0∞) (hq1 : (3284781688591823 : ℝ≥0∞) * q1 ≤ 1 / 100)
    (hq : ∀ u, ∀ v ∈ B 0 u, P0 {n | P.x 0 ≤ P.S 0 v (u, n)} ≤ ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞))
    (hqf : ∀ u, ∀ v ∈ B 1 u, P0 {n | P.x 1 ≤ P.S 1 v (u, n)} ≤ q1)
    (σ : Θ → ℕ → U → V) (hc : ∀ θ u n, IsRChain P (fun k ω => σ θ k ω.1) 1 (u, n))
    {D : ℕ → Type*} [∀ k, MeasurableSpace (D k)] (off : Θ → (k : ℕ) → U → D k)
    (hoff : ∀ θ k, Measurable (off θ k)) (ρ : (k : ℕ) → Measure (D k))
    (hmap : ∀ θ k, k ≤ 1 → ν.map (off θ k) = ρ k)
    (m : Θ → Cm → (k : ℕ) → D k → ℝ≥0∞) (hm : ∀ θ c k, Measurable (m θ c k))
    (hmiss : ∀ θ c k, k ≤ 1 → ∀ u, Pθ θ c {n | P.S k (σ θ k u) (u, n) < P.x k} ≤ m θ c k (off θ k u))
    (hmissm : ∀ θ k, k ≤ 1 → MeasurableSet {ω : U × N | P.S k (σ θ k ω.1) ω < P.x k})
    (β : ℕ → Cm → ℝ≥0∞) (hβ : ∀ θ c k, k ≤ 1 → ∫⁻ d, m θ c k d ∂ρ k ≤ β k c)
    (hπ : (9 / 10 : ℝ≥0∞) ≤ ∫⁻ c, (1 - (β 0 c + β 1 c)) ∂γ)
    (hch : ∀ u n, ∀ p ∈ P.bank 0 (u, n), (P.ch 0 (u, n) p).card ≤ 512)
    (hSm : ∀ k v, Measurable (P.S k v))
    (hEm : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    (∀ u, P0 {n | (u, n) ∈ ralarm P 1} ≤ 1 / 100) ∧
    (∀ θ, (9 / 10 : ℝ≥0∞) ≤ ∫⁻ c, (ν.prod (Pθ θ c)) (ralarm P 1) ∂γ) ∧
    ∫⁻ ω, opCost P 1 (r8Fixed : ℝ≥0∞) (two 325 1348) (fun _ => 0) ω ∂(ν.prod P0)
      ≤ 8965062971607962 := by
  have hK0' : ∀ u, ((B 0 u).card : ℝ≥0∞) ≤ 13230852901581 := fun u => by exact_mod_cast hK0 u
  have hK1' : ∀ u, ((B 1 u).card : ℝ≥0∞) ≤ 3284781688591823 := fun u => by exact_mod_cast hK1 u
  have h := design_guarantee P 1 ν P0 Pθ γ B hB (two 13230852901581 3284781688591823)
    (by
      intro k hk u
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · exact hK0' u
      · exact hK1' u)
    (two ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞) q1)
    (by
      intro k hk u v hv
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · exact hq u v hv
      · exact hqf u v hv)
    (1 / 100) hq1
    σ hc off hoff ρ hmap m hm hmiss hmissm β hβ (9 / 10)
    (by simpa [Finset.sum_range_succ] using hπ)
    (r8Fixed : ℝ≥0∞) (two 325 1348) (fun _ => 0) (fun _ => 512)
    (by
      intro k hk u n p hp
      have : k = 0 := by omega
      subst this
      exact hch u n p hp)
    hSm hEm hSvm
    (two 13230852901581 (512 * (13230852901581 * ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞))))
    (two (13230852901581 * ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞))
      (512 * (13230852901581 * ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞))))
    le_rfl
    (by
      intro k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl)
    (by
      intro k hk
      have : k = 0 := by omega
      subst this
      simp)
    8965062971607962
    (by
      have h1 := ENNReal.coe_le_coe.2 r8_cost_arith
      rw [r8Fixed_eq]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, add_zero,
        two_zero, two_one]
      push_cast at h1 ⊢
      refine le_trans (le_of_eq ?_) h1
      ring)
  exact h

end TwoStage

/-- Shift space for the two-stage StackSlide chain. -/
abbrev R8U (M : ℕ) := ((ℝ × ℝ) × ℝ) × (Fin M → ℝ)

/-- Per-stage offset space for the two-stage StackSlide chain. -/
abbrev R8D (M : ℕ) := (ℝ × ℝ) × (Fin M → ℝ)

/-- The stage offsets of source `θ` (stage 0: frequency grid `δ0`, fd grid `n D1`; stage 1: `δ1`, `D1`). -/
noncomputable def r8Off {Θ : Type*} {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ)
    (hn : 0 < n) (M : ℕ) (θf θfd : Θ → ℝ) (X0 X1 : Θ → ℝ × ℝ → Fin M → ℝ) (θ : Θ) :
    ℕ → R8U M → R8D M :=
  two (fun u => stageOffset h0 (mul_pos (Nat.cast_pos.2 hn) hD1) M (θf θ) (θfd θ) (X0 θ) (proj0 u))
    (fun u => stageOffset h1 hD1 M (θf θ) (θfd θ) (X1 θ) (proj1 u))

/-- Their law (the same for every source). -/
noncomputable def r8Rho (δ0 δ1 D1 : ℝ) (n M : ℕ) : ℕ → Measure (R8D M) :=
  two (stageOffsetLaw δ0 (n * D1) M) (stageOffsetLaw δ1 D1 M)

lemma r8ShiftLaw_isProb {δ0 δ1 Lv : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hLv : 0 < Lv) (M : ℕ) :
    IsProbabilityMeasure (r8ShiftLaw δ0 δ1 Lv M) := by
  have i1 := cellUnif_Ico_isProb h0
  have i2 := cellUnif_Ico_isProb h1
  have i3 := cellUnif_Ico_isProb hLv
  have i4 : IsProbabilityMeasure (cellUnif volume (Ico (0 : ℝ) 1)) := cellUnif_Ico_isProb one_pos
  unfold r8ShiftLaw
  infer_instance

theorem r8_hoff {Θ : Type*} {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ) (hn : 0 < n)
    (M : ℕ) (θf θfd : Θ → ℝ) (X0 X1 : Θ → ℝ × ℝ → Fin M → ℝ) (hX0 : ∀ θ, Measurable (X0 θ))
    (hX1 : ∀ θ, Measurable (X1 θ)) (θ : Θ) (k : ℕ) :
    Measurable (r8Off h0 h1 hD1 n hn M θf θfd X0 X1 θ k) := by
  have hp0 : Measurable (@proj0 M) := (measurable_fst.prodMap measurable_id).prodMap measurable_id
  have hp1 : Measurable (@proj1 M) := (measurable_snd.prodMap measurable_id).prodMap measurable_id
  unfold r8Off two
  split_ifs
  · exact (measurable_stageOffset _ _ M _ _ _ (hX0 θ)).comp hp0
  · exact (measurable_stageOffset _ _ M _ _ _ (hX1 θ)).comp hp1

/-- **The offset-law hypothesis of `design_guarantee`, proved for the two-stage shift structure.** -/
theorem r8_hmap {Θ : Type*} {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ) (hn : 0 < n)
    (M : ℕ) (θf θfd : Θ → ℝ) (X0 X1 : Θ → ℝ × ℝ → Fin M → ℝ) (hX0 : ∀ θ, Measurable (X0 θ))
    (hX1 : ∀ θ, Measurable (X1 θ)) (θ : Θ) (k : ℕ) (hk : k ≤ 1) :
    (r8ShiftLaw δ0 δ1 (n * D1) M).map (r8Off h0 h1 hD1 n hn M θf θfd X0 X1 θ k) = r8Rho δ0 δ1 D1 n M k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact r8_offsets_stage0 h0 h1 hD1 n hn M (θf θ) (θfd θ) (X0 θ) (hX0 θ)
  · exact r8_offsets_stage1 h0 h1 hD1 n hn M (θf θ) (θfd θ) (X1 θ) (hX1 θ)

/-- **Two-stage StackSlide 1e16 design with its internal randomness**: size `≤ 0.01` for every shift value, power `≥ 0.9` for
every source (over data and shifts), expected H0 operations `≤ 8965062971607962`. -/
theorem r8_S2_1e16_full {N V Θ Cm : Type*} [MeasurableSpace N] [MeasurableSpace Cm]
    {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ) (hn : 0 < n) (M : ℕ)
    (P : RSearch (R8U M × N) V) (P0 : Measure N) [IsProbabilityMeasure P0]
    (Pθ : Θ → Cm → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    (γ : Measure Cm) [IsProbabilityMeasure γ]
    (B : ℕ → R8U M → Finset V) (hB : ∀ k u n, P.bank k (u, n) ⊆ B k u)
    (hK0 : ∀ u, (B 0 u).card ≤ 13230852901581) (hK1 : ∀ u, (B 1 u).card ≤ 3284781688591823)
    (q1 : ℝ≥0∞) (hq1 : (3284781688591823 : ℝ≥0∞) * q1 ≤ 1 / 100)
    (hq : ∀ u, ∀ v ∈ B 0 u, P0 {n | P.x 0 ≤ P.S 0 v (u, n)} ≤ ((48000000000047 / 10 ^ 17 : ℝ≥0) : ℝ≥0∞))
    (hqf : ∀ u, ∀ v ∈ B 1 u, P0 {n | P.x 1 ≤ P.S 1 v (u, n)} ≤ q1)
    -- the source's rule chain and the stage references (measurable functions of the shifts)
    (σ : Θ → ℕ → R8U M → V) (hc : ∀ θ u n, IsRChain P (fun k ω => σ θ k ω.1) 1 (u, n))
    (θf θfd : Θ → ℝ) (X0 X1 : Θ → ℝ × ℝ → Fin M → ℝ) (hX0 : ∀ θ, Measurable (X0 θ))
    (hX1 : ∀ θ, Measurable (X1 θ))
    -- per-stage misses as functions of the offsets, certified offset averages, c-average
    (m : Θ → Cm → ℕ → R8D M → ℝ≥0∞) (hm : ∀ θ c k, Measurable (m θ c k))
    (hmiss : ∀ θ c k, k ≤ 1 → ∀ u, Pθ θ c {n | P.S k (σ θ k u) (u, n) < P.x k} ≤
      m θ c k (r8Off h0 h1 hD1 n hn M θf θfd X0 X1 θ k u))
    (hmissm : ∀ θ k, k ≤ 1 → MeasurableSet {ω : R8U M × N | P.S k (σ θ k ω.1) ω < P.x k})
    (β : ℕ → Cm → ℝ≥0∞) (hβ : ∀ θ c k, k ≤ 1 → ∫⁻ d, m θ c k d ∂(r8Rho δ0 δ1 D1 n M k) ≤ β k c)
    (hπ : (9 / 10 : ℝ≥0∞) ≤ ∫⁻ c, (1 - (β 0 c + β 1 c)) ∂γ)
    (hch : ∀ u n, ∀ p ∈ P.bank 0 (u, n), (P.ch 0 (u, n) p).card ≤ 512)
    (hSm : ∀ k v, Measurable (P.S k v))
    (hEm : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞)) :
    (∀ u, P0 {n | (u, n) ∈ ralarm P 1} ≤ 1 / 100) ∧
    (∀ θ, (9 / 10 : ℝ≥0∞) ≤
      ∫⁻ c, ((r8ShiftLaw δ0 δ1 (n * D1) M).prod (Pθ θ c)) (ralarm P 1) ∂γ) ∧
    ∫⁻ ω, opCost P 1 (r8Fixed : ℝ≥0∞) (two 325 1348) (fun _ => 0) ω ∂((r8ShiftLaw δ0 δ1 (n * D1) M).prod P0)
      ≤ 8965062971607962 := by
  have hν := r8ShiftLaw_isProb h0 h1 (mul_pos (Nat.cast_pos.2 hn) hD1) M
  exact r8_S2_1e16 P (r8ShiftLaw δ0 δ1 (n * D1) M) P0 Pθ γ B hB hK0 hK1 q1 hq1 hq hqf σ hc
    (D := fun _ => R8D M) (r8Off h0 h1 hD1 n hn M θf θfd X0 X1)
    (r8_hoff h0 h1 hD1 n hn M θf θfd X0 X1 hX0 hX1) (r8Rho δ0 δ1 D1 n M)
    (r8_hmap h0 h1 hD1 n hn M θf θfd X0 X1 hX0 hX1) m hm hmiss hmissm β hβ hπ hch hSm hEm hSvm

end GwReach
