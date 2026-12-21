-- SPDX-License-Identifier: GPL-3.0-or-later
import Hitting.General

/-!
# Measure-theoretic version: free information in a general measurable space

The free information `F` takes values in an arbitrary measurable space `Φ` (for example amplitudes in `ℝⁿ`).
Under H0 it has law `μ0`; under H1 given `U = u` it has law `μ0.withDensity ρ_u` (any law `R_u ≪ μ0` with a
σ-finite `μ0` is of this form by Radon-Nikodym, and `ρ_u = dR_u/dμ0` is the likelihood ratio `LR_u`). Labels are
finite and independent as in `Hitting.Basic`. The prober must be measurable: for every history `h` and cell `c`,
the set of free-information values `f` with `P.next f h = c` is measurable.
-/

open MeasureTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Hitting

variable {N : ℕ} {Φ Y : Type*} [MeasurableSpace Φ] [Fintype Y] [DecidableEq Y]

/-- Measurability of a prober in the free information. -/
def Prober.IsMeasurable (P : Prober N Φ Y) : Prop := ∀ h c, MeasurableSet {f | P.next f h = c}

lemma measurableSet_history (P : Prober N Φ Y) (hP : P.IsMeasurable) (y : Fin N → Y) :
    ∀ (k : ℕ) (h : List (Fin N × Y)), MeasurableSet {f | history P f y k = h}
  | 0, h => by simp only [history]; exact MeasurableSet.const _
  | k + 1, h' => by
    have : {f | history P f y (k + 1) = h'} = ⋃ (h : List (Fin N × Y)), ⋃ (c : Fin N),
        (({f | history P f y k = h} ∩ {f | P.next f h = c}) ∩ {_f | h ++ [(c, y c)] = h'}) := by
      ext f
      simp only [history, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hf
        exact ⟨_, _, ⟨rfl, rfl⟩, hf⟩
      · rintro ⟨h, c, ⟨h1, h2⟩, h3⟩
        subst h1
        subst h2
        exact h3
    rw [this]
    exact MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun c =>
      ((measurableSet_history P hP y k h).inter (hP h c)).inter (MeasurableSet.const _)

lemma measurable_comp_history (P : Prober N Φ Y) (hP : P.IsMeasurable) (y : Fin N → Y) (k : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) (hψ : ∀ t, Measurable (fun f => ψ f t)) :
    Measurable (fun f => ψ f (history P f y k)) := by
  intro s hs
  have : (fun f => ψ f (history P f y k)) ⁻¹' s =
      ⋃ (h : List (Fin N × Y)), {f | history P f y k = h} ∩ (fun f => ψ f h) ⁻¹' s := by
    ext f
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hf; exact ⟨_, rfl, hf⟩
    · rintro ⟨h, h1, h2⟩; rw [h1]; exact h2
  rw [this]
  exact MeasurableSet.iUnion fun h => (measurableSet_history P hP y k h).inter (hψ h hs)

lemma measurableSet_hit (P : Prober N Φ Y) (hP : P.IsMeasurable) (y : Fin N → Y) (u : Fin N) (C : ℕ) :
    MeasurableSet {f | u ∈ probed P f y C} := by
  have : {f | u ∈ probed P f y C} = ⋃ (k : ℕ), ⋃ (h : List (Fin N × Y)),
      ({_f | k < C} ∩ ({f | history P f y k = h} ∩ {f | P.next f h = u})) := by
    ext f
    simp only [probed, cellAt, mem_image, mem_range, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨k, hk, hku⟩; exact ⟨k, _, hk, rfl, hku⟩
    · rintro ⟨k, h, hk, h1, h2⟩; exact ⟨k, hk, by rw [h1]; exact h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun h =>
    (MeasurableSet.const _).inter ((measurableSet_history P hP y k h).inter (hP h u))

/-- Hit probability given `U = u, F = f` (it does not depend on the planted label law). -/
noncomputable def gM (P : Prober N Φ Y) (Q0 : Y → ℝ) (C : ℕ) (u : Fin N) (f : Φ) : ℝ :=
  ∑ y, nullLaw Q0 y * (if u ∈ probed P f y C then 1 else 0)

lemma gM_measurable (P : Prober N Φ Y) (hP : P.IsMeasurable) (Q0 : Y → ℝ) (C : ℕ) (u : Fin N) :
    Measurable (gM P Q0 C u) := by
  unfold gM
  refine Finset.measurable_sum _ fun y _ => Measurable.const_mul ?_ _
  exact Measurable.ite (measurableSet_hit P hP y u C) measurable_const measurable_const

lemma gM_nonneg (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : IsPMF Q0) (C : ℕ) (u : Fin N) (f : Φ) :
    0 ≤ gM P Q0 C u f :=
  sum_nonneg fun y _ => mul_nonneg (nullLaw_nonneg Q0 hQ0.1 y) (by split_ifs <;> norm_num)

lemma gM_le_one (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : IsPMF Q0) (C : ℕ) (u : Fin N) (f : Φ) :
    gM P Q0 C u f ≤ 1 := by
  calc gM P Q0 C u f ≤ ∑ y : Fin N → Y, nullLaw Q0 y := by
        refine sum_le_sum fun y _ => ?_
        have := nullLaw_nonneg Q0 hQ0.1 y
        split_ifs <;> simp [this]
    _ = 1 := sum_nullLaw Q0 hQ0.2

lemma sum_gM_le (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : IsPMF Q0) (C : ℕ) (f : Φ) :
    ∑ u, gM P Q0 C u f ≤ C := by
  have : ∑ u, gM P Q0 C u f = ∑ y, nullLaw Q0 y * ((probed P f y C).card : ℝ) := by
    unfold gM
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    congr 1
    simp
  rw [this]
  calc ∑ y, nullLaw Q0 y * ((probed P f y C).card : ℝ) ≤ ∑ y : Fin N → Y, nullLaw Q0 y * C :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card_probed_le P f y C)
          (nullLaw_nonneg Q0 hQ0.1 y)
    _ = C := by rw [← sum_mul, sum_nullLaw Q0 hQ0.2, one_mul]

lemma hit_given_eqM (P : Prober N Φ Y) (Q0 Q1 : Y → ℝ) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ)
    (u : Fin N) (f : Φ) :
    ∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0) = gM P Q0 C u f :=
  sum_labelLaw_eq Q0 Q1 hQ0.2 hQ1.2 u _ fun y z => by simp only [mem_probed_update_iff]

/-- The H1 law of `F` given `U = u`. -/
noncomputable def lawM (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) (u : Fin N) : Measure Φ :=
  μ0.withDensity (fun f => (ρ u f : ℝ≥0∞))

/-- P1(hit) with free information in a general measurable space. -/
noncomputable def hitProbM (P : Prober N Φ Y) (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) (Q0 Q1 : Y → ℝ)
    (C : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0)) ∂(lawM μ0 ρ u)

/-- P1(LR_U(F) ≥ l). -/
noncomputable def tailProbM (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) (l : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∫ f, (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) ∂(lawM μ0 ρ u)

variable (P : Prober N Φ Y) (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) (Q0 Q1 : Y → ℝ)

lemma integrable_rho_mul (hρ : ∀ u, Measurable (ρ u)) (hρi : ∀ u, Integrable (fun f => (ρ u f : ℝ)) μ0)
    (u : Fin N) (g : Φ → ℝ) (hg : Measurable g) (hg0 : ∀ f, 0 ≤ g f) (hg1 : ∀ f, g f ≤ 1) :
    Integrable (fun f => (ρ u f : ℝ) * g f) μ0 := by
  refine (hρi u).mono' ((((hρ u).coe_nnreal_real).mul hg).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun f => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hg0 f))]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg _) (hg1 f)

lemma hitProbM_eq (hρ : ∀ u, Measurable (ρ u)) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) :
    hitProbM P μ0 ρ Q0 Q1 C = (N : ℝ)⁻¹ * ∑ u, ∫ f, (ρ u f : ℝ) * gM P Q0 C u f ∂μ0 := by
  unfold hitProbM lawM
  congr 1
  refine sum_congr rfl fun u _ => ?_
  simp only [hit_given_eqM P Q0 Q1 hQ0 hQ1]
  rw [integral_withDensity_eq_integral_smul (hρ u)]
  rfl

lemma topSum_le_sum (C : ℕ) (a : Fin N → ℝ) (ha : ∀ u, 0 ≤ a u) : topSum C a ≤ ∑ u, a u := by
  unfold topSum
  refine sup'_le _ _ fun s _ => sum_le_sum_of_subset_of_nonneg (subset_univ s) fun u _ _ => ha u

lemma measurable_topSum (hρ : ∀ u, Measurable (ρ u)) (C : ℕ) :
    Measurable (fun f => topSum C (fun u => (ρ u f : ℝ))) := by
  have := Finset.measurable_sup' (s := (univ : Finset (Fin N)).powerset.filter (fun s => s.card ≤ C))
    ⟨∅, by simp⟩ (f := fun s (f : Φ) => ∑ u ∈ s, (ρ u f : ℝ))
    (fun s _ => Finset.measurable_sum _ fun u _ => (hρ u).coe_nnreal_real)
  convert this using 1
  funext f
  rw [topSum]
  exact (Finset.apply_sup'_eq_sup'_comp (f := fun s (f' : Φ) => ∑ u ∈ s, (ρ u f' : ℝ)) _
    (fun g : Φ → ℝ => g f) (fun _ _ => rfl)).symm

/-- **B2** (measure-theoretic). P1(hit) ≤ E_{μ0}[sum of the C largest LR_u(F)] / N. -/
theorem hitProbM_le_topSum (hP : P.IsMeasurable) (hρ : ∀ u, Measurable (ρ u))
    (hρi : ∀ u, Integrable (fun f => (ρ u f : ℝ)) μ0) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) :
    hitProbM P μ0 ρ Q0 Q1 C ≤ (N : ℝ)⁻¹ * ∫ f, topSum C (fun u => (ρ u f : ℝ)) ∂μ0 := by
  rw [hitProbM_eq P μ0 ρ Q0 Q1 hρ hQ0 hQ1 C]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : ∀ u ∈ (univ : Finset (Fin N)), Integrable (fun f => (ρ u f : ℝ) * gM P Q0 C u f) μ0 :=
    fun u _ => integrable_rho_mul μ0 ρ hρ hρi u _ (gM_measurable P hP Q0 C u) (gM_nonneg P Q0 hQ0 C u)
      (gM_le_one P Q0 hQ0 C u)
  rw [← integral_finsetSum _ hint]
  have htopi : Integrable (fun f => topSum C (fun u => (ρ u f : ℝ))) μ0 := by
    refine (integrable_finsetSum univ fun u _ => hρi u).mono'
      (measurable_topSum ρ hρ C).aestronglyMeasurable (Filter.Eventually.of_forall fun f => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (topSum_nonneg C _)]
    simpa using topSum_le_sum C (fun u => (ρ u f : ℝ)) (fun u => NNReal.coe_nonneg _)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun f => ?_) htopi
    (Filter.Eventually.of_forall fun f => ?_)
  · exact sum_nonneg fun u _ => mul_nonneg (NNReal.coe_nonneg _) (gM_nonneg P Q0 hQ0 C u f)
  · exact sum_mul_le_topSum C _ _ (fun u => NNReal.coe_nonneg _) (gM_nonneg P Q0 hQ0 C · f)
      (gM_le_one P Q0 hQ0 C · f) (sum_gM_le P Q0 hQ0 C f)

/-- **B3** (measure-theoretic). For every `l ≥ 0`: P1(hit) ≤ P1(LR_U(F) ≥ l) + C l / N. -/
theorem hitProbM_le_tail [IsProbabilityMeasure μ0] (hP : P.IsMeasurable) (hρ : ∀ u, Measurable (ρ u))
    (hρi : ∀ u, Integrable (fun f => (ρ u f : ℝ)) μ0) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) (l : ℝ)
    (hl : 0 ≤ l) :
    hitProbM P μ0 ρ Q0 Q1 C ≤ tailProbM μ0 ρ l + C * l / N := by
  rw [hitProbM_eq P μ0 ρ Q0 Q1 hρ hQ0 hQ1 C]
  have htail : tailProbM μ0 ρ l = (N : ℝ)⁻¹ *
      ∑ u, ∫ f, (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) ∂μ0 := by
    unfold tailProbM lawM
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [integral_withDensity_eq_integral_smul (hρ u)]
    rfl
  rw [htail]
  have hCl : (C : ℝ) * l / N = (N : ℝ)⁻¹ * (C * l) := by rw [div_eq_inv_mul]
  rw [hCl, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hind : ∀ u, Measurable (fun f => if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) := fun u =>
    Measurable.ite (measurableSet_le measurable_const (hρ u).coe_nnreal_real) measurable_const
      measurable_const
  have hint1 : ∀ u ∈ (univ : Finset (Fin N)), Integrable (fun f => (ρ u f : ℝ) * gM P Q0 C u f) μ0 :=
    fun u _ => integrable_rho_mul μ0 ρ hρ hρi u _ (gM_measurable P hP Q0 C u) (gM_nonneg P Q0 hQ0 C u)
      (gM_le_one P Q0 hQ0 C u)
  have hint2 : ∀ u ∈ (univ : Finset (Fin N)),
      Integrable (fun f => (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0)) μ0 :=
    fun u _ => integrable_rho_mul μ0 ρ hρ hρi u _ (hind u) (fun f => by split_ifs <;> norm_num)
      (fun f => by split_ifs <;> norm_num)
  rw [← integral_finsetSum _ hint1, ← integral_finsetSum _ hint2]
  have hconst : ∫ f, (∑ u, (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) + C * l) ∂μ0 =
      ∫ f, ∑ u, (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) ∂μ0 + C * l := by
    rw [integral_add (integrable_finsetSum _ hint2) (integrable_const _)]
    simp
  rw [← hconst]
  refine integral_mono (integrable_finsetSum _ hint1)
    ((integrable_finsetSum _ hint2).add (integrable_const _)) fun f => ?_
  have key : ∀ u, (ρ u f : ℝ) * gM P Q0 C u f ≤
      (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) + l * gM P Q0 C u f := by
    intro u
    have hg0 := gM_nonneg P Q0 hQ0 C u f
    have hg1 := gM_le_one P Q0 hQ0 C u f
    have hr := NNReal.coe_nonneg (ρ u f)
    split_ifs with h
    · nlinarith
    · rw [not_le] at h; nlinarith
  have hsum := sum_gM_le P Q0 hQ0 C f
  calc ∑ u, (ρ u f : ℝ) * gM P Q0 C u f
      ≤ ∑ u, ((ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) + l * gM P Q0 C u f) :=
        sum_le_sum fun u _ => key u
    _ = ∑ u, (ρ u f : ℝ) * (if l ≤ (ρ u f : ℝ) then (1 : ℝ) else 0) + l * ∑ u, gM P Q0 C u f := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by nlinarith

/-- E1[ψ(F, transcript)], free information in a general measurable space. -/
noncomputable def E1testM (P : Prober N Φ Y) (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) (Q0 Q1 : Y → ℝ)
    (C : ℕ) (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C)) ∂(lawM μ0 ρ u)

/-- E0[ψ(F, transcript)], free information in a general measurable space. -/
noncomputable def E0testM (P : Prober N Φ Y) (μ0 : Measure Φ) (Q0 : Y → ℝ) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  ∫ f, (∑ y, nullLaw Q0 y * ψ f (history P f y C)) ∂μ0

/-- Total variation between the H1 law of `F` (density `N⁻¹ ∑ ρ_u` w.r.t. `μ0`) and `μ0`. -/
noncomputable def tvM (μ0 : Measure Φ) (ρ : Fin N → Φ → ℝ≥0) : ℝ :=
  (1 / 2) * ∫ f, |(N : ℝ)⁻¹ * ∑ u, (ρ u f : ℝ) - 1| ∂μ0

/-- **B4** (measure-theoretic). Any measurable test `ψ ∈ [0,1]` of the free information and the transcript of
`C` probes satisfies E1[ψ] − E0[ψ] ≤ TV(law of F under H1, μ0) + P1(hit). -/
theorem test_advantageM_le [IsProbabilityMeasure μ0] (hN : 0 < N) (hP : P.IsMeasurable)
    (hρ : ∀ u, Measurable (ρ u)) (hρi : ∀ u, Integrable (fun f => (ρ u f : ℝ)) μ0)
    (hρ1 : ∀ u, ∫ f, (ρ u f : ℝ) ∂μ0 = 1) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) (hψm : ∀ t, Measurable (fun f => ψ f t))
    (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) :
    E1testM P μ0 ρ Q0 Q1 C ψ - E0testM P μ0 Q0 C ψ ≤ tvM μ0 ρ + hitProbM P μ0 ρ Q0 Q1 C := by
  set φ : Φ → ℝ := fun f => ∑ y, nullLaw Q0 y * ψ f (history P f y C) with hφ
  have hφm : Measurable φ := Finset.measurable_sum _ fun y _ =>
    (measurable_comp_history P hP y C ψ hψm).const_mul _
  have hφ0 : ∀ f, 0 ≤ φ f := fun f =>
    sum_nonneg fun y _ => mul_nonneg (nullLaw_nonneg Q0 hQ0.1 y) (hψ0 _ _)
  have hφ1 : ∀ f, φ f ≤ 1 := fun f => by
    calc φ f ≤ ∑ y : Fin N → Y, nullLaw Q0 y :=
          sum_le_sum fun y _ => mul_le_of_le_one_right (nullLaw_nonneg Q0 hQ0.1 y) (hψ1 _ _)
      _ = 1 := sum_nullLaw Q0 hQ0.2
  -- pointwise split: E[ψ | u, f] ≤ g(u, f) + φ(f)
  have key : ∀ u f, ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C) ≤ gM P Q0 C u f + φ f := by
    intro u f
    let H : (Fin N → Y) → ℝ := fun y => if u ∈ probed P f y C then 0 else ψ f (history P f y C)
    have hH : ∀ y z, H (Function.update y u z) = H y := by
      intro y z
      simp only [H, mem_probed_update_iff]
      split_ifs with h
      · rfl
      · rw [history_update_of_not_mem' P f y u z C h]
    have hsplit : ∀ y, ψ f (history P f y C) ≤ (if u ∈ probed P f y C then 1 else 0) + H y := by
      intro y
      simp only [H]
      split_ifs
      · simpa using hψ1 f _
      · simp
    have hHle : ∀ y, H y ≤ ψ f (history P f y C) := by
      intro y; simp only [H]; split_ifs
      · exact hψ0 _ _
      · exact le_rfl
    calc ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C)
        ≤ ∑ y, labelLaw Q0 Q1 u y * ((if u ∈ probed P f y C then 1 else 0) + H y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsplit y)
            (labelLaw_nonneg Q0 Q1 hQ0.1 hQ1.1 u y)
      _ = gM P Q0 C u f + ∑ y, nullLaw Q0 y * H y := by
          simp only [mul_add, sum_add_distrib]
          rw [hit_given_eqM P Q0 Q1 hQ0 hQ1, sum_labelLaw_eq Q0 Q1 hQ0.2 hQ1.2 u H hH]
      _ ≤ gM P Q0 C u f + φ f := by
          have hle : ∑ y, nullLaw Q0 y * H y ≤ φ f :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hHle y) (nullLaw_nonneg Q0 hQ0.1 y)
          linarith
  have hA0 : ∀ u f, 0 ≤ ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C) := fun u f =>
    sum_nonneg fun y _ => mul_nonneg (labelLaw_nonneg Q0 Q1 hQ0.1 hQ1.1 u y) (hψ0 _ _)
  have hig : ∀ u, Integrable (fun f => (ρ u f : ℝ) * gM P Q0 C u f) μ0 := fun u =>
    integrable_rho_mul μ0 ρ hρ hρi u _ (gM_measurable P hP Q0 C u) (gM_nonneg P Q0 hQ0 C u)
      (gM_le_one P Q0 hQ0 C u)
  have hiφ : ∀ u, Integrable (fun f => (ρ u f : ℝ) * φ f) μ0 := fun u =>
    integrable_rho_mul μ0 ρ hρ hρi u φ hφm hφ0 hφ1
  -- Step 1: E1 ≤ P1(hit) + N⁻¹ ∑_u ∫ ρ_u φ
  have hE1 : E1testM P μ0 ρ Q0 Q1 C ψ ≤
      hitProbM P μ0 ρ Q0 Q1 C + (N : ℝ)⁻¹ * ∑ u, ∫ f, (ρ u f : ℝ) * φ f ∂μ0 := by
    rw [hitProbM_eq P μ0 ρ Q0 Q1 hρ hQ0 hQ1 C, ← mul_add, ← sum_add_distrib]
    unfold E1testM lawM
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum fun u _ => ?_
    rw [integral_withDensity_eq_integral_smul (hρ u), ← integral_add (hig u) (hiφ u)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun f => ?_) ((hig u).add (hiφ u))
      (Filter.Eventually.of_forall fun f => ?_)
    · exact mul_nonneg (NNReal.coe_nonneg _) (hA0 u f)
    · show (ρ u f : ℝ) * _ ≤ (ρ u f : ℝ) * gM P Q0 C u f + (ρ u f : ℝ) * φ f
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (key u f) (NNReal.coe_nonneg _)
  -- Step 2: the mixture density
  set ρb : Φ → ℝ := fun f => (N : ℝ)⁻¹ * ∑ u, (ρ u f : ℝ) with hρb
  have hρbi : Integrable ρb μ0 := (integrable_finsetSum univ fun u _ => hρi u).const_mul _
  have hρb1 : ∫ f, ρb f ∂μ0 = 1 := by
    simp only [hρb]
    rw [integral_const_mul, integral_finsetSum _ fun u _ => hρi u]
    simp only [hρ1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hmixφ : (N : ℝ)⁻¹ * ∑ u, ∫ f, (ρ u f : ℝ) * φ f ∂μ0 = ∫ f, ρb f * φ f ∂μ0 := by
    rw [← integral_finsetSum _ fun u _ => hiφ u, ← integral_const_mul]
    congr 1
    funext f
    simp only [hρb, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  have hφi : Integrable φ μ0 := by
    refine (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun f => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 f)]
    exact hφ1 f
  have hρbφi : Integrable (fun f => ρb f * φ f) μ0 := by
    have := integrable_finsetSum univ fun u _ => hiφ u
    refine (this.const_mul (N : ℝ)⁻¹).congr (Filter.Eventually.of_forall fun f => ?_)
    simp only [hρb, sum_mul, mul_sum, Finset.sum_apply]
    refine sum_congr rfl fun u _ => ?_
    ring
  have hsub : Integrable (fun f => ρb f - 1) μ0 := hρbi.sub (integrable_const 1)
  have habsi : Integrable (fun f => |ρb f - 1|) μ0 := hsub.abs
  -- Step 3: ∫ ρb φ - ∫ φ ≤ TV
  have hstep3 : ∫ f, ρb f * φ f ∂μ0 - ∫ f, φ f ∂μ0 ≤ tvM μ0 ρ := by
    rw [← integral_sub hρbφi hφi]
    have hrhs : tvM μ0 ρ = ∫ f, ((1 / 2) * |ρb f - 1| + (1 / 2) * (ρb f - 1)) ∂μ0 := by
      rw [integral_add (habsi.const_mul _) (hsub.const_mul _),
        integral_const_mul, integral_const_mul, integral_sub hρbi (integrable_const 1), hρb1]
      simp [tvM, hρb]
    rw [hrhs]
    refine integral_mono (hρbφi.sub hφi) ((habsi.const_mul _).add (hsub.const_mul _)) fun f => ?_
    have h1 : |φ f - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hφ0 f], by linarith [hφ1 f]⟩
    have h2 : (ρb f - 1) * (φ f - 1 / 2) ≤ |ρb f - 1| * (1 / 2) :=
      calc (ρb f - 1) * (φ f - 1 / 2) ≤ |(ρb f - 1) * (φ f - 1 / 2)| := le_abs_self _
        _ = |ρb f - 1| * |φ f - 1 / 2| := abs_mul _ _
        _ ≤ |ρb f - 1| * (1 / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    show ρb f * φ f - φ f ≤ 1 / 2 * |ρb f - 1| + 1 / 2 * (ρb f - 1)
    nlinarith
  have hE0 : E0testM P μ0 Q0 C ψ = ∫ f, φ f ∂μ0 := rfl
  rw [hmixφ] at hE1
  linarith

/-- **B1** (measure-theoretic). Uninformative free information (`ρ_u ≡ 1`, i.e. every `R_u = μ0`):
P1(hit) ≤ C / N. -/
theorem hitProbM_le_of_uninformative [IsProbabilityMeasure μ0] (hP : P.IsMeasurable)
    (hρ : ∀ u f, ρ u f = 1) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) :
    hitProbM P μ0 ρ Q0 Q1 C ≤ C / N := by
  have hρm : ∀ u, Measurable (ρ u) := fun u => by
    have : ρ u = fun _ => 1 := funext (hρ u)
    rw [this]; exact measurable_const
  rw [hitProbM_eq P μ0 ρ Q0 Q1 hρm hQ0 hQ1 C, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [hρ, NNReal.coe_one, one_mul]
  have hint : ∀ u ∈ (univ : Finset (Fin N)), Integrable (gM P Q0 C u) μ0 := fun u _ => by
    refine (integrable_const (1 : ℝ)).mono' (gM_measurable P hP Q0 C u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun f => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gM_nonneg P Q0 hQ0 C u f)]
    exact gM_le_one P Q0 hQ0 C u f
  rw [← integral_finsetSum _ hint]
  calc ∫ f, ∑ u, gM P Q0 C u f ∂μ0 ≤ ∫ _f, (C : ℝ) ∂μ0 :=
        integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun f => sum_gM_le P Q0 hQ0 C f
    _ = C := by simp

/-! ## Arbitrary laws `R_u ≪ μ0` (Radon-Nikodym) -/

/-- NNReal version of the Radon-Nikodym derivative `dR_u/dμ0`. -/
noncomputable def rnDensity (R : Fin N → Measure Φ) (μ0 : Measure Φ) (u : Fin N) (f : Φ) : ℝ≥0 :=
  ((R u).rnDeriv μ0 f).toNNReal

lemma lawM_rnDensity (R : Fin N → Measure Φ) [∀ u, IsFiniteMeasure (R u)] [SigmaFinite μ0]
    (hac : ∀ u, R u ≪ μ0) (u : Fin N) : lawM μ0 (rnDensity R μ0) u = R u := by
  unfold lawM rnDensity
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq (R u) μ0 (hac u)]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top (R u) μ0] with f hf
  exact ENNReal.coe_toNNReal hf.ne

lemma measurable_rnDensity (R : Fin N → Measure Φ) (u : Fin N) : Measurable (rnDensity R μ0 u) :=
  (Measure.measurable_rnDeriv (R u) μ0).ennreal_toNNReal

lemma integrable_rnDensity (R : Fin N → Measure Φ) [∀ u, IsFiniteMeasure (R u)] [SigmaFinite μ0]
    (hac : ∀ u, R u ≪ μ0) (u : Fin N) :
    Integrable (fun f => (rnDensity R μ0 u f : ℝ)) μ0 := by
  show Integrable (fun f => ((R u).rnDeriv μ0 f).toReal) μ0
  have := (integrable_toReal_rnDeriv_mul_iff (hac u) (f := fun _ => (1 : ℝ))).2
    (integrable_const _)
  simpa using this

/-- **B2** for arbitrary laws `R_u ≪ μ0`: P1(hit) ≤ E_{μ0}[sum of the C largest dR_u/dμ0(F)] / N. -/
theorem hit_le_topSum_rn [IsProbabilityMeasure μ0] (R : Fin N → Measure Φ)
    [∀ u, IsProbabilityMeasure (R u)] (hac : ∀ u, R u ≪ μ0) (hP : P.IsMeasurable) (hQ0 : IsPMF Q0)
    (hQ1 : IsPMF Q1) (C : ℕ) :
    (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0)) ∂(R u) ≤
      (N : ℝ)⁻¹ * ∫ f, topSum C (fun u => ((R u).rnDeriv μ0 f).toReal) ∂μ0 := by
  have h := hitProbM_le_topSum P μ0 (rnDensity R μ0) Q0 Q1 hP (measurable_rnDensity μ0 R)
    (integrable_rnDensity μ0 R hac) hQ0 hQ1 C
  unfold hitProbM at h
  simp only [lawM_rnDensity μ0 R hac] at h
  exact h

/-- **B3** for arbitrary laws `R_u ≪ μ0`: P1(hit) ≤ P1(dR_U/dμ0(F) ≥ l) + C l / N. -/
theorem hit_le_tail_rn [IsProbabilityMeasure μ0] (R : Fin N → Measure Φ)
    [∀ u, IsProbabilityMeasure (R u)] (hac : ∀ u, R u ≪ μ0) (hP : P.IsMeasurable) (hQ0 : IsPMF Q0)
    (hQ1 : IsPMF Q1) (C : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0)) ∂(R u) ≤
      (N : ℝ)⁻¹ * ∑ u, ∫ f, (if l ≤ ((R u).rnDeriv μ0 f).toReal then (1 : ℝ) else 0) ∂(R u)
        + C * l / N := by
  have h := hitProbM_le_tail P μ0 (rnDensity R μ0) Q0 Q1 hP (measurable_rnDensity μ0 R)
    (integrable_rnDensity μ0 R hac) hQ0 hQ1 C l hl
  unfold hitProbM tailProbM at h
  simp only [lawM_rnDensity μ0 R hac] at h
  exact h

/-- **B4** for arbitrary laws `R_u ≪ μ0`: E1[ψ] − E0[ψ] ≤ TV(R̄, μ0) + P1(hit), with
TV(R̄, μ0) = ½ ∫ |N⁻¹ ∑_u dR_u/dμ0 − 1| dμ0. -/
theorem test_advantage_rn [IsProbabilityMeasure μ0] (R : Fin N → Measure Φ)
    [∀ u, IsProbabilityMeasure (R u)] (hac : ∀ u, R u ≪ μ0) (hN : 0 < N) (hP : P.IsMeasurable)
    (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) (ψ : Φ → List (Fin N × Y) → ℝ)
    (hψm : ∀ t, Measurable (fun f => ψ f t)) (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) :
    (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C)) ∂(R u)
      - ∫ f, (∑ y, nullLaw Q0 y * ψ f (history P f y C)) ∂μ0 ≤
      (1 / 2) * ∫ f, |(N : ℝ)⁻¹ * ∑ u, ((R u).rnDeriv μ0 f).toReal - 1| ∂μ0 +
      (N : ℝ)⁻¹ * ∑ u, ∫ f, (∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0)) ∂(R u) := by
  have hρ1 : ∀ u, ∫ f, (rnDensity R μ0 u f : ℝ) ∂μ0 = 1 := fun u => by
    show ∫ f, ((R u).rnDeriv μ0 f).toReal ∂μ0 = 1
    rw [Measure.integral_toReal_rnDeriv (hac u)]
    simp
  have h := test_advantageM_le P μ0 (rnDensity R μ0) Q0 Q1 hN hP (measurable_rnDensity μ0 R)
    (integrable_rnDensity μ0 R hac) hρ1 hQ0 hQ1 C ψ hψm hψ0 hψ1
  unfold E1testM E0testM tvM hitProbM at h
  simp only [lawM_rnDensity μ0 R hac] at h
  exact h

end Hitting
