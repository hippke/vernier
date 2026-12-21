-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: the oracle power `Q4 α λ` of Q7 is the power of the level-α chi2_4 test at noncentrality λ.

* `np_lintegral`: the Neyman–Pearson inequality in `ℝ≥0∞` for a test region on which the likelihood
 ratio is above a finite constant `c` and below `c` off it.
* `oracle_le_lmix`: every test `ψ` of `N(0, I_D)` has `π`-averaged power
 `≤ (∫⁻ Lmix π · 1{|y|² > t} dN(0,I_D)).toReal` if its size is `≤ P(|Y|² > t)` and `π` is invariant
 under all reflections (the mixture LR is then radial and non-decreasing, `Radial.lean`).
* `Q4_le_Qtail`: `Q4 α λ ≤ Qtail t λ = P(ncx2_4(λ) > t)` whenever `α ≤ chiSf 1 t = P(chi2_4 > t)`.
* `Qtail_le_Q4`, `Q4_eq_Qtail`: equality when `α = P(chi2_4 > t)` (the chi2_4 test attains it).
* `exists_tAlpha`: for `0 < α ≤ 1` there is `t_α ≥ 0` with `P(chi2_4 > t_α) = α`.
-/
import GwQ9.Radial
import GwQ4.Gauss

noncomputable section

namespace GwQ9

open MeasureTheory ProbabilityTheory Finset TauCeti GwQ7 GwQ1 Set
open scoped ENNReal NNReal

variable {D : ℕ}

/-! ## The Neyman–Pearson inequality in `ℝ≥0∞` -/

theorem np_lintegral {X : Type*} [MeasurableSpace X] (γ : Measure X) (L Ψ Φ : X → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (hΨ1 : ∀ x, Ψ x ≤ 1) (hΨm : Measurable Ψ) (hΦm : Measurable Φ)
    (hΦ : ∀ x, (Φ x = 1 ∧ c ≤ L x) ∨ (Φ x = 0 ∧ L x ≤ c))
    (hsize : ∫⁻ x, Ψ x ∂γ ≤ ∫⁻ x, Φ x ∂γ) (hfin : ∫⁻ x, Φ x ∂γ ≠ ∞) :
    ∫⁻ x, L x * Ψ x ∂γ ≤ ∫⁻ x, L x * Φ x ∂γ := by
  have hpt : ∀ x, L x * Ψ x + c * Φ x ≤ L x * Φ x + c * Ψ x := by
    intro x
    rcases hΦ x with ⟨h1, hcL⟩ | ⟨h0, hLc⟩
    · rw [h1]
      obtain ⟨e, he⟩ : ∃ e, L x = c + e := ⟨L x - c, (add_tsub_cancel_of_le hcL).symm⟩
      rw [he]
      have heΨ : e * Ψ x ≤ e := mul_le_of_le_one_right' (hΨ1 x)
      calc (c + e) * Ψ x + c * 1 = c * Ψ x + e * Ψ x + c := by ring
        _ ≤ c * Ψ x + e + c := by gcongr
        _ = (c + e) * 1 + c * Ψ x := by ring
    · rw [h0, mul_zero, mul_zero, add_zero, zero_add]
      gcongr
  have hint := lintegral_mono (μ := γ) hpt
  rw [lintegral_add_right _ (hΦm.const_mul c), lintegral_add_right _ (hΨm.const_mul c),
    lintegral_const_mul c hΦm, lintegral_const_mul c hΨm] at hint
  have h2 : ∫⁻ x, L x * Φ x ∂γ + c * ∫⁻ x, Ψ x ∂γ ≤ ∫⁻ x, L x * Φ x ∂γ + c * ∫⁻ x, Φ x ∂γ := by
    gcongr
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hc hfin) (hint.trans h2)

/-! ## Oracle tests as likelihood-ratio integrals -/

lemma lintegral_test_le_one {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) :
    ∫⁻ x, ENNReal.ofReal (ψ x) ∂P ≤ 1 := by
  calc ∫⁻ x, ENNReal.ofReal (ψ x) ∂P ≤ ∫⁻ _, 1 ∂P :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (hψ.2 x).2
    _ = 1 := by simp

lemma ofReal_integral_test {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {ψ : X → ℝ} (hψ : IsStatisticalTest ψ) :
    ENNReal.ofReal (∫ x, ψ x ∂P) = ∫⁻ x, ENNReal.ofReal (ψ x) ∂P := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hψ.2 y).1)
    hψ.1.aestronglyMeasurable, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_test_le_one P hψ))]

/-- Power of an oracle test as a likelihood-ratio integral under `N(0, I_D)`. -/
lemma ofReal_power (m : Fin D → ℝ) {ψ : (Fin D → ℝ) → ℝ} (hψ : IsStatisticalTest ψ) :
    ENNReal.ofReal (∫ y, ψ y ∂gaussVec m) =
      ∫⁻ y, ENNReal.ofReal (oracleLik m y) * ENNReal.ofReal (ψ y) ∂gaussC D := by
  rw [ofReal_integral_test _ hψ, (gaussVec_hasDensity m).lintegral_eq]

/-- A Bochner integral of a non-negative function is at most its lower Lebesgue integral. -/
lemma integral_le_toReal_lintegral {X : Type*} [MeasurableSpace X] (π : Measure X) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) : ∫ x, f x ∂π ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂π).toReal := by
  by_cases hi : Integrable f π
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hi.aestronglyMeasurable]
  · rw [integral_undef hi]; exact ENNReal.toReal_nonneg

theorem measurable_nsq : Measurable (nsq : (Fin D → ℝ) → ℝ) := by
  unfold nsq
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

/-- Tonelli: the `π`-average of `∫ h · L_m dN(0,I)` is `∫ h · Lmix π dN(0,I)`. -/
lemma lintegral_mix (π : Measure (Fin D → ℝ)) [SFinite π] (h : (Fin D → ℝ) → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ m, ∫⁻ y, ENNReal.ofReal (oracleLik m y) * h y ∂gaussC D ∂π =
      ∫⁻ y, Lmix π y * h y ∂gaussC D := by
  have hmeas : Measurable (Function.uncurry fun (m y : Fin D → ℝ) =>
      ENNReal.ofReal (oracleLik m y) * h y) :=
    (continuous_oracleLik2.measurable.ennreal_ofReal).mul (hh.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  rw [lintegral_mul_const _ (measurable_oracleLik_left y).ennreal_ofReal]
  rfl

/-- **Neyman–Pearson bound for a reflection-invariant amplitude prior.** -/
theorem oracle_le_lmix (π : Measure (Fin D → ℝ)) [IsProbabilityMeasure π]
    (hπ : ∀ v, π.map (refl v) = π) (y0 : Fin D → ℝ) (t : ℝ) (hy0 : nsq y0 = t)
    {ψ : (Fin D → ℝ) → ℝ} (hψ : IsStatisticalTest ψ)
    (hsize : ENNReal.ofReal (∫ y, ψ y ∂gaussC D) ≤ gaussC D {y | t < nsq y}) :
    ∫ m, (∫ y, ψ y ∂gaussVec m) ∂π ≤
      (∫⁻ y, Lmix π y * {y | t < nsq y}.indicator 1 y ∂gaussC D).toReal := by
  set S : Set (Fin D → ℝ) := {y | t < nsq y} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_nsq
  refine (integral_le_toReal_lintegral π _ fun m => integral_nonneg fun y => (hψ.2 y).1).trans ?_
  have hfin : ∫⁻ y, Lmix π y * S.indicator 1 y ∂gaussC D ≠ ∞ := by
    rw [← lintegral_mix π _ (measurable_one.indicator hSm)]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ m, ∫⁻ y, ENNReal.ofReal (oracleLik m y) * S.indicator 1 y ∂gaussC D ∂π
        ≤ ∫⁻ _, 1 ∂π := by
          refine lintegral_mono fun m => ?_
          rw [← (gaussVec_hasDensity m).lintegral_eq, lintegral_indicator_one hSm]
          exact prob_le_one
      _ = 1 := by simp
  refine ENNReal.toReal_mono hfin ?_
  simp_rw [ofReal_power (hψ := hψ)]
  rw [lintegral_mix π _ hψ.1.ennreal_ofReal]
  refine np_lintegral (gaussC D) (Lmix π) _ _ (Lmix π y0) (Lmix_ne_top π y0)
    (fun y => ENNReal.ofReal_le_one.mpr (hψ.2 y).2) hψ.1.ennreal_ofReal
    (measurable_one.indicator hSm) (fun y => ?_) ?_ ?_
  · by_cases hy : y ∈ S
    · left
      refine ⟨by simp [Set.indicator_of_mem hy], Lmix_mono hπ ?_⟩
      rw [hy0]; exact le_of_lt hy
    · right
      refine ⟨by simp [Set.indicator_of_notMem hy], Lmix_mono hπ ?_⟩
      rw [hy0]; exact not_lt.1 hy
  · rw [lintegral_indicator_one hSm, ← ofReal_integral_test _ hψ]; exact hsize
  · rw [lintegral_indicator_one hSm]; exact measure_ne_top _ _

/-! ## The isotropic prior and the noncentral chi-square law (D = 4) -/

theorem gaussVec_eq_map (m : Fin D → ℝ) :
    gaussVec m = (gaussC D).map (fun x i => x i + m i) := by
  unfold gaussVec gaussC
  rw [Measure.pi_map_pi (fun i => (measurable_add_const (m i)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_add_const, zero_add]

theorem gaussVec_tail (m : Fin 4 → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (hm : nsq m = lam) {t : ℝ}
    (ht : 0 ≤ t) : gaussVec m {y | t < nsq y} = ENNReal.ofReal (Qtail t lam) := by
  have hmeas : Measurable fun x : Fin 4 → ℝ => ∑ k, (x k + m k) ^ 2 := by fun_prop
  have hlaw := law_sumsq_eq_ncx2 m lam.toNNReal (by rw [Real.coe_toNNReal _ hlam]; exact hm)
  rw [gaussVec_eq_map, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const measurable_nsq)]
  have hset : (fun x i => x i + m i) ⁻¹' {y : Fin 4 → ℝ | t < nsq y} =
      (fun x : Fin 4 → ℝ => ∑ k, (x k + m k) ^ 2) ⁻¹' Ioi t := by
    ext x; simp [nsq]
  rw [hset, ← Measure.map_apply hmeas measurableSet_Ioi]
  unfold gaussC
  rw [hlaw, ncx2_Ioi _ ht, Real.coe_toNNReal _ hlam]

theorem gaussC_singleton_zero : gaussC 4 {(0 : Fin 4 → ℝ)} = 0 := by
  haveI : ∀ _ : Fin 4, NullSingletonClass (gaussianReal 0 1) :=
    fun _ => nullSingletonClass_gaussianReal one_ne_zero
  unfold gaussC
  exact measure_singleton _

lemma Qtail_nonneg {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ Qtail t lam :=
  tsum_nonneg fun j => mul_nonneg (poisW_nonneg (by positivity) j) (chiSf_nonneg _ ht)

lemma Qtail_zero (t : ℝ) : Qtail t 0 = chiSf 1 t := by
  unfold Qtail
  have : ∀ j, poisW (0 / 2) j * chiSf (j + 1) t = if j = 0 then chiSf 1 t else 0 := by
    intro j
    rcases j with _ | j
    · simp [poisW]
    · simp [poisW]
  rw [tsum_congr this, tsum_ite_eq]

/-- `P(|Y|² > t) = P(chi2_4 > t)` under `N(0, I_4)`. -/
theorem gaussC_tail {t : ℝ} (ht : 0 ≤ t) :
    gaussC 4 {y | t < nsq y} = ENNReal.ofReal (chiSf 1 t) := by
  have h := gaussVec_tail (0 : Fin 4 → ℝ) 0 le_rfl (by simp [nsq]) ht
  have hg : gaussVec (0 : Fin 4 → ℝ) = gaussC 4 := by unfold gaussVec gaussC; rfl
  rw [hg, Qtail_zero] at h
  exact h

/-- The isotropic prior lives on the sphere `|m|² = λ`. -/
theorem isoPrior_ae_nsq (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ᵐ m ∂isoPrior 4 lam, nsq m = lam := by
  unfold isoPrior
  rw [ae_map_iff (measurable_isoMap 4 lam).aemeasurable
    (measurableSet_eq_fun measurable_nsq measurable_const)]
  have h0 : ∀ᵐ g ∂gaussC 4, g ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]; exact gaussC_singleton_zero
  filter_upwards [h0] with g hg
  have hpos : 0 < nsq g := by
    rcases (nsq_nonneg g).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_nsq_eq_zero h.symm) hg
  change nsq ((Real.sqrt lam / Real.sqrt (nsq g)) • g) = lam
  rw [nsq_smul, div_pow, Real.sq_sqrt hlam, Real.sq_sqrt hpos.le]
  field_simp

/-- **`Q4 ≤` the noncentral chi-square tail.** If `α ≤ P(chi2_4 > t)`, the best level-`α` power
against the isotropic mixture at `|m|² = λ` is at most `P(ncx2_4(λ) > t)`. -/
theorem Q4_le_Qtail {α lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hα : α ≤ chiSf 1 t) :
    Q4 α lam ≤ Qtail t lam := by
  have hQ0 := Qtail_nonneg ht hlam
  have hS : MeasurableSet {y : Fin 4 → ℝ | t < nsq y} :=
    measurableSet_lt measurable_const measurable_nsq
  unfold Q4 oraclePower
  refine Real.sSup_le ?_ hQ0
  rintro β ⟨ψ, hψ, hs, rfl⟩
  have hb := oracle_le_lmix (isoPrior 4 lam) (fun v => isoPrior_map_refl lam v)
    (fun i => if i = 0 then Real.sqrt t else 0) t
    (by simp [nsq, Fin.sum_univ_four, Real.sq_sqrt ht])
    hψ (by rw [gaussC_tail ht]; exact ENNReal.ofReal_le_ofReal (hs.trans hα))
  refine hb.trans (le_of_eq ?_)
  rw [← lintegral_mix (isoPrior 4 lam) _ (measurable_one.indicator hS)]
  have hF : ∀ m : Fin 4 → ℝ, ∫⁻ y, ENNReal.ofReal (oracleLik m y) *
      {y : Fin 4 → ℝ | t < nsq y}.indicator 1 y ∂gaussC 4 = gaussVec m {y | t < nsq y} := by
    intro m
    rw [← (gaussVec_hasDensity m).lintegral_eq, lintegral_indicator_one hS]
  simp_rw [hF]
  have hae : ∀ᵐ m ∂isoPrior 4 lam, gaussVec m {y | t < nsq y} = ENNReal.ofReal (Qtail t lam) :=
    (isoPrior_ae_nsq lam hlam).mono fun m hm => gaussVec_tail m lam hlam hm ht
  rw [lintegral_congr_ae hae]
  simp [ENNReal.toReal_ofReal hQ0]

/-- The chi2_4 test attains the bound: `Qtail t λ ≤ Q4 α λ` when `P(chi2_4 > t) ≤ α`. -/
theorem Qtail_le_Q4 {α lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hα : chiSf 1 t ≤ α) :
    Qtail t lam ≤ Q4 α lam := by
  have hS : MeasurableSet {y : Fin 4 → ℝ | t < nsq y} :=
    measurableSet_lt measurable_const measurable_nsq
  set ψ : (Fin 4 → ℝ) → ℝ := {y | t < nsq y}.indicator 1 with hψdef
  have hψ : IsStatisticalTest ψ := by
    refine ⟨measurable_one.indicator hS, fun y => ?_⟩
    by_cases hy : y ∈ {y : Fin 4 → ℝ | t < nsq y}
    · simp [hψdef, Set.indicator_of_mem hy]
    · simp [hψdef, Set.indicator_of_notMem hy]
  have hint : ∀ m : Fin 4 → ℝ, ∫ y, ψ y ∂gaussVec m = (gaussVec m {y | t < nsq y}).toReal := by
    intro m
    rw [hψdef, integral_indicator_one hS]; rfl
  have hnull : (gaussC 4 {y | t < nsq y}).toReal = chiSf 1 t := by
    rw [gaussC_tail ht, ENNReal.toReal_ofReal (chiSf_nonneg 1 ht)]
  have hpow : ∫ m, (∫ y, ψ y ∂gaussVec m) ∂isoPrior 4 lam = Qtail t lam := by
    have hQ0 := Qtail_nonneg ht hlam
    have hae : ∀ᵐ m ∂isoPrior 4 lam, ∫ y, ψ y ∂gaussVec m = Qtail t lam :=
      (isoPrior_ae_nsq lam hlam).mono fun m hm => by
        rw [hint m, gaussVec_tail m lam hlam hm ht, ENNReal.toReal_ofReal hQ0]
    rw [integral_congr_ae hae]
    simp
  unfold Q4 oraclePower
  refine le_csSup (oracle_bddAbove 4 α (isoPrior 4 lam)) ⟨ψ, hψ, ?_, hpow.symm⟩
  rw [hψdef, integral_indicator_one hS]
  change (gaussC 4 {y | t < nsq y}).toReal ≤ α
  rw [hnull]; exact hα

/-- **Identification of the oracle power.** At the exact chi2_4 threshold (`P(chi2_4 > t) = α`),
`Q4 α λ = P(ncx2_4(λ) > t)`. -/
theorem Q4_eq_Qtail {α lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hα : chiSf 1 t = α) :
    Q4 α lam = Qtail t lam :=
  le_antisymm (Q4_le_Qtail hlam ht hα.ge) (Qtail_le_Q4 hlam ht hα.le)

theorem continuous_chiSf (n : ℕ) : Continuous (chiSf n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_chiSf n x).continuousAt

/-- The level-α chi2_4 threshold exists. -/
theorem exists_tAlpha {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : ∃ t, 0 ≤ t ∧ chiSf 1 t = α := by
  obtain ⟨T, hT⟩ : ∃ T, 0 ≤ T ∧ chiSf 1 T < α := by
    have := (tendsto_chiSf 1).eventually (gt_mem_nhds h0)
    obtain ⟨T, hT⟩ := (this.and (Filter.eventually_ge_atTop 0)).exists
    exact ⟨T, hT.2, hT.1⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hT.1 (continuous_chiSf 1).continuousOn
    ⟨hT.2.le, by rw [chiSf_zero_right]; exact h1⟩
  exact ⟨t, ht.1, hteq⟩

end GwQ9
