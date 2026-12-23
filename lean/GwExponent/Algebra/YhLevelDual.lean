-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhPlanch
import GwExponent.Algebra.YhSliceL6

/-!
# Yh package: the dual estimate on one level set (replaces the mixed-norm interpolation `L^{4/3}_s L² → L³`)

Source: EXTENSION.md sect. C, "Mixed-norm interpolation halfway gives `‖ℰ g‖₃ ≲ ‖g‖_{L^{4/3}_s L²_{H,v}}`". The architect
replaced this vector-valued interpolation by level sets. On a set `E` of `s` values where `u_φ ≤ Λ`:
`(∫_E u_φ)³ ≤ (4π²)^{1/3} Λ |E|² ‖φ‖_{3/2}⁴` (here `‖φ‖_{3/2}⁴ = (∫ |φ|^{3/2})^{8/3}`).

Plan (about 200 lines):
1. For `R : ℕ` let `G_R p = if p.1 ∈ E ∧ |p.2.2| ≤ R then kerFT φ (yhMap p) else 0`. Measurable (`hE`, `yh_kerFT_continuous`,
   `yh_map_continuous`, `Measurable.ite`), bounded by `K = ∫ ‖φ‖` (`yh_kerFT_norm_le`), vanishes unless `s ∈ E`, `|v| ≤ R`.
   Integrable and `L²` on `volume.restrict yhD` (`yh_bdd_integrable`, `S = E ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc (-R) R)`).
   Slices: `∫⁻ q in yhQ, ‖G_R (s, q)‖ₑ² ≤ yhProf φ s ≤ Λ` for `s ∈ E` (`lintegral_mono`, `yhMap (s, q) = yhSurf s q`).
2. `A_R := ∫⁻ p in yhD, ‖G_R p‖ₑ²`. Fubini (`Measure.prod_restrict`, `lintegral_prod`): `A_R ≤ ∫⁻ s in E, yhProf φ s ≤ Λ |E| < ⊤`,
   and `⨆ R, A_R = ∫⁻ s in E, yhProf φ s` (`lintegral_iSup`, monotone in `R`, as in `yh_sup_bound`).
3. Duality: `G_R · conj (kerFT φ ∘ yhMap) = G_R · conj G_R`, so (`yh_enorm_integral_mul_conj`, `yh_duality` with
   `ν = volume.restrict yhD`, `F = yhMap`) `A_R = ‖∫ yhExtD G_R λ · conj (φ λ) dλ‖ₑ`.
4. `yh_pair_holder` (`p = 3`, `q = 3/2`): `A_R ≤ (∫ ‖yhExtD G_R‖ₑ³)^{1/3} (∫ ‖φ‖ₑ^{3/2})^{2/3}`;
   `yh_interp_26`: `∫ ‖yhExtD G_R‖ₑ³ ≤ (∫ ‖·‖ₑ²)^{3/4} (∫ ‖·‖ₑ⁶)^{1/4}`; `yh_planch`: `∫ ‖·‖ₑ² ≤ A_R`;
   `yh_slice_L6` (with `Λ`): `∫ ‖·‖ₑ⁶ ≤ 4π² |E|⁶ Λ³`. Together
   `A_R ≤ A_R^{1/4} · ((4π²)^{1/12} |E|^{1/2} Λ^{1/4} (∫ ‖φ‖ₑ^{3/2})^{2/3})`.
5. `yh_absorb_quarter`: `A_R³ ≤ (4π²)^{1/3} |E|² Λ (∫ ‖φ‖ₑ^{3/2})^{8/3}` (`ENNReal.mul_rpow_of_nonneg`,
   `← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`, `ENNReal.ofReal_rpow_of_nonneg`, `norm_num`).
6. Pass to the supremum over `R` (`ENNReal.pow_le_pow_left`, `iSup_le`, continuity of `x ↦ x ^ 3`:
   `ENNReal.iSup_pow` or monotone limit via `le_of_forall_lt`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

namespace YhLevelDualAux

/-- The truncation set `E × [1, 2] × [-R, R]` in the coordinates `(s, (H, v))`. -/
def trS (E : Set ℝ) (R : ℝ) : Set (ℝ × (ℝ × ℝ)) := E ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc (-R) R)

/-- The truncated restriction `G_R = 1_{E × [1,2] × [-R,R]} · (φ̂ ∘ yhMap)`. -/
noncomputable def trG (φ : ℝ × ℝ × ℝ → ℂ) (E : Set ℝ) (R : ℝ) : ℝ × (ℝ × ℝ) → ℂ :=
  (trS E R).indicator fun p => OneSided.kerFT φ (yhMap p)

/-- The strip `yhQ` is the product `[1, 2] × ℝ`. -/
lemma yhQ_eq : yhQ = Set.Icc (1 : ℝ) 2 ×ˢ Set.univ := by
  ext q; simp [yhQ]

/-- `yhQ` is measurable. -/
lemma measurableSet_yhQ : MeasurableSet yhQ := by
  rw [yhQ_eq]; exact measurableSet_Icc.prod MeasurableSet.univ

/-- The truncation set is measurable. -/
lemma measurableSet_trS {E : Set ℝ} (hE : MeasurableSet E) (R : ℝ) : MeasurableSet (trS E R) :=
  hE.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- The truncation set lies in `E × yhQ`. -/
lemma trS_subset (E : Set ℝ) (R : ℝ) : trS E R ⊆ E ×ˢ yhQ := by
  rintro ⟨s, H, v⟩ ⟨hs, ⟨h1, h2⟩, _⟩
  exact ⟨hs, h1, h2⟩

/-- `G_R` is measurable. -/
lemma measurable_trG {φ : ℝ × ℝ × ℝ → ℂ} (hφ1 : Integrable φ) {E : Set ℝ} (hE : MeasurableSet E) (R : ℝ) :
    Measurable (trG φ E R) :=
  ((yh_kerFT_continuous φ hφ1).comp yh_map_continuous).measurable.indicator (measurableSet_trS hE R)

/-- `G_R` is bounded by `∫ ‖φ‖`. -/
lemma norm_trG_le (φ : ℝ × ℝ × ℝ → ℂ) (E : Set ℝ) (R : ℝ) (p : ℝ × (ℝ × ℝ)) :
    ‖trG φ E R p‖ ≤ ∫ l, ‖φ l‖ := by
  unfold trG
  by_cases h : p ∈ trS E R
  · simp only [Set.indicator_of_mem h]; exact yh_kerFT_norm_le φ _
  · simp only [Set.indicator_of_notMem h, norm_zero]; exact integral_nonneg fun _ => norm_nonneg _

/-- The truncation set has finite measure. -/
lemma volume_trS_ne_top {E : Set ℝ} (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (R : ℝ) :
    (volume.restrict yhD) (trS E R) ≠ ⊤ := by
  rw [Measure.restrict_apply (measurableSet_trS hE R)]
  refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
  rw [trS, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, hEf, ENNReal.mul_eq_top]

/-- On `E` the slices of `‖G_R‖²` are bounded by the restriction profile. -/
lemma slice_le (φ : ℝ × ℝ × ℝ → ℂ) (E : Set ℝ) (R : ℝ) (s : ℝ) :
    ∫⁻ q in yhQ, ‖trG φ E R (s, q)‖ₑ ^ 2 ≤ yhProf φ s := by
  unfold yhProf
  refine lintegral_mono fun q => ?_
  unfold trG
  by_cases h : (s, q) ∈ trS E R
  · simp only [Set.indicator_of_mem h]; rfl
  · simp [Set.indicator_of_notMem h]

/-- `‖G_R p‖ₑ²` is monotone in `R`. -/
lemma trG_mono (φ : ℝ × ℝ × ℝ → ℂ) (E : Set ℝ) :
    Monotone fun (R : ℕ) (p : ℝ × (ℝ × ℝ)) => ‖trG φ E R p‖ₑ ^ 2 := by
  intro R R' hRR' p
  have hsub : trS E R ⊆ trS E R' := by
    rintro ⟨s, H, v⟩ ⟨hs, hH, hv1, hv2⟩
    have : (R : ℝ) ≤ R' := by exact_mod_cast hRR'
    exact ⟨hs, hH, by linarith, by linarith⟩
  simp only
  unfold trG
  by_cases h : p ∈ trS E R
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hsub h)]
  · simp [Set.indicator_of_notMem h]

/-- The pointwise supremum of `‖G_R‖ₑ²` over `R` is `1_{E × yhQ} ‖φ̂ ∘ yhMap‖ₑ²`. -/
lemma iSup_trG (φ : ℝ × ℝ × ℝ → ℂ) (E : Set ℝ) (p : ℝ × (ℝ × ℝ)) :
    ⨆ R : ℕ, ‖trG φ E R p‖ₑ ^ 2 = (E ×ˢ yhQ).indicator (fun p => ‖OneSided.kerFT φ (yhMap p)‖ₑ ^ 2) p := by
  by_cases hp : p ∈ E ×ˢ yhQ
  · rw [Set.indicator_of_mem hp]
    obtain ⟨n, hn⟩ := exists_nat_ge |p.2.2|
    refine le_antisymm (iSup_le fun R => ?_) (le_iSup_of_le n ?_)
    · unfold trG
      by_cases h : p ∈ trS E R
      · rw [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    · have h : p ∈ trS E n := by
        obtain ⟨hs, h1, h2⟩ := hp
        exact ⟨hs, ⟨h1, h2⟩, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
      unfold trG; rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem hp]
    refine le_antisymm (iSup_le fun R => ?_) bot_le
    have h : p ∉ trS E R := fun h => hp (trS_subset E R h)
    simp [trG, Set.indicator_of_notMem h]

/-- Monotone convergence: `⨆_R ∫_{yhD} ‖G_R‖² = ∫_E u_φ`. -/
lemma iSup_A {φ : ℝ × ℝ × ℝ → ℂ} (hφ1 : Integrable φ) {E : Set ℝ} (hE : MeasurableSet E) :
    ⨆ R : ℕ, ∫⁻ p in yhD, ‖trG φ E R p‖ₑ ^ 2 = ∫⁻ s in E, yhProf φ s := by
  have hm : ∀ R : ℕ, Measurable fun p => ‖trG φ E R p‖ₑ ^ 2 := fun R =>
    ((measurable_trG hφ1 hE R).eNorm).pow_const 2
  have hc : Measurable fun p : ℝ × (ℝ × ℝ) => ‖OneSided.kerFT φ (yhMap p)‖ₑ ^ 2 :=
    (((yh_kerFT_continuous φ hφ1).comp yh_map_continuous).measurable.eNorm).pow_const 2
  have hEQ : MeasurableSet (E ×ˢ yhQ) := hE.prod measurableSet_yhQ
  rw [← lintegral_iSup hm (trG_mono φ E)]
  simp_rw [iSup_trG]
  rw [lintegral_indicator hEQ, Measure.restrict_restrict hEQ]
  have hD : E ×ˢ yhQ ∩ yhD = E ×ˢ yhQ := by
    rw [Set.inter_eq_left]; rintro ⟨s, q⟩ ⟨_, hq⟩; exact ⟨Set.mem_univ _, hq⟩
  rw [hD, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hc.aemeasurable]
  rfl

end YhLevelDualAux

open YhLevelDualAux

theorem yh_level_dual (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (E : Set ℝ)
    (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (Λ : ℝ≥0∞) (hΛ : Λ ≠ ⊤) (hu : ∀ s ∈ E, yhProf φ s ≤ Λ) :
    (∫⁻ s in E, yhProf φ s) ^ 3 ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) * Λ * volume E ^ 2 *
        (∫⁻ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2)) ^ ((8 : ℝ) / 3) := by
  set I := ∫⁻ s in E, yhProf φ s with hI
  set P := ∫⁻ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2) with hP
  have hIfin : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono measurable_const hu)
    rw [setLIntegral_const]; exact ENNReal.mul_ne_top hΛ hEf
  rw [hI, ← iSup_A hφ1 hE, ENNReal.iSup_pow]
  refine iSup_le fun R => ?_
  set g := trG φ E R with hg
  set A := ∫⁻ p in yhD, ‖g p‖ₑ ^ 2 with hA
  have hAI : A ≤ I := by rw [hI, ← iSup_A hφ1 hE]; exact le_iSup (fun R : ℕ => ∫⁻ p in yhD, ‖trG φ E R p‖ₑ ^ 2) R
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top hIfin hAI
  have hgm : Measurable g := measurable_trG hφ1 hE R
  have hgS : ∀ p, p ∉ trS E R → g p = 0 := fun p hp => by simp [hg, trG, Set.indicator_of_notMem hp]
  obtain ⟨hg1, hg2⟩ := yh_bdd_integrable (volume.restrict yhD) (trS E R) (measurableSet_trS hE R)
    (volume_trS_ne_top hE hEf R) g hgm.aestronglyMeasurable _ (norm_trG_le φ E R) hgS
  -- duality
  have hdual : A = ‖∫ lam, yhExtD g lam * starRingEnd ℂ (φ lam)‖ₑ := by
    unfold yhExtD
    rw [yh_duality _ yhMap yh_map_continuous.measurable g hg1 φ hφm hφ1,
      hA, ← yh_enorm_integral_mul_conj _ g hg2]
    congr 2
    funext p
    by_cases h : p ∈ trS E R
    · simp [hg, trG, Set.indicator_of_mem h]
    · simp [hg, trG, Set.indicator_of_notMem h]
  have hcont : Continuous (yhExtD g) := yh_ext_continuous _ yhMap yh_map_continuous.measurable g hg1
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 := yh_pair_holder volume (yhExtD g) φ hcont.aemeasurable hφm.aemeasurable 3 (3 / 2) hpq
  rw [← hdual, ← hP, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at h1
  have h2 := yh_interp_26 volume (yhExtD g) hcont.aemeasurable
  have h3 : ∫⁻ lam, ‖yhExtD g lam‖ₑ ^ (2 : ℝ) ≤ A := by
    simp_rw [ENNReal.rpow_two]; exact yh_planch g hg1 hg2
  have hGs : ∀ p : ℝ × (ℝ × ℝ), (p.1 ∉ E ∨ (R : ℝ) < |p.2.2|) → g p = 0 := by
    intro p hp
    refine hgS p fun hmem => ?_
    obtain ⟨hs, _, hv1, hv2⟩ := hmem
    rcases hp with hp | hp
    · exact hp hs
    · exact absurd (abs_le.mpr ⟨hv1, hv2⟩) (not_le.mpr hp)
  have h4 := yh_slice_L6 E hE hEf g hgm _ (norm_trG_le φ E R) R hGs Λ
    (fun s hs => (slice_le φ E R s).trans (hu s hs))
  set Y := ENNReal.ofReal (4 * Real.pi ^ 2) * volume E ^ 6 * Λ ^ 3 with hY
  have h4' : ∫⁻ lam, ‖yhExtD g lam‖ₑ ^ (6 : ℝ) ≤ Y := by
    simp_rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; exact h4
  have h5 : (∫⁻ lam, ‖yhExtD g lam‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) ≤ A ^ ((1 : ℝ) / 4) * Y ^ ((1 : ℝ) / 12) := by
    calc (∫⁻ lam, ‖yhExtD g lam‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ))
        ≤ (A ^ ((3 : ℝ) / 4) * Y ^ ((1 : ℝ) / 4)) ^ (1 / (3 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (h2.trans ?_) (by norm_num)
          exact mul_le_mul' (ENNReal.rpow_le_rpow h3 (by norm_num)) (ENNReal.rpow_le_rpow h4' (by norm_num))
      _ = A ^ ((1 : ℝ) / 4) * Y ^ ((1 : ℝ) / 12) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  have h6 : A ≤ A ^ ((1 : ℝ) / 4) * (Y ^ ((1 : ℝ) / 12) * P ^ ((2 : ℝ) / 3)) := by
    rw [← mul_assoc]; exact h1.trans (by gcongr)
  refine (yh_absorb_quarter A _ hAfin h6).trans (le_of_eq ?_)
  have hpi : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (P ^ _), ← ENNReal.rpow_mul,
    hY, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have e1 : (1 : ℝ) / 12 * ((4 : ℕ) : ℝ) = 1 / 3 := by norm_num
  have e2 : ((6 : ℕ) : ℝ) * (1 / 3) = ((2 : ℕ) : ℝ) := by norm_num
  have e3 : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
  have e4 : (2 : ℝ) / 3 * ((4 : ℕ) : ℝ) = 8 / 3 := by norm_num
  rw [e1, e4, ← ENNReal.rpow_natCast (volume E) 6, ← ENNReal.rpow_natCast Λ 3, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, e2, e3, ENNReal.rpow_natCast, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hpi (by norm_num)]
  ring

end GwExponent.Algebra
