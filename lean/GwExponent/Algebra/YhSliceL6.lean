-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSurfL6
import GwExponent.Algebra.YhHolder

/-!
# Yh package: the `L⁶` bound of `yhExtD` on one level set in `s`

Source: EXTENSION.md sect. C, "Minkowski gives `L¹_s L²_{H,v} → L⁶`". On a level set `E` (where `‖G_s‖₂² ≤ Λ`) Minkowski is
replaced by Jensen in `s` (lossless there): `|∫_E u_s ds|⁶ ≤ |E|⁵ ∫_E |u_s|⁶ ds`. Statement:
`∫ |yhExtD G|⁶ ≤ 4π² |E|⁶ Λ³` for bounded measurable `G` vanishing unless `s ∈ E` and `|v| ≤ R`.

* `yh_slice_fubini`: `yhExtD G λ = ∫ s, yhExtS s (G (s, ·)) λ`. Plan: `unfold yhExtD yhExtS yeExtG yhD`;
  `Measure.prod_restrict` with `Measure.restrict_univ` and `Measure.volume_eq_prod` give
  `volume.restrict (univ ×ˢ yhQ) = volume.prod (volume.restrict yhQ)`; `integral_prod` (integrability: `‖G p · phase‖ = ‖G p‖`,
  `hG.mono'` / `Integrable.mul_of_top_left`-style bound, or `Integrable.bdd_mul`); `yhMap (s, q) = yhSurf s q` by `rfl`.
* `yh_slice_L6`. Plan (about 150 lines):
  1. `G` is integrable and in `L²` on `volume.restrict yhD` and every slice `G (s, ·)` on `volume.restrict yhQ`:
     `yh_bdd_integrable` with `S = E ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc (-R) R)` (finite measure: `Measure.prod_prod`, `Real.volume_Icc`),
     resp. `S = Set.Icc 1 2 ×ˢ Set.Icc (-R) R`; boundedness by `K`.
  2. For `s ∉ E` the slice is `0`, so `yhExtS s (G (s, ·)) = 0` (`integral_zero` after `simp`). Hence by `yh_slice_fubini`,
     `‖yhExtD G λ‖ₑ ≤ ∫⁻ s in E, ‖yhExtS s (G (s, ·)) λ‖ₑ` (`enorm_integral_le_lintegral_enorm`,
     `setLIntegral_eq_of_support_subset` / `lintegral_indicator`).
  3. `yh_jensen6` (measure `volume`, set `E`): `‖yhExtD G λ‖ₑ ^ 6 ≤ |E|⁵ ∫⁻ s in E, ‖yhExtS s _ λ‖ₑ ^ 6`
     (`pow_le_pow_left`).
  4. Integrate in `λ` and swap (`lintegral_lintegral_swap`; joint measurability of `(λ, s) ↦ yhExtS s (G (s, ·)) λ`:
     `StronglyMeasurable.integral_prod_right'` applied to the jointly measurable integrand
     `((λ, s), q) ↦ G (s, q) * yePhase λ (yhSurf s q)`, as in `OneSided.plancherel_kernel`'s `hΦm`).
  5. For `s ∈ E`: `yh_surf_L6 s (G (s, ·))` and `hΛ` (`pow_le_pow_left`), so the inner integral is `≤ 4π² Λ³`;
     `setLIntegral_const`, then `|E|⁵ · (4π² Λ³ · |E|) = 4π² |E|⁶ Λ³` (`ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The phase factor has norm one. -/
private lemma yh_phase_norm (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (dot3 lam y : ℂ) = ((2 * Real.pi * dot3 lam y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The phase is jointly continuous. -/
private lemma yh_phase_cont : Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => yePhase p.1 p.2) := by
  unfold yePhase dot3
  fun_prop

theorem yh_slice_fubini (G : ℝ × (ℝ × ℝ) → ℂ) (hG : Integrable G (volume.restrict yhD)) (lam : ℝ × ℝ × ℝ) :
    yhExtD G lam = ∫ s, yhExtS s (fun q => G (s, q)) lam := by
  have hD : volume.restrict yhD = (volume : Measure ℝ).prod (volume.restrict yhQ) := by
    rw [yhD, Measure.volume_eq_prod, ← Measure.restrict_univ (μ := (volume : Measure ℝ)) , Measure.prod_restrict]
    simp [Measure.restrict_univ]
  unfold yhExtD yhExtS yeExtG
  rw [hD] 
  rw [hD] at hG
  have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => yePhase lam (yhMap p)) :=
    (yh_phase_cont.comp (continuous_const.prodMk yh_map_continuous)).measurable
  have hi : Integrable (fun p => G p * yePhase lam (yhMap p)) ((volume : Measure ℝ).prod (volume.restrict yhQ)) := by
    refine hG.mul_bdd (c := 1) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [yh_phase_norm]
  rw [integral_prod _ hi]
  rfl

/-- The strip `yhQ` is measurable. -/
private lemma yhQ_meas : MeasurableSet yhQ :=
  (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_const)

/-- The domain `yhD` is measurable. -/
private lemma yhD_meas : MeasurableSet yhD := MeasurableSet.univ.prod yhQ_meas

/-- A box in the `(H, v)` plane has finite measure for `volume.restrict yhQ`. -/
private lemma yh_box_finite (R : ℝ) :
    volume.restrict yhQ (Set.Icc (1:ℝ) 2 ×ˢ Set.Icc (-R) R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [ENNReal.mul_eq_top]

/-- Joint measurability of the slice extension in `(λ, s)`. -/
private lemma yh_slice_meas (G : ℝ × (ℝ × ℝ) → ℂ) (hGm : Measurable G) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => yhExtS p.2 (fun q => G (p.2, q)) p.1) := by
  unfold yhExtS yeExtG
  have h1 : Continuous (fun r : ((ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => yePhase r.1.1 (yhSurf r.1.2 r.2)) := by
    unfold yePhase dot3 yhSurf yeSurf
    fun_prop
  have h2 : Measurable (fun r : ((ℝ × ℝ × ℝ) × ℝ) × (ℝ × ℝ) => G (r.1.2, r.2) * yePhase r.1.1 (yhSurf r.1.2 r.2)) :=
    (hGm.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)).mul h1.measurable
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict yhQ)).measurable

/-- Bounded measurable functions supported (inside `D`) on `S` of finite `D`-measure are integrable and in `L²`. -/
private lemma yh_bdd_on {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (D S : Set Z) (hD : MeasurableSet D)
    (hS : MeasurableSet S) (hSf : ρ.restrict D S ≠ ⊤) (g : Z → ℂ) (hg : AEStronglyMeasurable g (ρ.restrict D))
    (K : ℝ) (hK : ∀ z, ‖g z‖ ≤ K) (hgS : ∀ z ∈ D, z ∉ S → g z = 0) :
    Integrable g (ρ.restrict D) ∧ MemLp g 2 (ρ.restrict D) := by
  refine yh_bdd_integrable (ρ.restrict D) (S ∪ Dᶜ) (hS.union hD.compl) ?_ g hg K hK ?_
  · refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    rw [Measure.restrict_apply hD.compl, Set.compl_inter_self, measure_empty, add_zero]
    exact hSf
  · intro z hz
    refine hgS z ?_ fun h => hz (Or.inl h)
    by_contra h
    exact hz (Or.inr h)

theorem yh_slice_L6 (E : Set ℝ) (hE : MeasurableSet E) (hEf : volume E ≠ ⊤) (G : ℝ × (ℝ × ℝ) → ℂ)
    (hGm : Measurable G) (K : ℝ) (hK : ∀ p, ‖G p‖ ≤ K) (R : ℝ)
    (hGs : ∀ p : ℝ × (ℝ × ℝ), (p.1 ∉ E ∨ R < |p.2.2|) → G p = 0)
    (Λ : ℝ≥0∞) (hΛ : ∀ s ∈ E, ∫⁻ q in yhQ, ‖G (s, q)‖ₑ ^ 2 ≤ Λ) :
    ∫⁻ lam, ‖yhExtD G lam‖ₑ ^ 6 ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * volume E ^ 6 * Λ ^ 3 := by
  -- Step 1: integrability of `G` and of its slices
  have hGint : Integrable G (volume.restrict yhD) := by
    refine (yh_bdd_on volume yhD (E ×ˢ (Set.Icc 1 2 ×ˢ Set.Icc (-R) R)) yhD_meas
      (hE.prod (measurableSet_Icc.prod measurableSet_Icc)) ?_ G hGm.aestronglyMeasurable K hK ?_).1
    · refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hEf (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    · rintro ⟨s, H, v⟩ ⟨-, hH1, hH2⟩ hz
      refine hGs _ ?_
      by_contra hc
      rw [not_or, not_not, not_lt] at hc
      exact hz ⟨hc.1, ⟨hH1, hH2⟩, abs_le.mp hc.2⟩
  have hslice : ∀ s ∈ E, Integrable (fun q => G (s, q)) (volume.restrict yhQ) ∧
      MemLp (fun q => G (s, q)) 2 (volume.restrict yhQ) := by
    intro s hs
    refine yh_bdd_on volume yhQ (Set.Icc 1 2 ×ˢ Set.Icc (-R) R) yhQ_meas
      (measurableSet_Icc.prod measurableSet_Icc) ?_ _
      (hGm.comp measurable_prodMk_left).aestronglyMeasurable K (fun q => hK (s, q)) ?_
    · exact yh_box_finite R
    · rintro ⟨H, v⟩ ⟨hH1, hH2⟩ hz
      refine hGs _ ?_
      by_contra hc
      rw [not_or, not_not, not_lt] at hc
      exact hz ⟨⟨hH1, hH2⟩, abs_le.mp hc.2⟩
  -- Step 2: slices outside `E` vanish
  have hzero : ∀ s, s ∉ E → ∀ lam, yhExtS s (fun q => G (s, q)) lam = 0 := by
    intro s hs lam
    unfold yhExtS yeExtG
    simp [hGs (s, _) (Or.inl hs)]
  have hmeas := yh_slice_meas G hGm
  have hgm : ∀ lam, Measurable (fun s => ‖yhExtS s (fun q => G (s, q)) lam‖ₑ) := fun lam =>
    (hmeas.comp (measurable_const.prodMk measurable_id)).eNorm
  -- Step 3: pointwise (in `λ`) Jensen bound
  have hpt : ∀ lam, ‖yhExtD G lam‖ₑ ^ 6 ≤
      volume E ^ 5 * ∫⁻ s in E, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 := by
    intro lam
    have h1 : ‖yhExtD G lam‖ₑ ≤ ∫⁻ s in E, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ := by
      rw [yh_slice_fubini G hGint lam]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      rw [← lintegral_indicator hE]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ E
      · simp [hs]
      · simp [hs, hzero s hs lam]
    calc ‖yhExtD G lam‖ₑ ^ 6 ≤ (∫⁻ s in E, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ) ^ 6 :=
          pow_le_pow_left' h1 6
      _ ≤ _ := yh_jensen6 volume E hE hEf _ (hgm lam).aemeasurable
  -- Step 4: integrate in `λ`, swap, and use the fixed-`s` estimate
  have hswap : ∫⁻ lam, ∫⁻ s in E, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 =
      ∫⁻ s in E, ∫⁻ lam, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 := by
    refine lintegral_lintegral_swap ?_
    exact (hmeas.eNorm.pow_const 6).aemeasurable
  have hfix : ∀ s ∈ E, ∫⁻ lam, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * Λ ^ 3 := by
    intro s hs
    refine (yh_surf_L6 s _ (hslice s hs).1 (hslice s hs).2).trans ?_
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hΛ s hs) 3)
  calc ∫⁻ lam, ‖yhExtD G lam‖ₑ ^ 6
      ≤ ∫⁻ lam, volume E ^ 5 * ∫⁻ s in E, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 := lintegral_mono hpt
    _ = volume E ^ 5 * ∫⁻ s in E, ∫⁻ lam, ‖yhExtS s (fun q => G (s, q)) lam‖ₑ ^ 6 := by
        rw [lintegral_const_mul', hswap]
        exact ENNReal.pow_ne_top hEf
    _ ≤ volume E ^ 5 * ∫⁻ s in E, ENNReal.ofReal (4 * Real.pi ^ 2) * Λ ^ 3 := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' hE hfix)
    _ = ENNReal.ofReal (4 * Real.pi ^ 2) * volume E ^ 6 * Λ ^ 3 := by
        rw [setLIntegral_const]
        ring

end GwExponent.Algebra
