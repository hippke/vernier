-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdPlanch
import GwPaper.CdGamG
import GwPaper.CdVolK

/-!
# CdMu1: `ovMom 1 ≤ mu1B` (package; the U5 correlated-field notes, Lemma I3, Parseval part)

Mathematics. Fix `θ ∈ Kbox`. For `θ' ∈ Kbox`: `θ'₁ - θ₁ ∈ [-f₁/τ - θ₁, -θ₁]` and `θ'₂ - θ₂ ∈ [-θ₂, 5f₁/τ² - θ₂]`
(from `-θ'₀/τ ≤ θ'₁ ≤ 0`, `0 ≤ θ'₂ ≤ 5θ'₀/τ²`, `θ'₀ ≤ f₁`), a rectangle `R_θ` of area `5 f₁²/τ³`. Hence
`∫_{θ'∈K} ‖γ(θ'-θ)‖² ≤ ∫_{(Δ₁,Δ₂) ∈ R_θ} ∫_{Δ₀ ∈ ℝ} ‖γ(Δ)‖² dΔ₀ ≤ (5 f₁²/τ³) · (1/T)`, because
`∫_ℝ ‖γ(Δ₀,Δ₁,Δ₂)‖² dΔ₀ = (πT)⁻¹ ∫_ℝ ‖cdG(a, πT²Δ₁/4, πT³Δ₂/24)‖² da ≤ (πT)⁻¹ π = 1/T`
(`cd_gam_eq`, substitution `a = πTΔ₀`, `cd_parseval_le`). Then
`ovMom 1 ≤ vol⁻² · vol · 5f₁²/(τ³T) = 5 f₁²/(τ³ T vol) = 3 f₁²/(T (f₁³ - f₀³)) = mu1B` (`cd_volume_Kbox_toReal`).

Plan.
1. Translate the inner integral (`θ' = θ + Δ`, `integral_add_left_eq_self` / `lintegral_add_left_eq_self`), bound the
   indicator of `Kbox - θ` by the indicator of `ℝ × R_θ` (monotonicity, nonneg integrand).
2. Split `Fin 3 → ℝ` as `ℝ × (Fin 2 → ℝ)` (`MeasurableEquiv.piFinSuccAbove … 0`, volume preserving) and Tonelli
   (`lintegral_prod`), inner bound `≤ ofReal (1/T)` from step 3, outer `setLIntegral_const` + `Real.volume_Icc`.
3. 1-D substitution `lintegral_comp_mul_left`-type (`MeasureTheory.Measure.map_mul_left` / `Real.volume` scaling,
   `ENNReal.ofReal (|πT|⁻¹)`), then `cd_parseval_le`.
4. Convert Bochner ↔ lintegral as in `CdOvJ` and finish with `field_simp`, `norm_num [mu1B, fHi, fLo]`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cdm1_cont_cdG_line (b c : ℝ) : Continuous fun a : ℝ => cdG ![a, b, c] := by
  have hc : Continuous fun a : ℝ => (![a, b, c] : Θ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact cd_continuous_G.comp hc

/-- One-dimensional Parseval slice in the physical variable `x` (translation and scaling). -/
private lemma cdm1_line (a0 b c : ℝ) :
    ∫⁻ x : ℝ, (‖cdG ![π * Tspan * (x - a0), b, c]‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (1 / Tspan) := by
  have hT : 0 < Tspan := by norm_num [Tspan]
  have hk : π * Tspan ≠ 0 := (mul_pos pi_pos hT).ne'
  set ψ : ℝ → ℝ≥0∞ := fun a => (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2 with hψ
  have hψm : Measurable ψ :=
    (ENNReal.continuous_coe.comp (continuous_nnNorm.comp (cdm1_cont_cdG_line b c))).measurable.pow_const 2
  have h1 : ∫⁻ x : ℝ, (‖cdG ![π * Tspan * (x - a0), b, c]‖₊ : ℝ≥0∞) ^ 2 =
      ∫⁻ x : ℝ, ψ (π * Tspan * x) := by
    have := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x : ℝ => ψ (π * Tspan * x)) a0
    simpa [hψ] using this
  have h2 : ∫⁻ x : ℝ, ψ (π * Tspan * x) = ENNReal.ofReal |(π * Tspan)⁻¹| * ∫⁻ a, ψ a := by
    have := lintegral_map (μ := (volume : Measure ℝ)) hψm (measurable_const_mul (π * Tspan))
    rw [Real.map_volume_mul_left hk, lintegral_smul_measure, smul_eq_mul] at this
    exact this.symm
  rw [h1, h2]
  have h3 : ∫⁻ a, ψ a ≤ ENNReal.ofReal π := cd_parseval_le b c
  calc ENNReal.ofReal |(π * Tspan)⁻¹| * ∫⁻ a, ψ a
      ≤ ENNReal.ofReal |(π * Tspan)⁻¹| * ENNReal.ofReal π := by gcongr
    _ = ENNReal.ofReal (1 / Tspan) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
        congr 1
        field_simp [pi_pos.ne']

private lemma cdm1_gam_cont : Continuous gam := by
  have : gam = fun Δ => cdG (cdScale Δ) := funext cd_gam_eq
  rw [this]
  refine cd_continuous_G.comp ?_
  unfold cdScale
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The coordinate equivalence `Θ ≃ ℝ × (ℝ × ℝ)`. -/
private def cdm1E : Θ ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma cdm1E_apply (u : Θ) : cdm1E u = (u 0, (u 1, u 2)) := by
  simp [cdm1E, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

private lemma cdm1E_mp : MeasurePreserving cdm1E volume (volume.prod (volume.prod volume)) := by
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  exact h3.comp h2

private def cdm1R : Set (ℝ × ℝ) := Icc (-(fHi / tauSD)) 0 ×ˢ Icc 0 (5 * fHi / tauSD ^ 2)

private lemma cdm1_tau_pos : 0 < tauSD := by unfold tauSD; norm_num

private lemma cdm1_vol_R : volume cdm1R = ENNReal.ofReal (5 * fHi ^ 2 / tauSD ^ 3) := by
  have hτ := cdm1_tau_pos
  unfold cdm1R
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by rw [zero_sub, neg_neg]; unfold fHi; positivity)]
  congr 1
  rw [zero_sub, neg_neg]
  field_simp
  ring

private lemma cdm1_K_sub : Kbox ⊆ cdm1E ⁻¹' (univ ×ˢ cdm1R) := by
  intro θ hθ
  have h1 := hθ 0
  have h2 := hθ 1
  have h3 := hθ 2
  have hτ := cdm1_tau_pos
  simp only [loC, hiC] at h1 h2 h3
  simp only [Fin.isValue, one_ne_zero, Fin.reduceEq, ↓reduceIte] at h1 h2 h3
  obtain ⟨hl0, hu0⟩ := h1
  obtain ⟨hl1, hu1⟩ := h2
  obtain ⟨hl2, hu2⟩ := h3
  rw [mem_preimage, cdm1E_apply]
  simp only [cdm1R, mem_prod, mem_univ, true_and, mem_Icc]
  have hf0 : 0 < θ 0 := lt_of_lt_of_le (by norm_num [fLo]) hl0
  refine ⟨⟨?_, hu1⟩, hl2, ?_⟩
  · refine le_trans ?_ hl1
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hu0 hτ.le
  · refine le_trans hu2 ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma cdm1_inner_bound (θ : Θ) :
    ∫⁻ θ' in Kbox, (‖gam (θ' - θ)‖₊ : ℝ≥0∞) ^ (2 * 1) ≤
      ENNReal.ofReal (1 / Tspan) * ENNReal.ofReal (5 * fHi ^ 2 / tauSD ^ 3) := by
  set g : Θ → ℝ≥0∞ := fun θ' => (‖gam (θ' - θ)‖₊ : ℝ≥0∞) ^ (2 * 1) with hg
  have hgm : Measurable g := by
    have hc : Continuous fun θ' : Θ => (‖gam (θ' - θ)‖₊ : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_nnNorm.comp (cdm1_gam_cont.comp (continuous_id.sub continuous_const)))
    exact hc.measurable.pow_const _
  set G : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p => g (![p.1, p.2.1, p.2.2]) with hG
  have hGe : ∀ u : Θ, G (cdm1E u) = g u := by
    intro u
    rw [cdm1E_apply]
    simp only [hG]
    congr 1
    ext i; fin_cases i <;> rfl
  have hGm : Measurable G := by
    refine hgm.comp ?_
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  calc ∫⁻ θ' in Kbox, g θ' ≤ ∫⁻ θ' in cdm1E ⁻¹' (univ ×ˢ cdm1R), g θ' := lintegral_mono_set cdm1_K_sub
    _ = ∫⁻ θ' in cdm1E ⁻¹' (univ ×ˢ cdm1R), G (cdm1E θ') := by simp_rw [hGe]
    _ = ∫⁻ p in univ ×ˢ cdm1R, G p :=
        cdm1E_mp.setLIntegral_comp_preimage_emb cdm1E.measurableEmbedding G _
    _ = ∫⁻ p, (univ ×ˢ cdm1R).indicator G p := by
        rw [lintegral_indicator]
        exact MeasurableSet.univ.prod (by unfold cdm1R; exact measurableSet_Icc.prod measurableSet_Icc)
    _ = ∫⁻ q : ℝ × ℝ, ∫⁻ x : ℝ, (univ ×ˢ cdm1R).indicator G (x, q) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_symm' _ (hGm.indicator (MeasurableSet.univ.prod
          (by unfold cdm1R; exact measurableSet_Icc.prod measurableSet_Icc)))
    _ ≤ ∫⁻ q : ℝ × ℝ, cdm1R.indicator (fun _ => ENNReal.ofReal (1 / Tspan)) q := by
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ cdm1R
        · rw [indicator_of_mem hq]
          have : ∀ x : ℝ, (univ ×ˢ cdm1R).indicator G (x, q) = G (x, q) := fun x =>
            indicator_of_mem (by simp [hq]) _
          simp_rw [this]
          obtain ⟨y, z⟩ := q
          have : ∀ x : ℝ, G (x, (y, z)) = (‖cdG ![π * Tspan * (x - θ 0), π * Tspan ^ 2 * (y - θ 1) / 4,
              π * Tspan ^ 3 * (z - θ 2) / 24]‖₊ : ℝ≥0∞) ^ 2 := by
            intro x
            simp only [hG, hg, cd_gam_eq, cdScale]
            simp
          simp_rw [this]
          exact cdm1_line _ _ _
        · rw [indicator_of_notMem hq]
          have : ∀ x : ℝ, (univ ×ˢ cdm1R).indicator G (x, q) = 0 := fun x =>
            indicator_of_notMem (by simp [hq]) _
          simp [this]
    _ = ENNReal.ofReal (1 / Tspan) * volume cdm1R := by
        rw [Measure.volume_eq_prod] at *
        exact lintegral_indicator_const (by unfold cdm1R; exact measurableSet_Icc.prod measurableSet_Icc) _
    _ = _ := by rw [cdm1_vol_R]

theorem cd_ovMom_one_le : ovMom 1 ≤ mu1B := by
  set f : Θ → ℝ≥0∞ := fun Δ => (‖gam Δ‖₊ : ℝ≥0∞) ^ (2 * 1) with hf
  have hfm : Measurable f := by
    have hc : Continuous fun Δ : Θ => (‖gam Δ‖₊ : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_nnNorm.comp cdm1_gam_cont)
    exact (hc.measurable.pow_const _)
  have hf1 : ∀ Δ, f Δ ≤ 1 := by
    intro Δ
    have h : ‖gam Δ‖ ≤ 1 := by rw [cd_gam_eq]; exact cd_norm_G_le_one _
    have h' : (‖gam Δ‖₊ : ℝ≥0∞) ≤ 1 := by
      have : ‖gam Δ‖₊ ≤ 1 := by exact_mod_cast h
      exact_mod_cast this
    exact pow_le_one₀ (zero_le) h'
  have hvolK : volume Kbox ≠ ∞ := by rw [cd_volume_Kbox]; exact ENNReal.ofReal_ne_top
  set F : Θ → ℝ≥0∞ := fun θ => ∫⁻ θ' in Kbox, f (θ' - θ) with hF
  have hFm : Measurable F := by
    have : Measurable fun p : Θ × Θ => f (p.2 - p.1) :=
      hfm.comp (measurable_snd.sub measurable_fst)
    exact this.lintegral_prod_right'
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / Tspan) * ENNReal.ofReal (5 * fHi ^ 2 / tauSD ^ 3) with hc
  have hctop : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFle : ∀ θ, F θ ≤ c := fun θ => cdm1_inner_bound θ
  have hFtop : ∀ θ, F θ ≠ ∞ := fun θ => ne_top_of_le_ne_top hctop (hFle θ)
  have hinner : ∀ θ : Θ, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ (2 * 1) = (F θ).toReal := by
    intro θ
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      simp only [hF, hf]
      refine lintegral_congr fun θ' => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simp [eNorm_eq_nnNorm]
    · exact Filter.Eventually.of_forall fun _ => by positivity
    · exact ((cdm1_gam_cont.comp (continuous_id.sub continuous_const)).norm.pow _).aestronglyMeasurable
  have houter : ∫ θ in Kbox, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ (2 * 1) =
      (∫⁻ θ in Kbox, F θ).toReal := by
    simp_rw [hinner]
    exact integral_toReal hFm.aemeasurable (Filter.Eventually.of_forall fun θ => lt_top_iff_ne_top.2 (hFtop θ))
  have hbd : ∫⁻ θ in Kbox, F θ ≤ volume Kbox * c := by
    calc ∫⁻ θ in Kbox, F θ ≤ ∫⁻ θ in Kbox, c := lintegral_mono hFle
      _ = volume Kbox * c := by rw [setLIntegral_const, mul_comm]
  have hbd' : (∫⁻ θ in Kbox, F θ).toReal ≤ (volume Kbox).toReal * c.toReal := by
    have h1 : volume Kbox * c ≠ ∞ := ENNReal.mul_ne_top hvolK hctop
    refine (ENNReal.toReal_mono h1 hbd).trans ?_
    rw [ENNReal.toReal_mul]
  have hT : 0 < Tspan := by norm_num [Tspan]
  have hτ := cdm1_tau_pos
  have hctoReal : c.toReal = 1 / Tspan * (5 * fHi ^ 2 / tauSD ^ 3) := by
    rw [hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by unfold fHi; positivity)]
  have hvpos := cd_volume_Kbox_pos
  have hvK := cd_volume_Kbox_toReal
  unfold ovMom
  rw [houter]
  calc ((volume Kbox).toReal)⁻¹ ^ 2 * (∫⁻ θ in Kbox, F θ).toReal
      ≤ ((volume Kbox).toReal)⁻¹ ^ 2 * ((volume Kbox).toReal * c.toReal) :=
        mul_le_mul_of_nonneg_left hbd' (by positivity)
    _ = c.toReal / (volume Kbox).toReal := by field_simp
    _ = mu1B := by
        rw [hctoReal, hvK]
        unfold mu1B
        have : fHi ^ 3 - fLo ^ 3 ≠ 0 := by norm_num [fHi, fLo]
        have : fHi ≠ 0 := by norm_num [fHi]
        field_simp

end GwPaper.Cr
