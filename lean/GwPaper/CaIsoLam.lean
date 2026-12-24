-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaIsoMix
import GwPaper.CaIsoRad
import GwPaper.CaPopAvg
import GwPaper.CbLam4Basic

/-!
# Ca: the direction average of the Cameron-Martin density is `Λ₄(λ; |y|²)`

Classical identity `E_u exp(s⟨u, y⟩) = 2 I₁(s|y|)/(s|y|)` for `u` uniform on `S³`; checked with mpmath.

**Plan (avoids sphere integrals).** Let `ℓ(y)` be the left side; it is continuous and radial (CaIsoRad), so
`ℓ(y) = m(|y|²)` with `m(r) = ℓ(√r e₀)` continuous on `[0, ∞)`. By `ca_iso_law`, for all measurable `h ≥ 0`,
`∫⁻ h(|y|²) m(|y|²) d eta4 = ∫⁻ h d ncx2(λ) = ∫⁻ h · ncx2LR λ d chi2_4` (`GwQ1.ncx2_eq_withDensity_chi2`), and the
`|y|²`-law of `eta4` is `chi2 1` (= chi2_4; `GwQ4.law_sumsq_eq_ncx2` with `a = 0`, `GwQ4.ncx2_zero`), so
`(chi2 1).withDensity m = (chi2 1).withDensity ncx2LR`, hence `m = ncx2LR` `chi2 1`-a.e.
(`withDensity_eq_iff` / `ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite`). `chi2 1` has a positive density on
`(0,∞)` (`GwQ4.chiDens`), so a.e.-equal continuous functions agree on `(0,∞)` (`Continuous.ae_eq_iff_eq` for a
measure with full support on `Ioi 0`, or an open-set argument), and at `0` by continuity. Finally
`ncx2LR = Lam4` on `[0,∞)` (`ca_Lam4_eq_ncx2LR`). About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caisolam_twoF_meas : Measurable twoF := by
  unfold twoF
  fun_prop

private lemma caisolam_map : eta4.map twoF = GwQ1.chi2 1 := by
  have h := GwQ1.law_sumsq_eq_ncx2 (0 : V4) 0 (by simp)
  have hf : (fun x : V4 => ∑ k, (x k + (0 : V4) k) ^ 2) = twoF := by
    funext x; simp [twoF]
  rw [hf, GwQ1.ncx2_zero] at h
  exact h

private lemma caisolam_twoF_e0 (r : ℝ) (hr : 0 ≤ r) :
    twoF (Real.sqrt r • (Pi.single 0 1 : V4)) = r := by
  simp [twoF, Pi.single_apply, Real.sq_sqrt hr]

/-- The direction average `ℓ_λ(y)`. -/
private def caisolam_ell (lam : ℝ) (y : V4) : ℝ :=
  ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂eta4

/-- Its radial profile `m(r) = ℓ_λ(√r e₀)`. -/
private def caisolam_m (lam : ℝ) (r : ℝ) : ℝ := caisolam_ell lam (Real.sqrt r • (Pi.single 0 1 : V4))

private lemma caisolam_m_cont (lam : ℝ) : Continuous (caisolam_m lam) :=
  (ca_iso_cont lam).comp (Real.continuous_sqrt.smul continuous_const)

private lemma caisolam_m_rad (lam : ℝ) (y : V4) : caisolam_m lam (twoF y) = caisolam_ell lam y :=
  ca_iso_radial lam (caisolam_twoF_e0 _ (Finset.sum_nonneg fun i _ => sq_nonneg (y i)))

private lemma caisolam_m_nonneg (lam r : ℝ) : 0 ≤ caisolam_m lam r :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private lemma caisolam_ell_lin (lam : ℝ) (y : V4) : ENNReal.ofReal (caisolam_ell lam y) =
    ∫⁻ z, ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4 := by
  have := ca_eta4_prob
  exact ofReal_integral_eq_lintegral_ofReal (ca_iso_integrable lam y)
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)

private lemma caisolam_chi2_prob : IsProbabilityMeasure (GwQ1.chi2 1) := by
  have := ca_eta4_prob
  rw [← caisolam_map]
  exact (Measure.isProbabilityMeasure_map_iff caisolam_twoF_meas.aemeasurable).mpr this

private lemma caisolam_wd (lam : ℝ) (hlam : 0 ≤ lam) :
    (GwQ1.chi2 1).withDensity (fun r => ENNReal.ofReal (caisolam_m lam r)) =
      GwQ1.ncx2 lam.toNNReal := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← caisolam_map,
    lintegral_map ((caisolam_m_cont lam).measurable.ennreal_ofReal.indicator hs)
      caisolam_twoF_meas]
  have h1 := ca_iso_law lam hlam (s.indicator 1) (measurable_one.indicator hs)
  have h2 : ∀ y : V4, s.indicator (fun r => ENNReal.ofReal (caisolam_m lam r)) (twoF y) =
      s.indicator 1 (twoF y) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2)) ∂eta4 := by
    intro y
    rw [← caisolam_ell_lin, ← caisolam_m_rad]
    by_cases hy : twoF y ∈ s <;> simp [hy]
  simp_rw [h2]
  rw [h1, lintegral_indicator hs]
  simp

private lemma caisolam_ae (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ᵐ r ∂(GwQ1.chi2 1), ENNReal.ofReal (caisolam_m lam r) =
      ENNReal.ofReal (GwQ1.ncx2LR lam.toNNReal r) := by
  have := caisolam_chi2_prob
  have hwd := caisolam_wd lam hlam
  rw [GwQ1.ncx2_eq_withDensity_chi2, withDensity_eq_iff_of_sigmaFinite
    (caisolam_m_cont lam).measurable.ennreal_ofReal.aemeasurable
    (GwQ1.measurable_ncx2LR _).ennreal_ofReal.aemeasurable] at hwd
  exact hwd

private lemma caisolam_chiDens_meas : Measurable fun x => ENNReal.ofReal (GwQ1.chiDens 1 x) := by
  refine Measurable.ennreal_ofReal ?_
  unfold GwQ1.chiDens GwQ1.densF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma caisolam_ae_Ioi (lam : ℝ) (hlam : 0 ≤ lam) :
    caisolam_m lam =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r => Lam4 lam r := by
  have hwd := caisolam_ae lam hlam
  unfold GwQ1.chi2 at hwd
  rw [ae_withDensity_iff caisolam_chiDens_meas] at hwd
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hwd] with x hx hx0
  have hx0' : (0 : ℝ) < x := hx0
  have hd : ENNReal.ofReal (GwQ1.chiDens 1 x) ≠ 0 := by
    have : 0 < GwQ1.chiDens 1 x := by
      simp only [GwQ1.chiDens, hx0', ↓reduceIte, GwQ1.densF]
      positivity
    simpa using this
  have := hx hd
  rw [ENNReal.ofReal_eq_ofReal_iff (caisolam_m_nonneg lam x) (GwQ1.ncx2LR_nonneg _ _)] at this
  rw [this, ca_Lam4_eq_ncx2LR hlam hx0'.le]

theorem ca_iso_avg (lam : ℝ) (hlam : 0 ≤ lam) (y : V4) :
    ∫ z, Real.exp (Real.sqrt lam * ∑ i, unitDir z i * y i - lam / 2) ∂eta4 = Lam4 lam (twoF y) := by
  have hmc := caisolam_m_cont lam
  have hpair : Continuous fun r : ℝ => ((lam, r) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have hLc : Continuous fun r => Lam4 lam r := by
    have h := cbLam4_continuous.comp hpair
    rw [Function.comp_def] at h
    exact h
  have heq : EqOn (caisolam_m lam) (fun r => Lam4 lam r) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℝ)) (caisolam_ae_Ioi lam hlam) isOpen_Ioi
      hmc.continuousOn hLc.continuousOn
  have heq' : EqOn (caisolam_m lam) (fun r => Lam4 lam r) (Ici 0) :=
    heq.of_subset_closure hmc.continuousOn hLc.continuousOn Ioi_subset_Ici_self
      (by rw [closure_Ioi])
  change caisolam_ell lam y = _
  rw [← caisolam_m_rad]
  exact heq' (show (0 : ℝ) ≤ twoF y from Finset.sum_nonneg fun i _ => sq_nonneg (y i))

end GwPaper.Cr
