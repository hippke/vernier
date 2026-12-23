-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussFejerChar

/-!
# Domination of a bounded label density by the Fejér reference law (package `GaussFejerDomin`)

Source: GE.md Thm 2.1 Step 2: `ρ_λ ≤ ρmax 1_Box ≤ (π²/4) ρmax |Box| q`. For a probability measure `μ` on labels with
`μ.map lam ≤ ρmax • Leb|Box` and every continuous bounded `f ≥ 0`:
`∫ f(lam θ) dμ ≤ (π²/4) ρmax l1 l2 l3 ∫ f q`.

Proof plan. `integral_map` (`hlam.aemeasurable`, `hf.aestronglyMeasurable`); `MeasureTheory.integral_mono_measure`
with `hdens` (integrability of the bounded continuous `f` on the finite measure `ρmax • Leb|Box`:
`Integrable.mono'` of a constant, `isFiniteMeasure_restrict` via `measure_Icc_lt_top`-type finiteness of the box,
`Real.volume_Icc` and `Measure.volume_eq_prod`); `integral_smul_measure` (`ENNReal.toReal_ofReal hρ`);
on the box `f ≤ (π²/4) l1 l2 l3 f q` (`fejerRef_ge_on_box`), `setIntegral_mono_on`; then
`∫_Box f q ≤ ∫ f q` (`setIntegral_le_integral`, `f q ≥ 0`, integrable as bounded × integrable:
`Integrable.bdd_mul`/`Integrable.mul_bdd` with `fejerRef_integrable`).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem integral_le_fejerRef {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam) {a1 a2 a3 l1 l2 l3 ρmax : ℝ} (hl1 : 0 < l1)
    (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 ≤ ρmax)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfb : ∃ M, ∀ x, f x ≤ M) :
    ∫ θ, f (lam θ) ∂μ ≤
      Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) * ∫ x, f x * fejerRef a1 a2 a3 l1 l2 l3 x := by
  set box := labelBox a1 a2 a3 l1 l2 l3 with hbox_def
  set q := fejerRef a1 a2 a3 l1 l2 l3 with hq_def
  set c : ℝ := Real.pi ^ 2 / 4 * (l1 * l2 * l3) with hc_def
  have hL : 0 < l1 * l2 * l3 := by positivity
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hcompact : IsCompact box := by
    rw [hbox_def, labelBox]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  -- `f` is integrable on the box (continuous on a compact set)
  have hfbox : IntegrableOn f box := hf.continuousOn.integrableOn_compact hcompact
  -- `f q` is integrable: bounded times integrable
  have hfq : Integrable (fun x => f x * q x) := by
    obtain ⟨M, hM⟩ := hfb
    refine Integrable.bdd_mul (c := M) (fejerRef_integrable hl1 hl2 hl3 hFT)
      hf.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hM x
  -- Step 1: push the expectation forward to the label space
  have h1 : ∫ θ, f (lam θ) ∂μ = ∫ x, f x ∂(μ.map lam) :=
    (integral_map hlam.aemeasurable hf.aestronglyMeasurable).symm
  -- Step 2: compare the pushforward with the scaled Lebesgue measure on the box
  have hint : Integrable f (ENNReal.ofReal ρmax • volume.restrict box) :=
    hfbox.smul_measure ENNReal.ofReal_ne_top
  have h2 : ∫ x, f x ∂(μ.map lam) ≤ ∫ x, f x ∂(ENNReal.ofReal ρmax • volume.restrict box) :=
    integral_mono_measure hdens (ae_of_all _ hf0) hint
  rw [integral_smul_measure, ENNReal.toReal_ofReal hρ, smul_eq_mul] at h2
  -- Step 3: on the box, `f ≤ c * (f q)` since `c * q ≥ 1` there
  have hpt : ∀ x ∈ box, f x ≤ c * (f x * q x) := by
    intro x hx
    have hqx : 4 / (Real.pi ^ 2 * (l1 * l2 * l3)) ≤ q x := fejerRef_ge_on_box hl1 hl2 hl3 hx
    have hcq : 1 ≤ c * q x := by
      have hc0 : 0 ≤ c := by positivity
      calc (1 : ℝ) = c * (4 / (Real.pi ^ 2 * (l1 * l2 * l3))) := by
            rw [hc_def]; field_simp
        _ ≤ c * q x := mul_le_mul_of_nonneg_left hqx hc0
    calc f x = f x * 1 := (mul_one _).symm
      _ ≤ f x * (c * q x) := mul_le_mul_of_nonneg_left hcq (hf0 x)
      _ = c * (f x * q x) := by ring
  have h3 : ∫ x in box, f x ≤ ∫ x in box, c * (f x * q x) :=
    setIntegral_mono_on hfbox (hfq.const_mul c).integrableOn
      (by rw [hbox_def]; exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measurableSet)
      hpt
  -- Step 4: drop the restriction to the box (the integrand is nonnegative)
  have h4 : ∫ x in box, c * (f x * q x) ≤ ∫ x, c * (f x * q x) :=
    setIntegral_le_integral (hfq.const_mul c) (ae_of_all _ (fun x => by
      have := hf0 x
      have hq0 : 0 ≤ q x := fejerRef_nonneg hl1 hl2 hl3 x
      positivity))
  have h5 : ∫ x, c * (f x * q x) = c * ∫ x, f x * q x := integral_const_mul c _
  -- Combine
  have hρc : 0 ≤ ρmax := hρ
  calc ∫ θ, f (lam θ) ∂μ = ∫ x, f x ∂(μ.map lam) := h1
    _ ≤ ρmax * ∫ x in box, f x := h2
    _ ≤ ρmax * (c * ∫ x, f x * q x) := by
        rw [← h5]
        exact mul_le_mul_of_nonneg_left (h3.trans h4) hρc
    _ = Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) * ∫ x, f x * q x := by
        rw [hc_def]; ring

end GwExponent.Algebra
