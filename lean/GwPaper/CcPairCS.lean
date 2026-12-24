-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcRadial

/-!
# CcPairCS: radial functions of a pair with `eta4` marginals: integrability and Cauchy-Schwarz (package)

Let `μ` be a probability measure on `ℝ⁴ × ℝ⁴` whose two marginals are `eta4`, and `F, G` measurable with
`∫ F² w, ∫ G² w < ∞` (`w = x e^{-x}` on `(0,∞)`). Then
* `cc_marg_sq1`, `cc_marg_sq2`: `∫ F(|p.1|²/2)² dμ = ∫ F² w` (and the same for `p.2`), with integrability;
* `cc_pair_integrable`: `F(|p.1|²/2) G(|p.2|²/2)` is `μ`-integrable;
* `cc_pair_cs`: `|∫ F(|p.1|²/2) G(|p.2|²/2) dμ| ≤ √(∫ F² w) √(∫ G² w)`.
Applied to `μ = ccPair g` (marginals: CcLaws `cc_pair_map_fst/snd`). This is the boundedness of the bilinear form
`B(F, G) = E F(x) G(x')` used in the Parseval limit (CcPairSeries).

## Proof plan
1. `cc_marg_sq1`: `integral_map` along `Prod.fst` (measurable; integrand measurable): `∫ F(|p.1|²/2)² dμ =
   ∫ F(|z|²/2)² d eta4` (`h1`), then CcRadial `cc_integral_twoF` with `Φ y = F (y/2)^2` (`Φ (2x) = F x ^ 2`,
   `mul_div_cancel_left₀`). Integrability: `integrable_map_measure` + `cc_integrable_twoF_iff`.
2. `cc_pair_integrable`: `MemLp _ 2 μ` for both factors (`memLp_two_iff_integrable_sq` and step 1),
   `MemLp.integrable_mul` (Hölder with `p = q = 2`).
3. `cc_pair_cs`: `abs_integral_le_integral_abs` (`norm_integral_le_integral_norm`), then
   `integral_mul_le_Lp_mul_Lq_of_nonneg` (`Real.HolderConjugate.two_two`, functions `|F ∘ …|`, `|G ∘ …|`), and
   `(∫ |F|^2)^{1/2} = √(∫ F² w)` (step 1, `Real.sqrt_eq_rpow`, `sq_abs`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ccpcs_twoF_meas : Measurable (fun z : V4 => twoF z) := by
  unfold twoF; fun_prop

theorem ccpcs_sq {μ : Measure (V4 × V4)} {φ : V4 × V4 → V4} (hφ : Measurable φ)
    (h : μ.map φ = eta4) {F : ℝ → ℝ} (hF : Measurable F)
    (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    Integrable (fun p : V4 × V4 => F (twoF (φ p) / 2) ^ 2) μ ∧
      ∫ p, F (twoF (φ p) / 2) ^ 2 ∂μ = ∫ x in Ioi (0 : ℝ), F x ^ 2 * x * Real.exp (-x) := by
  set Φ : ℝ → ℝ := fun y => F (y / 2) ^ 2 with hΦ
  have hΦm : Measurable Φ := (hF.comp (measurable_id.div_const 2)).pow_const 2
  have hΦ2 : ∀ x : ℝ, Φ (2 * x) = F x ^ 2 := by
    intro x; simp only [hΦ]; rw [mul_div_cancel_left₀ _ (two_ne_zero)]
  have hg : Measurable (fun z : V4 => Φ (twoF z)) := hΦm.comp ccpcs_twoF_meas
  have hfun : (fun p : V4 × V4 => F (twoF (φ p) / 2) ^ 2) = (fun z : V4 => Φ (twoF z)) ∘ φ := rfl
  have hint : IntegrableOn (fun x => Φ (2 * x) * x * Real.exp (-x)) (Ioi 0) := by
    simpa only [hΦ2] using hF2
  constructor
  · rw [hfun, ← integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable, h]
    exact (cc_integrable_twoF_iff hΦm).2 hint
  · rw [hfun]
    show ∫ p, (fun z : V4 => Φ (twoF z)) (φ p) ∂μ = _
    rw [← integral_map hφ.aemeasurable hg.aestronglyMeasurable, h, cc_integral_twoF hΦm]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => by simp only [hΦ2])


theorem cc_marg_sq1 {μ : Measure (V4 × V4)} [IsProbabilityMeasure μ] (h1 : μ.map Prod.fst = eta4)
    {F : ℝ → ℝ} (hF : Measurable F) (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    Integrable (fun p : V4 × V4 => F (twoF p.1 / 2) ^ 2) μ ∧
      ∫ p, F (twoF p.1 / 2) ^ 2 ∂μ = ∫ x in Ioi (0 : ℝ), F x ^ 2 * x * Real.exp (-x) := by
  exact ccpcs_sq measurable_fst h1 hF hF2

theorem cc_marg_sq2 {μ : Measure (V4 × V4)} [IsProbabilityMeasure μ] (h2 : μ.map Prod.snd = eta4)
    {F : ℝ → ℝ} (hF : Measurable F) (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    Integrable (fun p : V4 × V4 => F (twoF p.2 / 2) ^ 2) μ ∧
      ∫ p, F (twoF p.2 / 2) ^ 2 ∂μ = ∫ x in Ioi (0 : ℝ), F x ^ 2 * x * Real.exp (-x) := by
  exact ccpcs_sq measurable_snd h2 hF hF2

theorem cc_pair_integrable {μ : Measure (V4 × V4)} [IsProbabilityMeasure μ]
    (h1 : μ.map Prod.fst = eta4) (h2 : μ.map Prod.snd = eta4) {F G : ℝ → ℝ} (hF : Measurable F)
    (hG : Measurable G) (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (hG2 : IntegrableOn (fun x => G x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    Integrable (fun p : V4 × V4 => F (twoF p.1 / 2) * G (twoF p.2 / 2)) μ := by
  have hFm : Measurable (fun p : V4 × V4 => F (twoF p.1 / 2)) :=
    hF.comp ((ccpcs_twoF_meas.comp measurable_fst).div_const 2)
  have hGm : Measurable (fun p : V4 × V4 => G (twoF p.2 / 2)) :=
    hG.comp ((ccpcs_twoF_meas.comp measurable_snd).div_const 2)
  have hA := (cc_marg_sq1 h1 hF hF2).1
  have hB := (cc_marg_sq2 h2 hG hG2).1
  have mA : MemLp (fun p : V4 × V4 => F (twoF p.1 / 2)) 2 μ :=
    (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hA
  have mB : MemLp (fun p : V4 × V4 => G (twoF p.2 / 2)) 2 μ :=
    (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hB
  exact mA.integrable_mul mB

theorem cc_pair_cs {μ : Measure (V4 × V4)} [IsProbabilityMeasure μ]
    (h1 : μ.map Prod.fst = eta4) (h2 : μ.map Prod.snd = eta4) {F G : ℝ → ℝ} (hF : Measurable F)
    (hG : Measurable G) (hF2 : IntegrableOn (fun x => F x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (hG2 : IntegrableOn (fun x => G x ^ 2 * x * Real.exp (-x)) (Ioi 0)) :
    |∫ p, F (twoF p.1 / 2) * G (twoF p.2 / 2) ∂μ| ≤
      Real.sqrt (∫ x in Ioi (0 : ℝ), F x ^ 2 * x * Real.exp (-x)) *
        Real.sqrt (∫ x in Ioi (0 : ℝ), G x ^ 2 * x * Real.exp (-x)) := by
  set a : V4 × V4 → ℝ := fun p => F (twoF p.1 / 2) with ha
  set b : V4 × V4 → ℝ := fun p => G (twoF p.2 / 2) with hb
  have hFm : Measurable a := hF.comp ((ccpcs_twoF_meas.comp measurable_fst).div_const 2)
  have hGm : Measurable b := hG.comp ((ccpcs_twoF_meas.comp measurable_snd).div_const 2)
  obtain ⟨hA, hA'⟩ := cc_marg_sq1 h1 hF hF2
  obtain ⟨hB, hB'⟩ := cc_marg_sq2 h2 hG hG2
  have mA : MemLp a 2 μ := (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).2 hA
  have mB : MemLp b 2 μ := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hB
  have hint : Integrable (fun p => a p * b p) μ := mA.integrable_mul mB
  have nA : MemLp (fun p => |a p|) (ENNReal.ofReal 2) μ := by
    simpa [ENNReal.ofReal_ofNat] using mA.norm
  have nB : MemLp (fun p => |b p|) (ENNReal.ofReal 2) μ := by
    simpa [ENNReal.ofReal_ofNat] using mB.norm
  have h0 : |∫ p, a p * b p ∂μ| ≤ ∫ p, |a p| * |b p| ∂μ := by
    have := norm_integral_le_integral_norm (μ := μ) (fun p => a p * b p)
    simpa [abs_mul] using this
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun p => abs_nonneg (a p))) (Eventually.of_forall (fun p => abs_nonneg (b p))) nA nB
  have e1 : ∫ p, |a p| ^ (2 : ℝ) ∂μ = ∫ x in Ioi (0 : ℝ), F x ^ 2 * x * Real.exp (-x) := by
    rw [← hA']
    refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
    simp only [ha, Real.rpow_two, sq_abs]
  have e2 : ∫ p, |b p| ^ (2 : ℝ) ∂μ = ∫ x in Ioi (0 : ℝ), G x ^ 2 * x * Real.exp (-x) := by
    rw [← hB']
    refine integral_congr_ae (Eventually.of_forall (fun p => ?_))
    simp only [hb, Real.rpow_two, sq_abs]
  rw [e1, e2] at h3
  refine h0.trans (h3.trans (le_of_eq ?_))
  simp only [Real.sqrt_eq_rpow]

end GwPaper.Cr
