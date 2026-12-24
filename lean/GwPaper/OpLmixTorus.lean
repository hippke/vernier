-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpBessel
import GwPaper.OpTorusSub
import GwPaper.OpInner
import GwPaper.OpPrior

/-!
# OpLmixTorus: the mixture likelihood ratio of a physical torus is a product of two `I₀` factors

`Lmix ((torus μ).map (s • ·)) y = ell2 (s² aR2 μ) (circR y) · ell2 (s² aL2 μ) (circL y)` (50-digit check).

## Proof plan
1. `GWCeiling.Q11.Lmix π y = ∫ m, GwQ7.oracleLik m y ∂π`, `oracleLik m y = exp (∑ (m i y i − m i²/2))`. `integral_map` twice
   (`s • ·`, then the torus map; measurability `op_measurable_ampPhys`), so the integral is over `unifAng.prod unifAng` of
   `exp (s ⟨A, y⟩ − s² |A|²/2)`, `A = ampPhys μ ψ φ`; `|A|² = g(μ) = aR2 μ + aL2 μ` (`op_ampPhys_normSq`, `op_aR2_add_aL2`)
   is constant: factor `exp (−s² aR2/2) exp (−s² aL2/2)` out.
2. `unifAng.prod unifAng` integral of a continuous function = `(2π)⁻² ∫₀^{2π} ∫₀^{2π}` (`Measure.prod` of restricted Lebesgue
   measures = restriction of `volume` on `ℝ × ℝ`, `integral_prod`, `intervalIntegral.integral_of_le`, `Ico` vs `Ioc` a.e.).
3. `op_inner_ampPhys`: the exponent is `a cos(φ + 2ψ − θR) + b cos(φ − 2ψ − θL)` with `a = s √aR2 √circR`, `b = s √aL2 √circL`
   (polar form of `(yRr, yRi)`: `yRr = ρ cos θR`, `yRi = ρ sin θR`, `ρ = √circR` — `Complex.abs_mul_cos_arg`-type lemmas or
   `Real.cos_sub` with `θR = Complex.arg (yRr + yRi i)`; `op_circR_polar`). Apply `op_torus_sub` with
   `G α β = exp (a cos (α − θR) + b cos (β − θL))` (periodic, continuous), then Fubini for the product
   (`intervalIntegral.integral_const_mul`, `exp_add`) and `op_besI0_integral_shift` twice.
4. `exp (−λ/2) I₀(√(λu))` with `λ = s² aR2`, `u = circR y`: `√(s² aR2 circR) = |s| √aR2 √circR` and `I₀` is even
   (`besI0 (-x) = besI0 x`, even powers) — then `op_ell2_eq`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma oplt_unif_int (f : ℝ → ℝ) :
    ∫ x, f x ∂unifAng = (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), f x := by
  unfold unifAng
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, smul_eq_mul]

private lemma oplt_unif_integrable (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Integrable f (unifAng.prod unifAng) := by
  unfold unifAng
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict]
  refine Integrable.smul_measure (Integrable.smul_measure ?_ ?_) ?_
  · have : IntegrableOn f (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact this.mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  · simp [Real.pi_pos]
  · simp [Real.pi_pos]

private lemma oplt_unif_prod (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂(unifAng.prod unifAng) =
      (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), f (x, y)) := by
  rw [integral_prod _ (oplt_unif_integrable f hf), oplt_unif_int]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [oplt_unif_int]

private lemma oplt_polar (x y : ℝ) :
    ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = x ^ 2 + y ^ 2 ∧ x = ρ * Real.cos θ ∧ y = ρ * Real.sin θ := by
  refine ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  · exact (Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)).symm
  · exact (Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)).symm

private lemma oplt_besI0_neg (x : ℝ) : besI0 (-x) = besI0 x := by
  unfold besI0
  refine tsum_congr (fun k => ?_)
  rw [neg_div, Even.neg_pow ⟨k, by ring⟩]

private lemma oplt_aR2_nonneg (μ : ℝ) : 0 ≤ aR2 μ := by
  unfold aR2; positivity

private lemma oplt_aL2_nonneg (μ : ℝ) : 0 ≤ aL2 μ := by
  unfold aL2; positivity

/-- one factor: `exp (-(s² a)/2) I₀(√(s² a u))` in terms of `besI0 (s √a √u)`. -/
private lemma oplt_ell2 (s a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ell2 (s ^ 2 * a) u = Real.exp (-(s ^ 2 * a) / 2) * besI0 (s * Real.sqrt a * Real.sqrt u) := by
  rw [op_ell2_eq (by positivity) hu]
  congr 1
  have h : Real.sqrt (s ^ 2 * a * u) = |s| * Real.sqrt a * Real.sqrt u := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  rw [h]
  rcases abs_cases s with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]
  · rw [h1, show -s * Real.sqrt a * Real.sqrt u = -(s * Real.sqrt a * Real.sqrt u) by ring,
      oplt_besI0_neg]

theorem op_lmix_torus (μ s : ℝ) (y : V4) :
    GWCeiling.Q11.Lmix ((torus μ).map (fun A => s • A)) y =
      ell2 (s ^ 2 * aR2 μ) (circR y) * ell2 (s ^ 2 * aL2 μ) (circL y) := by
  obtain ⟨ρR, θR, hρR, hρR2, hxR, hyR⟩ := oplt_polar ((y 0 - y 3) / Real.sqrt 2) ((y 1 + y 2) / Real.sqrt 2)
  obtain ⟨ρL, θL, hρL, hρL2, hxL, hyL⟩ := oplt_polar ((y 0 + y 3) / Real.sqrt 2) ((y 1 - y 2) / Real.sqrt 2)
  have hcR : ρR = Real.sqrt (circR y) := by
    rw [← op_circR_polar, ← hρR2, Real.sqrt_sq hρR]
  have hcL : ρL = Real.sqrt (circL y) := by
    rw [← op_circL_polar, ← hρL2, Real.sqrt_sq hρL]
  set a : ℝ := s * Real.sqrt (aR2 μ) * ρR with ha
  set b : ℝ := s * Real.sqrt (aL2 μ) * ρL with hb
  set G : ℝ → ℝ → ℝ := fun α β => Real.exp (a * Real.cos (α - θR) + b * Real.cos (β - θL)) with hG
  set K : ℝ := Real.exp (-(s ^ 2 * aR2 μ) / 2) * Real.exp (-(s ^ 2 * aL2 μ) / 2) with hK
  have hpt : ∀ p : ℝ × ℝ, GwQ7.oracleLik (s • ampPhys μ p.1 p.2) y =
      K * G (p.2 + 2 * p.1) (p.2 - 2 * p.1) := by
    intro p
    obtain ⟨ψ, φ⟩ := p
    simp only
    unfold GwQ7.oracleLik
    have hsum : ∑ i, ((s • ampPhys μ ψ φ) i * y i - (s • ampPhys μ ψ φ) i ^ 2 / 2) =
        s * ∑ i, ampPhys μ ψ φ i * y i - s ^ 2 / 2 * ∑ i, ampPhys μ ψ φ i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, op_inner_ampPhys, op_ampPhys_normSq, ← op_aR2_add_aL2, hxR, hyR, hxL, hyL]
    rw [hK, hG, ha, hb, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.cos_sub (φ + 2 * ψ) θR, Real.cos_sub (φ - 2 * ψ) θL]
    ring
  have hGc : Continuous (Function.uncurry G) := by
    rw [hG]; fun_prop
  have h1 : ∀ α β, G (α + 2 * π) β = G α β := by
    intro α β; rw [hG]; simp only [sub_eq_add_neg, add_right_comm α, Real.cos_add_two_pi]
  have h2 : ∀ α β, G α (β + 2 * π) = G α β := by
    intro α β; rw [hG]; simp only [sub_eq_add_neg, add_right_comm β, Real.cos_add_two_pi]
  have hmeas : Measurable (fun p : ℝ × ℝ => ampPhys μ p.1 p.2) := op_measurable_ampPhys μ
  have hcont : Continuous (fun m : V4 => GwQ7.oracleLik m y) := by
    unfold GwQ7.oracleLik; fun_prop
  have hFc : Continuous (fun p : ℝ × ℝ => K * G (p.2 + 2 * p.1) (p.2 - 2 * p.1)) := by
    rw [hG]; fun_prop
  unfold GWCeiling.Q11.Lmix torus
  rw [Measure.map_map (by fun_prop) hmeas,
    integral_map ((measurable_const_smul s).comp hmeas).aemeasurable hcont.aestronglyMeasurable]
  have hcongr : (∫ p, GwQ7.oracleLik (((fun A : V4 => s • A) ∘ fun p : ℝ × ℝ => ampPhys μ p.1 p.2) p) y
      ∂(unifAng.prod unifAng)) = ∫ p, K * G (p.2 + 2 * p.1) (p.2 - 2 * p.1) ∂(unifAng.prod unifAng) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hcongr, oplt_unif_prod _ hFc]
  have hin : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * π), (fun p : ℝ × ℝ => K * G (p.2 + 2 * p.1) (p.2 - 2 * p.1)) (x, y)) =
      K * ∫ y in (0 : ℝ)..(2 * π), G (y + 2 * x) (y - 2 * x) := fun x => by
    simp only
    exact intervalIntegral.integral_const_mul _ _
  simp only [hin]
  rw [intervalIntegral.integral_const_mul, op_torus_sub G hGc h1 h2]
  have hprod : ∫ α in (0 : ℝ)..(2 * π), ∫ β in (0 : ℝ)..(2 * π), G α β =
      (2 * π * besI0 a) * (2 * π * besI0 b) := by
    have e1 : ∀ α : ℝ, ∫ β in (0 : ℝ)..(2 * π), G α β =
        Real.exp (a * Real.cos (α - θR)) * (2 * π * besI0 b) := by
      intro α
      rw [← op_besI0_integral_shift b θL, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun β _ => ?_)
      simp only [hG]
      rw [Real.exp_add]
    simp only [e1]
    rw [intervalIntegral.integral_mul_const, op_besI0_integral_shift a θR]
  rw [hprod, oplt_ell2 s _ _ (oplt_aR2_nonneg μ) (by unfold circR; positivity),
    oplt_ell2 s _ _ (oplt_aL2_nonneg μ) (by unfold circL; positivity), ← hcR, ← hcL, hK, ← ha, ← hb]
  have hpi : (2 * π) ≠ 0 := by positivity
  field_simp

end GwPaper.Op
