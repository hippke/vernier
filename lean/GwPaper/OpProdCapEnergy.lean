-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpChi2Pair
import GwPaper.OpProdCapReg

/-!
# OpProdCapEnergy: gradient energy of a product cap

`∫ |∇ prodCap H₁ H₂|² dμn 4 ≤ en2 H₁ · sq2 H₂ + sq2 H₁ · en2 H₂`.

## Proof plan
* Pointwise: `∇prodCap = (∇f + ∇g)/2` with `f = H₁(R)H₂(L)`, `g = H₂(R)H₁(L)` (`fderiv_add`, `fderiv_const_mul`), so
  `|∇prodCap|² ≤ (|∇f|² + |∇g|²)/2` (`(a+b)² ≤ 2a² + 2b²` per coordinate, `Finset.sum_le_sum`).
* `op_grad_prod_sq` for `f` and for `g`; integrate with `op_chi2_pair` (`F u v = 4u H₁'(u)² H₂(v)² + H₁(u)² 4v H₂'(v)²`, bounded on
  the quadrant by `Prof2.gbdd`/`Prof2.bdd`; measurable: `deriv` of a `C¹` function is continuous, `ContDiff.continuous_deriv`);
  each product integral factorises (Fubini, as in OpProdCapMass) into `en2 H₁ · sq2 H₂` resp. `sq2 H₁ · en2 H₂`; the term for `g`
  gives the same two products in the other order; average.
* Integrability of `|∇prodCap|²` (needed for `integral_mono`): bounded (from `op_prodCap_reg`) on a probability space.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

private lemma opce_circR_nonneg (y : V4) : 0 ≤ circR y := by unfold circR; positivity
private lemma opce_circL_nonneg (y : V4) : 0 ≤ circL y := by unfold circL; positivity
private lemma opce_circR_cont : Continuous circR := by unfold circR; fun_prop
private lemma opce_circL_cont : Continuous circL := by unfold circL; fun_prop

private lemma opce_sep {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) {bA bB : ℝ}
    (hbA : ∀ u, 0 ≤ u → |A u| ≤ bA) (hbB : ∀ u, 0 ≤ u → |B u| ≤ bB) :
    Integrable (fun z => A (circR z) * B (circL z)) (GWCeiling.Q10.μn 4) ∧
      ∫ z, A (circR z) * B (circL z) ∂GWCeiling.Q10.μn 4 =
        (∫ u in Ioi (0 : ℝ), A u * rho2 u) * ∫ v in Ioi (0 : ℝ), B v * rho2 v := by
  have hb : ∀ u v, 0 ≤ u → 0 ≤ v → |A u * B v| ≤ bA * bB := by
    intro u v hu hv
    rw [abs_mul]
    exact mul_le_mul (hbA u hu) (hbB v hv) (abs_nonneg _) (le_trans (abs_nonneg _) (hbA u hu))
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound (C := bA * bB) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((hA.comp opce_circR_cont.measurable).mul (hB.comp opce_circL_cont.measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hb _ _ (opce_circR_nonneg z) (opce_circL_nonneg z)
  · have hF : Measurable (Function.uncurry fun u v => A u * B v) :=
      (hA.comp measurable_fst).mul (hB.comp measurable_snd)
    have := op_chi2_pair (fun u v => A u * B v) hF (bA * bB) hb
    rw [this]
    have e : ∀ u v : ℝ, A u * B v * rho2 u * rho2 v = (A u * rho2 u) * (B v * rho2 v) := fun u v => by ring
    simp_rw [e, integral_const_mul, integral_mul_const]

private lemma opce_gradsq {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2) (z : V4) :
    ∑ i, GWCeiling.Q10.grad (prodCap H1 H2) z i ^ 2 ≤
      ((4 * circR z * deriv H1 (circR z) ^ 2 * H2 (circL z) ^ 2 +
          H1 (circR z) ^ 2 * (4 * circL z * deriv H2 (circL z) ^ 2)) +
        (4 * circR z * deriv H2 (circR z) ^ 2 * H1 (circL z) ^ 2 +
          H2 (circR z) ^ 2 * (4 * circL z * deriv H1 (circL z) ^ 2))) / 2 := by
  have hc : ∀ {H : ℝ → ℝ} (_ : ContDiff ℝ 1 H) , ContDiff ℝ 1 (fun x : V4 => H (circR x)) ∧
      ContDiff ℝ 1 (fun x : V4 => H (circL x)) := by
    intro H hH
    have cR : ContDiff ℝ 1 circR := by unfold circR; fun_prop
    have cL : ContDiff ℝ 1 circL := by unfold circL; fun_prop
    exact ⟨hH.comp cR, hH.comp cL⟩
  have hF12 : ContDiff ℝ 1 (fun x : V4 => H1 (circR x) * H2 (circL x)) :=
    (hc h1.smooth).1.mul (hc h2.smooth).2
  have hF21 : ContDiff ℝ 1 (fun x : V4 => H2 (circR x) * H1 (circL x)) :=
    (hc h2.smooth).1.mul (hc h1.smooth).2
  have hg : ∀ i, GWCeiling.Q10.grad (prodCap H1 H2) z i =
      (GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) z i +
        GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) z i) / 2 := by
    intro i
    have d12 : DifferentiableAt ℝ (fun x : V4 => H1 (circR x) * H2 (circL x)) z :=
      (hF12.differentiable one_ne_zero) z
    have d21 : DifferentiableAt ℝ (fun x : V4 => H2 (circR x) * H1 (circL x)) z :=
      (hF21.differentiable one_ne_zero) z
    unfold GWCeiling.Q10.grad
    have e : prodCap H1 H2 = fun y => (1 / 2 : ℝ) • ((fun x : V4 => H1 (circR x) * H2 (circL x)) y +
        (fun x : V4 => H2 (circR x) * H1 (circL x)) y) := by
      funext y; simp [prodCap, smul_eq_mul]; ring
    have hh : HasFDerivAt (prodCap H1 H2) ((1 / 2 : ℝ) • (fderiv ℝ (fun x : V4 => H1 (circR x) * H2 (circL x)) z +
        fderiv ℝ (fun x : V4 => H2 (circR x) * H1 (circL x)) z)) z := by
      rw [e]; exact (d12.hasFDerivAt.fun_add d21.hasFDerivAt).const_smul (1 / 2 : ℝ)
    rw [hh.fderiv]
    simp
    ring
  have p1 := op_grad_prod_sq h1.smooth h2.smooth z
  have p2 := op_grad_prod_sq h2.smooth h1.smooth z
  calc ∑ i, GWCeiling.Q10.grad (prodCap H1 H2) z i ^ 2
      ≤ ∑ i, ((GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) z i) ^ 2 +
          (GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) z i) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hg i]
        nlinarith [sq_nonneg (GWCeiling.Q10.grad (fun x : V4 => H1 (circR x) * H2 (circL x)) z i -
          GWCeiling.Q10.grad (fun x : V4 => H2 (circR x) * H1 (circL x)) z i)]
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, p1, p2]

theorem op_prodCap_energy {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2) :
    ∫ z, ∑ i, GWCeiling.Q10.grad (prodCap H1 H2) z i ^ 2 ∂GWCeiling.Q10.μn 4 ≤
      en2 H1 * sq2 H2 + sq2 H1 * en2 H2 := by
  obtain ⟨B1, hB1⟩ := h1.bdd
  obtain ⟨B2, hB2⟩ := h2.bdd
  obtain ⟨D1, hD1⟩ := h1.gbdd
  obtain ⟨D2, hD2⟩ := h2.gbdd
  have m1 : Measurable (deriv H1) := measurable_deriv H1
  have m2 : Measurable (deriv H2) := measurable_deriv H2
  have c1 : Continuous H1 := h1.smooth.continuous
  have c2 : Continuous H2 := h2.smooth.continuous
  -- the four building blocks
  have bE : ∀ {H : ℝ → ℝ} {D : ℝ}, (∀ u, 0 ≤ u → u * deriv H u ^ 2 ≤ D) →
      ∀ u, 0 ≤ u → |4 * u * deriv H u ^ 2| ≤ 4 * D := by
    intro H D hD u hu
    have : 0 ≤ 4 * u * deriv H u ^ 2 := by positivity
    rw [abs_of_nonneg this]
    have := hD u hu
    nlinarith
  have bS : ∀ {H : ℝ → ℝ} {B : ℝ}, (∀ u, 0 ≤ H u) → (∀ u, H u ≤ B) →
      ∀ u : ℝ, 0 ≤ u → |H u ^ 2| ≤ B ^ 2 := by
    intro H B hn hb u _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hn u) (hb u) 2
  have mE : ∀ {H : ℝ → ℝ}, Measurable (deriv H) → Measurable (fun u : ℝ => 4 * u * deriv H u ^ 2) := by
    intro H m; fun_prop
  have mS : ∀ {H : ℝ → ℝ}, Continuous H → Measurable (fun u : ℝ => H u ^ 2) := by
    intro H c; exact (c.pow 2).measurable
  have s1 := opce_sep (mE m1) (mS c2) (bE hD1) (bS h2.nonneg hB2)       -- en H1 * sq H2
  have s2 := opce_sep (mS c1) (mE m2) (bS h1.nonneg hB1) (bE hD2)       -- sq H1 * en H2
  have s3 := opce_sep (mE m2) (mS c1) (bE hD2) (bS h1.nonneg hB1)       -- en H2 * sq H1
  have s4 := opce_sep (mS c2) (mE m1) (bS h2.nonneg hB2) (bE hD1)       -- sq H2 * en H1
  -- the dominating integrand
  set Φ : V4 → ℝ := fun z =>
    ((4 * circR z * deriv H1 (circR z) ^ 2 * H2 (circL z) ^ 2 +
          H1 (circR z) ^ 2 * (4 * circL z * deriv H2 (circL z) ^ 2)) +
        (4 * circR z * deriv H2 (circR z) ^ 2 * H1 (circL z) ^ 2 +
          H2 (circR z) ^ 2 * (4 * circL z * deriv H1 (circL z) ^ 2))) / 2 with hΦ
  have hΦint : Integrable Φ (GWCeiling.Q10.μn 4) := by
    have i12 : Integrable (fun z : V4 => 4 * circR z * deriv H1 (circR z) ^ 2 * H2 (circL z) ^ 2 +
        H1 (circR z) ^ 2 * (4 * circL z * deriv H2 (circL z) ^ 2)) (GWCeiling.Q10.μn 4) := s1.1.add s2.1
    have i34 : Integrable (fun z : V4 => 4 * circR z * deriv H2 (circR z) ^ 2 * H1 (circL z) ^ 2 +
        H2 (circR z) ^ 2 * (4 * circL z * deriv H1 (circL z) ^ 2)) (GWCeiling.Q10.μn 4) := s3.1.add s4.1
    exact (i12.add i34).div_const 2
  have hΦval : ∫ z, Φ z ∂GWCeiling.Q10.μn 4 = en2 H1 * sq2 H2 + sq2 H1 * en2 H2 := by
    have i12 : Integrable (fun z : V4 => 4 * circR z * deriv H1 (circR z) ^ 2 * H2 (circL z) ^ 2 +
        H1 (circR z) ^ 2 * (4 * circL z * deriv H2 (circL z) ^ 2)) (GWCeiling.Q10.μn 4) := s1.1.add s2.1
    have i34 : Integrable (fun z : V4 => 4 * circR z * deriv H2 (circR z) ^ 2 * H1 (circL z) ^ 2 +
        H2 (circR z) ^ 2 * (4 * circL z * deriv H1 (circL z) ^ 2)) (GWCeiling.Q10.μn 4) := s3.1.add s4.1
    rw [hΦ]
    rw [integral_div, integral_add i12 i34, integral_add s1.1 s2.1,
      integral_add s3.1 s4.1, s1.2, s2.2, s3.2, s4.2]
    simp only [en2, sq2]
    ring
  -- LHS integrable
  obtain ⟨Bh, Bd, hR⟩ := op_prodCap_reg h1 h2
  have hLint : Integrable (fun z => ∑ i, GWCeiling.Q10.grad (prodCap H1 H2) z i ^ 2) (GWCeiling.Q10.μn 4) := by
    refine Integrable.of_bound (C := 4 * Bd ^ 2) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine (Continuous.aestronglyMeasurable ?_)
      exact continuous_finsetSum _ fun i _ => (hR.grad_cont i).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      calc ∑ i, GWCeiling.Q10.grad (prodCap H1 H2) z i ^ 2 ≤ ∑ _i : Fin 4, Bd ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := hR.gbdd z i
            exact sq_le_sq' (by linarith [abs_le.mp this]) (by linarith [abs_le.mp this])
        _ = 4 * Bd ^ 2 := by simp
  rw [← hΦval]
  exact integral_mono hLint hΦint (opce_gradsq h1 h2)

theorem op_mass2_nonneg {lam : ℝ} {H : ℝ → ℝ} (h : Prof2 lam H) : 0 ≤ mass2 H := by
  unfold mass2
  refine setIntegral_nonneg measurableSet_Ioi fun u _ => ?_
  have : 0 ≤ rho2 u := by unfold rho2; positivity
  exact mul_nonneg (h.nonneg u) this

theorem op_sq2_nonneg (H : ℝ → ℝ) : 0 ≤ sq2 H := by
  unfold sq2
  refine setIntegral_nonneg measurableSet_Ioi fun u _ => ?_
  have : 0 ≤ rho2 u := by unfold rho2; positivity
  exact mul_nonneg (sq_nonneg _) this

theorem op_en2_nonneg (H : ℝ → ℝ) : 0 ≤ en2 H := by
  unfold en2
  refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
  have : 0 ≤ rho2 u := by unfold rho2; positivity
  have hu' : (0 : ℝ) < u := hu
  positivity

end GwPaper.Op
