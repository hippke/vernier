-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpChi2Pair

/-!
# OpProdCapMass: Gaussian mass of a product cap

`∫ prodCap H₁ H₂ dμn 4 = mass2 H₁ · mass2 H₂`.

## Proof plan
`op_chi2_pair` with `F u v = (H₁ u H₂ v + H₂ u H₁ v)/2` (measurable: continuous; bounded on the quadrant by `B₁ B₂` from
`Prof2.bdd`, `Prof2.nonneg`); then Fubini on the product of the two `Ioi 0` integrals (`integral_prod_mul`-style:
`∫∫ f(u) g(v) = (∫ f)(∫ g)`, `MeasureTheory.integral_mul_left`/`integral_mul_right` after `integral_integral` rewriting) — both terms
equal `mass2 H₁ · mass2 H₂`; integrability of `H ρ₂` on `Ioi 0`: bounded times integrable `ρ₂` (`integrableOn_exp_neg`-type,
`Integrable.bdd_mul`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_prodCap_mass {lR lL : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 lR H1) (h2 : Prof2 lL H2) :
    ∫ z, prodCap H1 H2 z ∂GWCeiling.Q10.μn 4 = mass2 H1 * mass2 H2 := by
  set F : ℝ → ℝ → ℝ := fun u v => (H1 u * H2 v + H2 u * H1 v) / 2 with hFdef
  have c1 : Continuous H1 := h1.smooth.continuous
  have c2 : Continuous H2 := h2.smooth.continuous
  have hFm : Measurable (Function.uncurry F) := by
    have : Continuous (Function.uncurry F) := by
      simp only [hFdef]
      fun_prop
    exact this.measurable
  obtain ⟨B1, hB1⟩ := h1.bdd
  obtain ⟨B2, hB2⟩ := h2.bdd
  have hB : ∀ u v, 0 ≤ u → 0 ≤ v → |F u v| ≤ B1 * B2 := by
    intro u v _ _
    have p1 : H1 u * H2 v ≤ B1 * B2 :=
      mul_le_mul (hB1 u) (hB2 v) (h2.nonneg v) (le_trans (h1.nonneg u) (hB1 u))
    have p2 : H2 u * H1 v ≤ B2 * B1 :=
      mul_le_mul (hB2 u) (hB1 v) (h1.nonneg v) (le_trans (h2.nonneg u) (hB2 u))
    have n : 0 ≤ F u v := by
      simp only [hFdef]
      have := mul_nonneg (h1.nonneg u) (h2.nonneg v)
      have := mul_nonneg (h2.nonneg u) (h1.nonneg v)
      linarith
    rw [abs_of_nonneg n]
    simp only [hFdef]
    nlinarith [p1, p2]
  have hrho : IntegrableOn rho2 (Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * x) / 2) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (show (0 : ℝ) < 1 / 2 by norm_num)).div_const 2
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    show Real.exp (-(1 / 2) * x) / 2 = Real.exp (-x / 2) / 2
    congr 2
    ring
  have hg1 : IntegrableOn (fun u => H1 u * rho2 u) (Ioi (0 : ℝ)) := by
    refine hrho.bdd_mul (c := B1) c1.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h1.nonneg x)]
    exact hB1 x
  have hg2 : IntegrableOn (fun u => H2 u * rho2 u) (Ioi (0 : ℝ)) := by
    refine hrho.bdd_mul (c := B2) c2.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h2.nonneg x)]
    exact hB2 x
  have inner : ∀ u, ∫ v in Ioi (0 : ℝ), F u v * rho2 u * rho2 v =
      (H1 u * rho2 u) * (mass2 H2 / 2) + (H2 u * rho2 u) * (mass2 H1 / 2) := by
    intro u
    have e : (fun v => F u v * rho2 u * rho2 v) = fun v =>
        (H1 u * rho2 u) * ((1 / 2) * (H2 v * rho2 v)) + (H2 u * rho2 u) * ((1 / 2) * (H1 v * rho2 v)) := by
      funext v
      simp only [hFdef]
      ring
    rw [e, integral_add (hg2.const_mul _ |>.const_mul _) (hg1.const_mul _ |>.const_mul _)]
    simp only [integral_const_mul, mass2]
    ring
  have outer : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), F u v * rho2 u * rho2 v =
      ∫ u in Ioi (0 : ℝ), ((H1 u * rho2 u) * (mass2 H2 / 2) + (H2 u * rho2 u) * (mass2 H1 / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u _ => inner u)
  have hL : ∫ z, prodCap H1 H2 z ∂GWCeiling.Q10.μn 4 =
      ∫ z, F (circR z) (circL z) ∂GWCeiling.Q10.μn 4 := rfl
  rw [hL, op_chi2_pair F hFm (B1 * B2) hB, outer]
  rw [integral_add (hg1.mul_const _) (hg2.mul_const _)]
  simp only [integral_mul_const, mass2]
  ring

end GwPaper.Op
