-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbObsMeas
import GwPaper.CbLamPopMix
import GwPaper.CbFieldBasic

/-!
# Cb: `lrPop` of an observed continuous path as an iterated lintegral over `(θ, c)`

For any field `Y` with continuous paths:
`ofReal (lrPop D (obs0 Y q)) = ofReal (vol⁻¹) · ∫⁻_K ∫⁻_{[0,1]} ofReal Λ₄(λ(D,c); |Y_θ(q)|²) dc dθ`.

## Proof plan
* `cbLrPop_obs0`: `lrPop D (obs0 Y q) = V⁻¹ * ∫_K LamPop D (twoF (Y θ q))`.
* `ENNReal.ofReal_mul (inv_nonneg.2 toReal_nonneg)`.
* `ofReal_integral_eq_lintegral_ofReal`: integrand continuous on the compact `K`
  (`cbLamPop_continuous`, `cbTwoF_continuous`, `hYc q`; `ContinuousOn.integrableOn_compact cbKbox_compact`),
  non-negative (`cbLamPop_nonneg`, `cbTwoF_nonneg`).
* Pointwise in `θ`: `LamPop D y = ∫ c in 0..1, Lam4 (lamOf D c) y` (`cbLamPop_eq_integral`, `y ≥ 0`),
  `intervalIntegral.integral_of_le zero_le_one`, `ofReal_integral_eq_lintegral_ofReal` (integrand continuous on
  `[0,1]`: `cbLam4_continuous.comp` with `GwQ1.lamOf` continuous in `c` (`unfold lamOf gOrient Rdepth; fun_prop`),
  nonneg `cbLam4_nonneg (GwQ1.lamOf_nonneg D c)`), and `setLIntegral_congr Ioc_ae_eq_Icc`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbLrPop_lintegral {Ω₀ : Type*} {Y : Θ → Ω₀ → V4} (hYc : ∀ q, Continuous fun θ => Y θ q)
    (D : ℝ) (q : Ω₀) :
    ENNReal.ofReal (lrPop D (obs0 Y q)) =
      ENNReal.ofReal ((volume Kbox).toReal)⁻¹ *
        ∫⁻ θ in Kbox, ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) (twoF (Y θ q))) := by
  have hpt : ∀ y : ℝ, 0 ≤ y →
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) y) = ENNReal.ofReal (LamPop D y) := by
    intro y hy
    have hcont : Continuous fun c : ℝ => Lam4 (GwQ1.lamOf D c) y := by
      have h1 : Continuous fun c : ℝ => GwQ1.lamOf D c := by
        unfold GwQ1.lamOf GwQ1.gOrient GwQ1.Rdepth; fun_prop
      have h2 : Continuous fun c : ℝ => ((GwQ1.lamOf D c, y) : ℝ × ℝ) := h1.prodMk (continuous_const (y := y))
      have h3 := cbLam4_continuous.comp h2
      exact h3
    have hint : IntegrableOn (fun c : ℝ => Lam4 (GwQ1.lamOf D c) y) (Ioc (0 : ℝ) 1) :=
      (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun c : ℝ => Lam4 (GwQ1.lamOf D c) y := by
      refine Filter.Eventually.of_forall fun c => ?_
      exact cbLam4_nonneg (GwQ1.lamOf_nonneg D c) hy
    rw [cbLamPop_eq_integral D hy, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact (setLIntegral_congr Ioc_ae_eq_Icc).symm
  have hlr : lrPop D (obs0 Y q) = ((volume Kbox).toReal)⁻¹ * ∫ θ in Kbox, LamPop D (twoF (Y θ q)) :=
    cbLrPop_obs0 Y D q
  rw [hlr, ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg)]
  congr 1
  have hc : Continuous fun θ => LamPop D (twoF (Y θ q)) :=
    (cbLamPop_continuous D).comp (cbTwoF_continuous.comp (hYc q))
  have hint : IntegrableOn (fun θ => LamPop D (twoF (Y θ q))) Kbox :=
    hc.continuousOn.integrableOn_compact cbKbox_compact
  have hnn : 0 ≤ᵐ[volume.restrict Kbox] fun θ => LamPop D (twoF (Y θ q)) :=
    Filter.Eventually.of_forall fun θ => cbLamPop_nonneg D (cbTwoF_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine setLIntegral_congr_fun cbKbox_measurable fun θ _ => ?_
  exact (hpt _ (cbTwoF_nonneg _)).symm

end GwPaper.Cr
