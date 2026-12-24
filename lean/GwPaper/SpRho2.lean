-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScDensInt

/-!
# SpRho2

χ²₂ density facts (`rho2 = densF 0`).
Plan: `rho2 u = densF 0 u` by `unfold; simp`; integrability and integrals from `GwQ1.integrableOn_densF`,
`GwQ1.integral_Ioi_densF` (`chiSf 0 t = e^{-t/2}`), `ScDensInt.sc_integral_Ioc_densF`; a bounded measurable `f`
times `rho2` is integrable on `Ioi 0` (`Integrable.bdd_mul`); `u rho2 u = 2 densF 1 u` integrable.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_rho2_eq (u : ℝ) : rho2 u = densF 0 u := by
  unfold rho2 GwQ1.densF
  rw [show -u / 2 = -(u / 2) by ring]
  simp

theorem sp_rho2_nonneg (u : ℝ) : 0 ≤ rho2 u := by
  unfold rho2
  positivity

theorem sp_integrableOn_rho2 {a : ℝ} (ha : 0 ≤ a) : IntegrableOn rho2 (Ioi a) := by
  rw [show rho2 = densF 0 from funext sp_rho2_eq]
  exact GwQ1.integrableOn_densF 0 ha

theorem sp_integral_Ioi_rho2 {a : ℝ} (ha : 0 ≤ a) : ∫ u in Ioi a, rho2 u = Real.exp (-a / 2) := by
  rw [show rho2 = densF 0 from funext sp_rho2_eq, GwQ1.integral_Ioi_densF 0 ha]
  unfold GwQ1.chiSf GwQ1.tailPoly
  simp [neg_div]

theorem sp_integrableOn_bdd_mul_rho2 {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, 0 ≤ u → |f u| ≤ B) :
    IntegrableOn (fun u => f u * rho2 u) (Ioi 0) := by
  have hint : IntegrableOn rho2 (Ioi 0) := sp_integrableOn_rho2 (le_refl (0 : ℝ))
  have hae : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ‖f u‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hB u (le_of_lt hu)
  exact hint.bdd_mul hf.aestronglyMeasurable hae

theorem sp_integrableOn_mul_rho2 : IntegrableOn (fun u => u * rho2 u) (Ioi 0) := by
  have hpt : ∀ u : ℝ, u * rho2 u = 2 * densF 1 u := by
    intro u
    unfold rho2 GwQ1.densF
    rw [show -u / 2 = -(u / 2) by ring]
    simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    ring
  have hfun : (fun u : ℝ => u * rho2 u) = fun u => 2 * densF 1 u := funext hpt
  rw [hfun]
  exact Integrable.const_mul (GwQ1.integrableOn_densF 1 (le_refl (0 : ℝ))) 2

end GwPaper.Sp
