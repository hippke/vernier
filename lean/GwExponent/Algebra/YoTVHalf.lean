-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# A test separates two densities by at most half their L¹ distance (package `YoTVHalf`, part Yo)

Statement. On any measure space `(Ω, ν)`, for integrable `P, Q` with `∫ P = ∫ Q` and a measurable test
`g : Ω → [0, 1]`: `|∫ g P - ∫ g Q| ≤ ½ ∫ |P - Q|`.

Proof plan.
* `∫ g P - ∫ g Q = ∫ (g - ½)(P - Q)`: `integral_sub` (integrable: `Integrable.bdd_mul` with `|g| ≤ 1`, or
  `hP.mul_bdd`-pattern; measurability from `hg`), and `∫ ½ (P - Q) = ½ (∫P - ∫Q) = 0` (`integral_mul_left`,
  `integral_sub`, `hPQ`); combine with `integral_sub`/`ring_nf` under the integral (`integral_congr_ae`).
* `|∫ F| ≤ ∫ |F|` (`abs_integral_le_integral_abs`), pointwise `|(g - ½)(P - Q)| ≤ ½ |P - Q|` (`abs_mul`,
  `|g - ½| ≤ ½` from `hg01` by `abs_le.2 ⟨_, _⟩`, `mul_le_mul_of_nonneg_right`), `integral_mono`
  (integrability of `|P - Q|`: `(hP.sub hQ).abs`), `integral_mul_left`.
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem yo_test_diff_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (P Q g : Ω → ℝ)
    (hP : Integrable P ν) (hQ : Integrable Q ν) (hg : Measurable g) (hg01 : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hPQ : ∫ ω, P ω ∂ν = ∫ ω, Q ω ∂ν) :
    |∫ ω, g ω * P ω ∂ν - ∫ ω, g ω * Q ω ∂ν| ≤ 1 / 2 * ∫ ω, |P ω - Q ω| ∂ν := by
  -- the test takes values in [-1/2, 1/2] after centring
  have hgb : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hg01 ω).1], (hg01 ω).2⟩
  have hcb : ∀ ω, ‖g ω - 1 / 2‖ ≤ 1 / 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hg01 ω).1, (hg01 ω).2]
  have hgP : Integrable (fun ω => g ω * P ω) ν :=
    hP.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hgQ : Integrable (fun ω => g ω * Q ω) ν :=
    hQ.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hgb)
  have hPQi : Integrable (fun ω => P ω - Q ω) ν := hP.sub hQ
  have hF : Integrable (fun ω => (g ω - 1 / 2) * (P ω - Q ω)) ν :=
    hPQi.bdd_mul (hg.sub measurable_const).aestronglyMeasurable (ae_of_all _ hcb)
  have hR : Integrable (fun ω => 1 / 2 * (P ω - Q ω)) ν := hPQi.const_mul _
  -- split the difference of the weighted integrals into the centred part and a mean-zero part
  have e1 : ∫ ω, g ω * P ω ∂ν - ∫ ω, g ω * Q ω ∂ν
      = ∫ ω, (g ω - 1 / 2) * (P ω - Q ω) ∂ν + ∫ ω, 1 / 2 * (P ω - Q ω) ∂ν := by
    rw [← integral_add hF hR]
    refine (integral_sub hgP hgQ).symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    ring
  have e2 : ∫ ω, 1 / 2 * (P ω - Q ω) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hP hQ, hPQ, sub_self, mul_zero]
  -- pointwise bound on the absolute value of the centred integrand
  have hpt : ∀ ω, |(g ω - 1 / 2) * (P ω - Q ω)| ≤ 1 / 2 * |P ω - Q ω| := fun ω => by
    rw [abs_mul]
    have hb : |g ω - 1 / 2| ≤ 1 / 2 := by
      have := hcb ω
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have e3 : ∫ ω, |(g ω - 1 / 2) * (P ω - Q ω)| ∂ν ≤ ∫ ω, 1 / 2 * |P ω - Q ω| ∂ν :=
    integral_mono hF.abs (hPQi.abs.const_mul _) (fun ω => hpt ω)
  rw [e1, e2, add_zero]
  refine le_trans abs_integral_le_integral_abs (le_trans e3 (le_of_eq ?_))
  exact integral_const_mul _ _

end GwExponent.Algebra
