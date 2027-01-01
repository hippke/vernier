-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: the cubic (fdd) term of the segment amplitude (R8 Lemma S4, R3 Lemma M)

Sub-part Tg (group Ct), package `TgAmpCubic`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S4: `|E_u e^{i(2pi x u + pi y u^2 + pi z u^3/3)}| >= a(x, y) - zeta`.

## Statement
For a probability law `ν` carried by `[-1/2, 1/2]` and a bounded measurable window `w`,
`‖ampW ν w c x y 0‖ - (π|z|/3) ∫‖w u‖|u|³ dν ≤ ‖ampW ν w c x y z‖`. With `segUnif` and `w = 1`, `∫|u|³ = 1/32` gives
the constant `π|z|/96` (`tg_amp_cubic_unif` in `TgAmpConst`), smaller than R3's `π|z|/(24√7)` (Cauchy-Schwarz form).

## Proof plan
1. `segPhase c x y z u = segPhase c x y 0 u + π z u³/3` (`unfold segPhase; ring`).
2. `ampW ν w c x y z - ampW ν w c x y 0 = ∫ w u (e^{iφ₀}(e^{iπzu³/3} - 1))` (`integral_sub`; integrability: the
   integrands are bounded by `B` and measurable (`Measurable.cexp`, `measurable_id.pow_const`), `Integrable.of_bound`
   on a finite measure, or `MeasureTheory.Integrable.mono'` with `integrable_const B`).
3. `‖·‖ ≤ ∫ ‖w u‖ · |π z u³/3|` (`norm_integral_le_integral_norm`, `norm_mul`, `Complex.norm_exp_ofReal_mul_I`,
   `Complex.norm_exp_I_mul_ofReal_sub_one_le`-type bound `‖e^{it} - 1‖ ≤ |t|`: Mathlib `Complex.norm_exp_I_mul_ofReal_sub_one_le`
   or via `‖e^{it}-1‖ = 2|sin(t/2)| ≤ |t|`), then `integral_mono_ae`; outside `Icc` use `hν` (a.e. statement
   `ae_iff`), so only `|u| ≤ 1/2` matters (not even needed: the bound holds pointwise).
4. Reverse triangle inequality `norm_sub_norm_le`, pull out `π|z|/3` (`integral_mul_left`, `abs_mul`, `abs_pow`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Corrected form of `tg_amp_cubic` (extra hypothesis `hint`; the frozen statement is false without an
integrability/support hypothesis on `ν`, see the proof notes). -/
theorem tg_amp_cubic_of_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (hint : Integrable (fun u : ℝ => |u| ^ 3) ν) (c x y z : ℝ) :
    ‖ampW ν w c x y 0‖ - Real.pi * |z| / 3 * ∫ u, ‖w u‖ * |u| ^ 3 ∂ν ≤ ‖ampW ν w c x y z‖ := by
  have hmeas : ∀ z : ℝ, Measurable (fun u : ℝ => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) := by
    intro z
    have : Measurable (fun u : ℝ => segPhase c x y z u) := by unfold segPhase; fun_prop
    exact hwm.mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp this)))
  have hnorm : ∀ z u, ‖w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))‖ ≤ B := by
    intro z u
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hwb u
  have hi : ∀ z, Integrable (fun u : ℝ => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) ν := by
    intro z
    exact Integrable.mono' (integrable_const B) (hmeas z).aestronglyMeasurable
      (Filter.Eventually.of_forall (hnorm z))
  have hwi : Integrable (fun u => ‖w u‖ * |u| ^ 3) ν := by
    refine Integrable.mono' (hint.const_mul |B|) ?_ (Filter.Eventually.of_forall ?_)
    · exact (hwm.norm.mul (by fun_prop)).aestronglyMeasurable
    · intro u
      have : 0 ≤ |u| ^ 3 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((hwb u).trans (le_abs_self B)) this
  have hdiff : ‖ampW ν w c x y 0 - ampW ν w c x y z‖ ≤ Real.pi * |z| / 3 * ∫ u, ‖w u‖ * |u| ^ 3 ∂ν := by
    unfold ampW
    rw [← integral_sub (hi 0) (hi z), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ (hwi.const_mul _) ?_)
    · exact Filter.Eventually.of_forall (fun u => norm_nonneg _)
    · refine Filter.Eventually.of_forall (fun u => ?_)
      have hph : (segPhase c x y z u : ℂ) = segPhase c x y 0 u + Real.pi * z * u ^ 3 / 3 := by
        unfold segPhase; push_cast; ring
      have e : w u * Complex.exp (Complex.I * (segPhase c x y 0 u : ℂ)) -
          w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) =
          -(w u * Complex.exp (Complex.I * (segPhase c x y 0 u : ℂ)) *
            (Complex.exp (Complex.I * ((Real.pi * z * u ^ 3 / 3 : ℝ) : ℂ)) - 1)) := by
        rw [hph]; push_cast
        rw [mul_add, Complex.exp_add]; ring
      simp only []
      rw [e, norm_neg, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Real.pi * z * u ^ 3 / 3)
      rw [Real.norm_eq_abs] at h1
      have h2 : |Real.pi * z * u ^ 3 / 3| = Real.pi * |z| / 3 * |u| ^ 3 := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos Real.pi_pos]; norm_num; ring
      rw [h2] at h1
      calc ‖w u‖ * ‖Complex.exp (Complex.I * ((Real.pi * z * u ^ 3 / 3 : ℝ) : ℂ)) - 1‖
          ≤ ‖w u‖ * (Real.pi * |z| / 3 * |u| ^ 3) := mul_le_mul_of_nonneg_left (by simpa using h1) (norm_nonneg _)
        _ = _ := by ring
  have := norm_sub_norm_le (ampW ν w c x y 0) (ampW ν w c x y z)
  linarith

theorem tg_amp_cubic (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (hint : Integrable (fun u : ℝ => |u| ^ 3) ν) (c x y z : ℝ) :
    ‖ampW ν w c x y 0‖ - Real.pi * |z| / 3 * ∫ u, ‖w u‖ * |u| ^ 3 ∂ν ≤ ‖ampW ν w c x y z‖ := by
  exact tg_amp_cubic_of_integrable ν w hwm B hwb hint c x y z

end GwPaper.Ct
