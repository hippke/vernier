-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGenBound
import GwPaper.CcNcxLaplace

/-!
# CcHeatSum: generating function of `E L_n(|v + s W|²/2)` (package)

Statement `cc_heat_sum`: let `v, z ∈ ℝ⁴`, reals `r, s` with `r² + s² = 1`, `|v|² = r² |z|²`, `y = |z|²/2`,
and `|t| < 1/4`. Then with `A_n = E_{W ~ eta4} L_n(|v + s W|²/2)`:
`Σ_n A_n t^n = e^{-y t r²/(1 - t r²)} / (1 - t r²)²`.
(Right side = `Σ_n L_n(y) (t r²)^n` by the generating function, which CcHeat compares coefficient-wise.)
Checked numerically.

## Proof plan
1. Pointwise generating function (CcGenFun `cc_lag_genfun`, `x' := twoF (v + s•w)/2`):
   `HasSum (fun n => L_n(x') t^n) (e^{-x' t/(1-t)}/(1-t)²)`.
2. Dominated convergence `hasSum_integral_of_dominated_convergence` (Mathlib
   `MeasureTheory/Integral/DominatedConvergence.lean`) with `F n w = L_n(x'(w)) t^n`,
   `bound n w = |L_n(x'(w))| |t|^n`: `∑' bound ≤ e^{x' |t|/(1-|t|)}/(1-|t|)² ≤ (16/9) e^{x'/3}`
   (CcGenBound `cc_lag_genfun_abs`; `x' ≥ 0` as `twoF ≥ 0`; `|t|/(1-|t|) ≤ 1/3`, `(1-|t|)^{-2} ≤ 16/9`);
   `e^{x'/3} = exp(-(-1/3) twoF(v+s•w)/2)` is `eta4`-integrable by CcNcxLaplace `cc_ncx_integrable (a := -1/3)`
   (`1 - s²/3 > 0` since `s² ≤ 1`). Measurability: `lagL` continuous (CcLagBasic), `twoF` continuous.
   `∫ F n = A_n t^n` (`integral_mul_const`).
3. Integral of the limit: `e^{-x' t/(1-t)} = exp(-a twoF(v+s•w)/2)` with `a = t/(1-t)`; CcNcxLaplace `cc_ncx_laplace`
   (`1 + a s² = (1 - t r²)/(1-t) > 0` using `s² = 1 - r²`, `r² ≤ 1`, `|t| < 1/4`):
   `∫ = e^{-a |v|²/(2(1+as²))}/(1+as²)²`. Divide by `(1-t)²` and simplify with `|v|² = r² · 2y`:
   `(1-t)²(1+as²)² = (1-tr²)²`, `a |v|²/(2(1+as²)) = y t r²/(1-tr²)` (`field_simp; ring`; nonvanishing of `1-t`, `1-tr²`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_heat_sum {v z : V4} {r s t : ℝ} (hrs : r ^ 2 + s ^ 2 = 1) (hv : twoF v = r ^ 2 * twoF z)
    (ht : |t| < 1 / 4) :
    HasSum (fun n : ℕ => (∫ w, lagL n (twoF (v + s • w) / 2) ∂eta4) * t ^ n)
      (Real.exp (-(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2)) / (1 - t * r ^ 2) ^ 2) := by
  have ht1 : |t| < 1 := by linarith
  have habs := abs_lt.mp ht
  have hcont : Continuous (fun w : V4 => twoF (v + s • w) / 2) := by
    unfold twoF
    fun_prop
  have hnn : ∀ w : V4, 0 ≤ twoF (v + s • w) / 2 := fun w => by
    unfold twoF
    have : 0 ≤ ∑ i : Fin 4, (v + s • w) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have h1t : 0 < 1 - t := by linarith
  have h1at : 0 < 1 - |t| := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hr0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hs2 : s ^ 2 = 1 - r ^ 2 := by linarith
  have htr : 0 < 1 - t * r ^ 2 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr2), abs_nonneg t]
  -- the limit function
  set a : ℝ := t / (1 - t) with ha
  have hpos : 0 < 1 + a * s ^ 2 := by
    have : 1 + a * s ^ 2 = (1 - t * r ^ 2) / (1 - t) := by
      rw [ha, hs2]; field_simp; ring
    rw [this]; positivity
  have hlim : ∀ w : V4, HasSum (fun n : ℕ => lagL n (twoF (v + s • w) / 2) * t ^ n)
      (Real.exp (-a * twoF (v + s • w) / 2) / (1 - t) ^ 2) := by
    intro w
    have := cc_lag_genfun (twoF (v + s • w) / 2) ht1
    convert this using 3
    rw [ha]; ring
  have hmeasF : ∀ n : ℕ, AEStronglyMeasurable
      (fun w : V4 => lagL n (twoF (v + s • w) / 2) * t ^ n) eta4 := fun n =>
    (((cc_continuous_lagL n).comp hcont).mul continuous_const).aestronglyMeasurable
  have hbd : ∀ w : V4, Summable (fun n : ℕ => |lagL n (twoF (v + s • w) / 2)| * |t| ^ n) ∧
      ∑' n : ℕ, |lagL n (twoF (v + s • w) / 2)| * |t| ^ n ≤
        16 / 9 * Real.exp (-(-1 / 3) * twoF (v + s • w) / 2) := by
    intro w
    obtain ⟨hs, hle⟩ := cc_lag_genfun_abs (twoF (v + s • w) / 2) ht1
    refine ⟨hs, hle.trans ?_⟩
    have hx := hnn w
    rw [abs_of_nonneg hx] at hle ⊢
    have e1 : |t| / (1 - |t|) ≤ 1 / 3 := by
      rw [div_le_iff₀ h1at]; linarith
    have e2 : 1 / (1 - |t|) ^ 2 ≤ 16 / 9 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e3 : Real.exp (twoF (v + s • w) / 2 * |t| / (1 - |t|)) ≤
        Real.exp (-(-1 / 3) * twoF (v + s • w) / 2) := by
      apply Real.exp_le_exp.mpr
      have : twoF (v + s • w) / 2 * |t| / (1 - |t|) =
          twoF (v + s • w) / 2 * (|t| / (1 - |t|)) := by ring
      rw [this]
      nlinarith
    calc Real.exp (twoF (v + s • w) / 2 * |t| / (1 - |t|)) / (1 - |t|) ^ 2
        = Real.exp (twoF (v + s • w) / 2 * |t| / (1 - |t|)) * (1 / (1 - |t|) ^ 2) := by ring
      _ ≤ Real.exp (-(-1 / 3) * twoF (v + s • w) / 2) * (16 / 9) :=
          mul_le_mul e3 e2 (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hint1 : Integrable (fun w : V4 => Real.exp (-(-1 / 3) * twoF (v + s • w) / 2)) eta4 :=
    cc_ncx_integrable (-1 / 3) s v (by nlinarith [sq_nonneg s])
  have hmeas_ts : AEStronglyMeasurable
      (fun w : V4 => ∑' n : ℕ, |lagL n (twoF (v + s • w) / 2)| * |t| ^ n) eta4 := by
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_of_tendsto_metrizable (f := fun N w =>
      ∑ n ∈ Finset.range N, |lagL n (twoF (v + s • w) / 2)| * |t| ^ n) (fun N => ?_) ?_
    · exact (Continuous.measurable (continuous_finsetSum _ fun n _ =>
        (((cc_continuous_lagL n).comp hcont).abs.mul continuous_const)))
    · rw [tendsto_pi_nhds]
      intro w
      exact (hbd w).1.hasSum.tendsto_sum_nat
  have hint_ts : Integrable
      (fun w : V4 => ∑' n : ℕ, |lagL n (twoF (v + s • w) / 2)| * |t| ^ n) eta4 := by
    refine Integrable.mono' (hint1.const_mul (16 / 9)) hmeas_ts (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (abs_nonneg _)
      (pow_nonneg (abs_nonneg t) n))]
    exact (hbd w).2
  have hDC := hasSum_integral_of_dominated_convergence (μ := eta4)
    (F := fun (n : ℕ) (w : V4) => lagL n (twoF (v + s • w) / 2) * t ^ n)
    (f := fun w : V4 => Real.exp (-a * twoF (v + s • w) / 2) / (1 - t) ^ 2)
    (fun n w => |lagL n (twoF (v + s • w) / 2)| * |t| ^ n) hmeasF
    (fun n => Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow])
    (Filter.Eventually.of_forall fun w => (hbd w).1) hint_ts
    (Filter.Eventually.of_forall hlim)
  have hI : ∫ w, Real.exp (-a * twoF (v + s • w) / 2) / (1 - t) ^ 2 ∂eta4 =
      Real.exp (-(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2)) / (1 - t * r ^ 2) ^ 2 := by
    rw [integral_div, cc_ncx_laplace a s v hpos, hv]
    have hc : 1 + a * s ^ 2 = (1 - t * r ^ 2) / (1 - t) := by
      rw [ha, hs2]; field_simp; ring
    have h1 : -a * (r ^ 2 * twoF z) / (2 * (1 + a * s ^ 2)) =
        -(twoF z / 2 * (t * r ^ 2)) / (1 - t * r ^ 2) := by
      rw [hc, ha]; field_simp
    rw [h1, hc]
    field_simp
  rw [hI] at hDC
  convert hDC using 1
  funext n
  exact (integral_mul_const _ _).symm

end GwPaper.Cr
