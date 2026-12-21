-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.Density
import GwQ2.Numbers

/-!
# Q6 (a): complex MGF of the chi-square and noncentral chi-square laws on `Re ζ ≤ 0`

`integral_chi2_cexp`: `∫ exp(ζ y⁺) dchi2 n = (1 - 2ζ)^{-(n+1)}`;
`integral_ncx2_cexp`: `∫ exp(ζ y⁺) dncx2 λ = (1 - 2ζ)^{-2} exp((λ/2)((1 - 2ζ)⁻¹ - 1))`.
Same proof as Q4's `charFun_chi2`/`charFun_ncx2` (FTC with the explicit antiderivative, Poisson
series against the exponential series), with a complex rate `ζ`, `Re ζ ≤ 0`, in place of `i t`.
-/

open MeasureTheory Real Set Filter Topology Complex ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ6

/-! ## Complex MGF of the chi-square laws on the closed left half plane -/

lemma norm_cexp_mul_le_one {ζ : ℂ} (hζ : ζ.re ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (ζ * x)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (ζ * (x : ℂ)).re = ζ.re * x := by simp
  rw [this]
  calc rexp (ζ.re * x) ≤ rexp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hζ hx)
    _ = 1 := Real.exp_zero

lemma one_sub_two_mul_ne_zero {ζ : ℂ} (hζ : ζ.re ≤ 0) : (1 - 2 * ζ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma tendsto_cE_gen (n : ℕ) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    Tendsto (fun x : ℝ => GwQ1.cE n ((1 - 2 * ζ) * x / 2)) atTop (𝓝 0) := by
  set w : ℂ := 1 - 2 * ζ with hw
  have hterm : ∀ k : ℕ, Tendsto
      (fun x : ℝ => cexp (-(w * x / 2)) * ((w * x / 2) ^ k / (k.factorial : ℂ))) atTop (𝓝 0) := by
    intro k
    have hr : Tendsto (fun x : ℝ => (x / 2) ^ k * rexp (-(x / 2))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.atTop_div_const two_pos)
    have hb : Tendsto (fun x : ℝ => ‖(x / 2) ^ k * rexp (-(x / 2))‖ * (‖w‖ ^ k / (k.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using hr.norm.mul_const (‖w‖ ^ k / (k.factorial : ℝ))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hcw : cexp (-(w * x / 2)) = ((rexp (-(x / 2)) : ℝ) : ℂ) * cexp (ζ * x) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; rw [hw]; push_cast; ring
    rw [hcw]
    have : (w * (x : ℂ) / 2) ^ k = w ^ k * (((x / 2) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    have h1 : ‖cexp (ζ * x)‖ ≤ 1 := norm_cexp_mul_le_one hζ hx
    calc ‖((rexp (-(x / 2)) : ℝ) : ℂ) * cexp (ζ * x) *
          (w ^ k * (((x / 2) ^ k : ℝ) : ℂ) / (k.factorial : ℂ))‖
        = ‖(x / 2) ^ k * rexp (-(x / 2))‖ * (‖w‖ ^ k / (k.factorial : ℝ)) * ‖cexp (ζ * x)‖ := by
          simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast]; ring
      _ ≤ ‖(x / 2) ^ k * rexp (-(x / 2))‖ * (‖w‖ ^ k / (k.factorial : ℝ)) * 1 := by gcongr
      _ = _ := mul_one _
  have hs := tendsto_finsetSum (Finset.range (n + 1)) (fun k _ => hterm k)
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr fun x => ?_
  simp only [GwQ1.cE, Finset.mul_sum]

lemma integrableOn_densF_cexp_gen (n : ℕ) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    IntegrableOn (fun x : ℝ => (GwQ1.densF n x : ℂ) * cexp (ζ * x)) (Ioi 0) := by
  refine Integrable.mono' (GwQ1.integrableOn_densF n le_rfl) ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (GwQ1.continuous_densF n)).mul
      (by fun_prop : Continuous fun x : ℝ => cexp (ζ * x))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (GwQ1.densF_nonneg n (le_of_lt hx))]
    exact mul_le_of_le_one_right (GwQ1.densF_nonneg n (le_of_lt hx))
      (norm_cexp_mul_le_one hζ (le_of_lt hx))

/-- **Laplace transform of the `chi2 n` density at a complex rate**, `Re ζ ≤ 0`. -/
theorem integral_Ioi_densF_cexp_gen (n : ℕ) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    ∫ x in Ioi (0 : ℝ), (GwQ1.densF n x : ℂ) * cexp (ζ * x) = ((1 - 2 * ζ) ^ (n + 1))⁻¹ := by
  have hlimw := tendsto_cE_gen n hζ
  have hw0 := one_sub_two_mul_ne_zero hζ
  have hcw : ∀ x : ℝ, cexp (-((1 - 2 * ζ) * x / 2)) = ((rexp (-(x / 2)) : ℝ) : ℂ) * cexp (ζ * x) := by
    intro x; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  generalize hw : (1 - 2 * ζ) = w at hlimw hcw hw0 ⊢
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -((w ^ (n + 1))⁻¹ * GwQ1.cE n (w * y / 2)))
      ((GwQ1.densF n x : ℂ) * cexp (ζ * x)) x := by
    intro x
    refine (GwQ1.hasDerivAt_G n w x).congr_deriv ?_
    have hL : (GwQ1.densF n x : ℂ) * cexp (ζ * x) =
        ((x : ℂ) / 2) ^ n / (2 * (n.factorial : ℂ)) * cexp (-(w * x / 2)) := by
      rw [hcw x]; simp only [GwQ1.densF]; push_cast; ring
    rw [hL]
    field_simp
    ring
  have hlim : Tendsto (fun y : ℝ => -((w ^ (n + 1))⁻¹ * GwQ1.cE n (w * y / 2))) atTop (𝓝 0) := by
    simpa using (hlimw.const_mul (w ^ (n + 1))⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (hderiv 0).continuousAt.continuousWithinAt (fun x _ => hderiv x)
    (integrableOn_densF_cexp_gen n hζ) hlim]
  simp [GwQ1.cE, Finset.sum_range_succ']

/-- Complex MGF of `chi2 n` (`2n+2` degrees of freedom) on `Re ζ ≤ 0`. -/
theorem integral_chi2_cexp (n : ℕ) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    ∫ y, cexp (ζ * ((max y 0 : ℝ) : ℂ)) ∂GwQ1.chi2 n = ((1 - 2 * ζ) ^ (n + 1))⁻¹ := by
  rw [GwQ1.chi2, integral_withDensity_eq_integral_toReal_smul
    (GwQ1.measurable_chiDens n).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ioi_densF_cexp_gen n hζ, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp only [Set.indicator, Set.mem_Ioi, hx, ite_true, GwQ1.chiDens]
    rw [ENNReal.toReal_ofReal (GwQ1.densF_nonneg n hx.le), Complex.real_smul, max_eq_left hx.le]
  · simp [Set.indicator, hx, GwQ1.chiDens]

lemma continuous_cexp_max (ζ : ℂ) : Continuous fun y : ℝ => cexp (ζ * ((max y 0 : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)))

/-- **Complex MGF of `ncx2 λ`** on `Re ζ ≤ 0`. -/
theorem integral_ncx2_cexp (lam : ℝ≥0) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    ∫ y, cexp (ζ * ((max y 0 : ℝ) : ℂ)) ∂GwQ1.ncx2 lam =
      ((1 - 2 * ζ) ^ 2)⁻¹ * cexp (((lam : ℝ) : ℂ) / 2 * ((1 - 2 * ζ)⁻¹ - 1)) := by
  have hw0 := one_sub_two_mul_ne_zero hζ
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hint : Integrable (fun y : ℝ => cexp (ζ * ((max y 0 : ℝ) : ℂ))) (GwQ1.ncx2 lam) := by
    refine Integrable.of_bound (continuous_cexp_max ζ).aestronglyMeasurable 1
      (ae_of_all _ fun x => norm_cexp_mul_le_one hζ (le_max_right x 0))
  rw [GwQ1.ncx2] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_smul_measure, integral_chi2_cexp _ hζ]
  have hterm : ∀ j : ℕ, (ENNReal.ofReal (GwQ1.poisW ((lam : ℝ) / 2) j)).toReal •
      ((1 - 2 * ζ) ^ (j + 1 + 1))⁻¹ =
      (GwQ1.poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * ζ) ^ (j + 1 + 1))⁻¹ := by
    intro j; rw [ENNReal.toReal_ofReal (GwQ1.poisW_nonneg hμ j), Complex.real_smul]
  simp_rw [hterm]
  have h0 : HasSum (fun j : ℕ => ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * ζ)⁻¹) ^ j /
      (j.factorial : ℂ)) (cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * ζ)⁻¹)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h1 := h0.mul_left (((1 - 2 * ζ) ^ 2)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)))
  have h2 : HasSum (fun j : ℕ => (GwQ1.poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * ζ) ^ (j + 1 + 1))⁻¹)
      (((1 - 2 * ζ) ^ 2)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)) *
        cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * ζ)⁻¹)) := by
    convert h1 using 1
    funext j
    simp only [GwQ1.poisW]
    push_cast
    generalize (1 - 2 * ζ) = w
    ring
  rw [h2.tsum_eq, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end GwQ6
