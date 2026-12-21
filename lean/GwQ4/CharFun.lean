-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Noncentral

/-!
# Characteristic functions of `chi2 n` and `ncx2 λ`

With `w = 1 - 2 t i`:
* `charFun (chi2 n) t = (w ^ (n+1))⁻¹` (`charFun_chi2`), by the fundamental theorem of calculus on
 `(0, ∞)` with the explicit antiderivative `-(w^(n+1))⁻¹ e^{-wx/2} Σ_{k ≤ n} (wx/2)^k/k!`;
* `charFun (ncx2 λ) t = (w ^ 2)⁻¹ exp((λ/2)(w⁻¹ - 1))` (`charFun_ncx2`), by summing the Poisson
 series against the exponential series.
-/

open MeasureTheory Real Set Filter Topology Complex
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- Complex truncated exponential `E_n(u) = e^{-u} Σ_{k ≤ n} u^k / k!`. -/
def cE (n : ℕ) (u : ℂ) : ℂ := cexp (-u) * ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℂ)

lemma hasDerivAt_cE (n : ℕ) (u : ℂ) :
    HasDerivAt (cE n) (-(cexp (-u) * u ^ n / (n.factorial : ℂ))) u := by
  have ha : HasDerivAt (fun u : ℂ => cexp (-u)) (cexp (-u) * (-1)) u := (hasDerivAt_neg u).cexp
  induction n with
  | zero =>
    have h0 : cE 0 = fun u => cexp (-u) := by funext u; simp [cE]
    rw [h0]
    convert ha using 1
    simp
  | succ n ih =>
    have hfun : cE (n + 1) =
        fun u => cE n u + cexp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
      funext u; simp only [cE]; rw [Finset.sum_range_succ]; ring
    rw [hfun]
    have hb : HasDerivAt (fun u : ℂ => u ^ (n + 1) / ((n + 1).factorial : ℂ))
        (((n : ℂ) + 1) * u ^ n / ((n + 1).factorial : ℂ)) u := by
      have := (hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℂ)
      simpa using this
    convert ih.add (ha.mul hb) using 1
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma continuous_densF (n : ℕ) : Continuous (densF n) := by
  unfold densF; fun_prop

lemma measurable_chiDens (n : ℕ) : Measurable (chiDens n) := by
  unfold chiDens
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (continuous_densF n).measurable measurable_const

lemma chiDens_nonneg (n : ℕ) (x : ℝ) : 0 ≤ chiDens n x := by
  unfold chiDens; split_ifs with h
  · exact densF_nonneg n h.le
  · exact le_rfl

/-- `w = 1 - 2 t i` is never zero (its real part is 1). -/
lemma w_ne_zero (t : ℝ) : (1 - 2 * (t : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- `e^{-w x / 2} = e^{-x/2} e^{i t x}`. -/
lemma cexp_w (t x : ℝ) :
    cexp (-((1 - 2 * (t : ℂ) * I) * x / 2)) = ((rexp (-(x / 2)) : ℝ) : ℂ) * cexp ((t * x : ℝ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The antiderivative tends to zero. -/
lemma tendsto_cE_w (n : ℕ) (t : ℝ) :
    Tendsto (fun x : ℝ => cE n ((1 - 2 * (t : ℂ) * I) * x / 2)) atTop (𝓝 0) := by
  set w : ℂ := 1 - 2 * (t : ℂ) * I with hw
  have hterm : ∀ k : ℕ, Tendsto
      (fun x : ℝ => cexp (-(w * x / 2)) * ((w * x / 2) ^ k / (k.factorial : ℂ))) atTop (𝓝 0) := by
    intro k
    have hr : Tendsto (fun x : ℝ => (x / 2) ^ k * rexp (-(x / 2))) atTop (𝓝 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.atTop_div_const two_pos)
    have hb : Tendsto (fun x : ℝ => ‖(x / 2) ^ k * rexp (-(x / 2))‖ * (‖w‖ ^ k / (k.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using hr.norm.mul_const (‖w‖ ^ k / (k.factorial : ℝ))
    refine squeeze_zero_norm (fun x => le_of_eq ?_) hb
    rw [cexp_w]
    have : (w * (x : ℂ) / 2) ^ k = w ^ k * (((x / 2) ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]
    ring
  have hs := tendsto_finsetSum (Finset.range (n + 1)) (fun k _ => hterm k)
  simp only [Finset.sum_const_zero] at hs
  refine hs.congr fun x => ?_
  simp only [cE, Finset.mul_sum]

lemma integrableOn_densF_cexp (n : ℕ) (t : ℝ) :
    IntegrableOn (fun x : ℝ => (densF n x : ℂ) * cexp ((t * x : ℝ) * I)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_densF n le_rfl) ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (continuous_densF n)).mul
      (by fun_prop : Continuous fun x : ℝ => cexp ((t * x : ℝ) * I))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (densF_nonneg n (le_of_lt hx)), mul_one]

lemma hasDerivAt_cE_lin (n : ℕ) (w u : ℂ) :
    HasDerivAt (fun u => cE n (w * u / 2))
      (-(cexp (-(w * u / 2)) * (w * u / 2) ^ n / (n.factorial : ℂ)) * (w / 2)) u := by
  have h1 : HasDerivAt (fun u : ℂ => w * u / 2) (w / 2) u := by
    have := ((hasDerivAt_id u).const_mul w).div_const 2
    simp only [mul_one] at this
    exact this
  exact HasDerivAt.comp (h₂ := cE n) (h := fun u : ℂ => w * u / 2) u (hasDerivAt_cE n (w * u / 2)) h1

lemma hasDerivAt_G (n : ℕ) (w : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -((w ^ (n + 1))⁻¹ * cE n (w * y / 2)))
      (-((w ^ (n + 1))⁻¹ * (-(cexp (-(w * x / 2)) * (w * x / 2) ^ n / (n.factorial : ℂ)) * (w / 2))))
      x :=
  (((hasDerivAt_cE_lin n w x).const_mul (w ^ (n + 1))⁻¹).neg).comp_ofReal

/-- **Fourier transform of the `chi2 n` density.** -/
theorem integral_Ioi_densF_cexp (n : ℕ) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ), (densF n x : ℂ) * cexp ((t * x : ℝ) * I) =
      ((1 - 2 * (t : ℂ) * I) ^ (n + 1))⁻¹ := by
  have hlimw := tendsto_cE_w n t
  have hcw := cexp_w t
  have hw0 := w_ne_zero t
  generalize hw : (1 - 2 * (t : ℂ) * I) = w at hlimw hcw hw0 ⊢
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -((w ^ (n + 1))⁻¹ * cE n (w * y / 2)))
      ((densF n x : ℂ) * cexp ((t * x : ℝ) * I)) x := by
    intro x
    refine (hasDerivAt_G n w x).congr_deriv ?_
    have hL : (densF n x : ℂ) * cexp ((t * x : ℝ) * I) =
        ((x : ℂ) / 2) ^ n / (2 * (n.factorial : ℂ)) * cexp (-(w * x / 2)) := by
      rw [hcw x]; simp only [densF]; push_cast; ring
    rw [hL]
    field_simp
    ring
  have hlim : Tendsto (fun y : ℝ => -((w ^ (n + 1))⁻¹ * cE n (w * y / 2))) atTop (𝓝 0) := by
    simpa using (hlimw.const_mul (w ^ (n + 1))⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    (hderiv 0).continuousAt.continuousWithinAt (fun x _ => hderiv x)
    (integrableOn_densF_cexp n t) hlim]
  simp [cE, Finset.sum_range_succ']

lemma charFun_chi2 (n : ℕ) (t : ℝ) :
    charFun (chi2 n) t = ((1 - 2 * (t : ℂ) * I) ^ (n + 1))⁻¹ := by
  rw [charFun_apply_real, chi2, integral_withDensity_eq_integral_toReal_smul
    (measurable_chiDens n).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ioi_densF_cexp n t, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp only [Set.indicator, Set.mem_Ioi, hx, ite_true, chiDens]
    rw [ENNReal.toReal_ofReal (densF_nonneg n hx.le), Complex.real_smul]
    push_cast; ring
  · simp [Set.indicator, hx, chiDens]

/-- **Characteristic function of the noncentral law** `ncx2 λ`. -/
theorem charFun_ncx2 (lam : ℝ≥0) (t : ℝ) :
    charFun (ncx2 lam) t =
      ((1 - 2 * (t : ℂ) * I) ^ 2)⁻¹ * cexp (((lam : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  have hw0 : (1 - 2 * (t : ℂ) * I) ≠ 0 := w_ne_zero t
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hint : Integrable (fun x : ℝ => cexp (t * x * I)) (ncx2 lam) := by
    refine Integrable.of_bound
      (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real]
  rw [ncx2] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_smul_measure, ← charFun_apply_real, charFun_chi2]
  have hterm : ∀ j : ℕ, (ENNReal.ofReal (poisW ((lam : ℝ) / 2) j)).toReal •
      ((1 - 2 * (t : ℂ) * I) ^ (j + 1 + 1))⁻¹ =
      (poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * (t : ℂ) * I) ^ (j + 1 + 1))⁻¹ := by
    intro j; rw [ENNReal.toReal_ofReal (poisW_nonneg hμ j), Complex.real_smul]
  simp_rw [hterm]
  have h0 : HasSum (fun j : ℕ => ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹) ^ j /
      (j.factorial : ℂ)) (cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h1 := h0.mul_left (((1 - 2 * (t : ℂ) * I) ^ 2)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)))
  have h2 : HasSum (fun j : ℕ => (poisW ((lam : ℝ) / 2) j : ℂ) * ((1 - 2 * (t : ℂ) * I) ^ (j + 1 + 1))⁻¹)
      (((1 - 2 * (t : ℂ) * I) ^ 2)⁻¹ * cexp (-(((lam : ℝ) / 2 : ℝ) : ℂ)) *
        cexp ((((lam : ℝ) / 2 : ℝ) : ℂ) * (1 - 2 * (t : ℂ) * I)⁻¹)) := by
    convert h1 using 1
    funext j
    simp only [poisW]
    push_cast
    generalize (1 - 2 * (t : ℂ) * I) = w
    ring
  rw [h2.tsum_eq, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The central case: `ncx2 0 = chi2 1`. -/
theorem ncx2_zero : ncx2 0 = chi2 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_ncx2, charFun_chi2]
  simp

end GwQ1
