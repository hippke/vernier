-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# One-dimensional Gaussian Poincaré inequality

Proof (one-variable Tonelli, no product measure on `γ ⊗ γ`):
* `Var f ≤ E (f - f 0)²` (variance is the minimal mean square deviation);
* `(f x - f 0)² = (∫_{Ι 0 x} f')² ≤ |x| ∫_{Ι 0 x} f'²` (FTC + Cauchy–Schwarz);
* `∫ φ(x) |x| 1{s ∈ Ι 0 x} dx = φ(s)` for every `s` (`(-φ)' = x φ`), so by Tonelli
 `E (f - f 0)² ≤ ∫ f'(s)² φ(s) ds = E f'²`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Topology Interval
namespace GWCeiling.Q10

/-- The standard Gaussian density. -/
def stdφ (x : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2))

lemma gaussianPDFReal_zero_one (x : ℝ) : gaussianPDFReal 0 1 x = stdφ x := by
  simp only [gaussianPDFReal, stdφ, NNReal.coe_one, mul_one, sub_zero, neg_div]

lemma stdφ_nonneg (x : ℝ) : 0 ≤ stdφ x := by unfold stdφ; positivity

lemma stdφ_neg (x : ℝ) : stdφ (-x) = stdφ x := by simp [stdφ]

lemma continuous_stdφ : Continuous stdφ := by unfold stdφ; fun_prop

lemma hasDerivAt_neg_stdφ (x : ℝ) : HasDerivAt (fun y => -stdφ y) (x * stdφ x) x := by
  have h := ((((hasDerivAt_pow 2 x).div_const 2).neg).exp.const_mul (√(2 * π))⁻¹).neg
  have e1 : (fun y => -stdφ y) = fun y => -((√(2 * π))⁻¹ * exp (-(y ^ 2 / 2))) := rfl
  rw [e1]
  convert h using 1
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  simp only [stdφ, Pi.neg_apply]
  push_cast
  ring

lemma tendsto_neg_stdφ : Tendsto (fun y => -stdφ y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => -(y ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹).neg
  simp only [mul_zero, neg_zero] at h2
  exact h2

lemma integrable_abs_mul_stdφ : Integrable (fun x => |x| * stdφ x) := by
  have h := ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm).const_mul
    (√(2 * π))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [stdφ, Real.norm_eq_abs, abs_mul, Real.abs_exp]
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2 / 2) by ring]
  ring

/-- `∫_{(a,∞)} |x| φ(x) dx = φ(a)` for `a ≥ 0`. -/
lemma integral_Ioi_abs_mul_stdφ {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, |x| * stdφ x = stdφ a := by
  have h1 : ∫ x in Ioi a, |x| * stdφ x = ∫ x in Ioi a, x * stdφ x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      show |x| * stdφ x = x * stdφ x
      rw [abs_of_nonneg (ha.trans (le_of_lt hx))]
  have hint : IntegrableOn (fun x => x * stdφ x) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_neg_stdφ a).continuousAt.continuousWithinAt
      (fun x _ => hasDerivAt_neg_stdφ x)
      (fun x hx => mul_nonneg (ha.trans (le_of_lt hx)) (stdφ_nonneg x)) tendsto_neg_stdφ
  rw [h1, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hasDerivAt_neg_stdφ x) hint
    tendsto_neg_stdφ]
  simp

/-- `∫_{(-∞,a]} |x| φ(x) dx = φ(a)` for `a ≤ 0`. -/
lemma integral_Iic_abs_mul_stdφ {a : ℝ} (ha : a ≤ 0) :
    ∫ x in Iic a, |x| * stdφ x = stdφ a := by
  have h := integral_comp_neg_Iic a (fun y => |y| * stdφ y)
  simp only [abs_neg, stdφ_neg] at h
  rw [h, integral_Ioi_abs_mul_stdφ (a := -a) (by linarith), stdφ_neg]

lemma lintegral_Ici_abs_mul_stdφ {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ici a, ENNReal.ofReal (|x| * stdφ x) = ENNReal.ofReal (stdφ a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_abs_mul_stdφ.integrableOn
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg x) (stdφ_nonneg x)),
    integral_Ici_eq_integral_Ioi, integral_Ioi_abs_mul_stdφ ha]

lemma lintegral_Iio_abs_mul_stdφ {a : ℝ} (ha : a ≤ 0) :
    ∫⁻ x in Iio a, ENNReal.ofReal (|x| * stdφ x) = ENNReal.ofReal (stdφ a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_abs_mul_stdφ.integrableOn
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg x) (stdφ_nonneg x)),
    ← integral_Iic_eq_integral_Iio, integral_Iic_abs_mul_stdφ ha]

/-- Cauchy–Schwarz on a set of finite measure. -/
lemma sq_setIntegral_le {S : Set ℝ} (hfin : volume S ≠ ⊤) {g : ℝ → ℝ}
    (h1 : IntegrableOn g S) (h2 : IntegrableOn (fun s => g s ^ 2) S) :
    (∫ s in S, g s) ^ 2 ≤ volume.real S * ∫ s in S, g s ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hfin
  have key : ∀ t : ℝ, 0 ≤ volume.real S * (t * t) + (-2 * ∫ s in S, g s) * t
      + ∫ s in S, g s ^ 2 := by
    intro t
    have e : (fun s => (g s - t) ^ 2) = fun s => (g s ^ 2 - (2 * t) * g s) + t ^ 2 := by
      ext s; ring
    have hexp : ∫ s in S, (g s - t) ^ 2 = volume.real S * (t * t) + (-2 * ∫ s in S, g s) * t
        + ∫ s in S, g s ^ 2 := by
      have hi1 : Integrable (fun s => g s ^ 2 - (2 * t) * g s) (volume.restrict S) :=
        Integrable.sub h2 (Integrable.const_mul h1 (2 * t))
      have hi2 : Integrable (fun s => (2 * t) * g s) (volume.restrict S) :=
        Integrable.const_mul h1 (2 * t)
      rw [e, integral_add hi1 (integrable_const _), integral_sub h2 hi2,
        integral_const_mul, setIntegral_const]
      simp only [smul_eq_mul]
      ring
    rw [← hexp]
    exact integral_nonneg fun s => sq_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- Pointwise bound: `(f x - f 0)² ≤ |x| ∫_{Ι 0 x} f'²`. -/
lemma sq_sub_le_lintegral {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (x : ℝ) :
    ENNReal.ofReal ((f x - f 0) ^ 2) ≤
      ENNReal.ofReal |x| * ∫⁻ s in Ι 0 x, ENNReal.ofReal (f' s ^ 2) := by
  have hint2 : IntegrableOn (fun s => f' s ^ 2) (Ι 0 x) :=
    intervalIntegrable_iff.1 ((hf'.pow 2).intervalIntegrable 0 x)
  have hint1 : IntegrableOn f' (Ι 0 x) := intervalIntegrable_iff.1 (hf'.intervalIntegrable 0 x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun s => sq_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg x)]
  apply ENNReal.ofReal_le_ofReal
  have hFTC : f x - f 0 = ∫ s in (0 : ℝ)..x, f' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
      (hf'.intervalIntegrable 0 x)).symm
  have hn := intervalIntegral.norm_integral_eq_norm_integral_uIoc (μ := volume) (a := 0) (b := x) f'
  have hsq : (f x - f 0) ^ 2 = (∫ s in Ι 0 x, f' s) ^ 2 := by
    rw [hFTC, ← sq_abs, ← Real.norm_eq_abs, hn, Real.norm_eq_abs, sq_abs]
  have hvol : volume.real (Ι (0 : ℝ) x) = |x| := by
    rw [measureReal_def, Real.volume_uIoc, sub_zero, ENNReal.toReal_ofReal (abs_nonneg x)]
  rw [hsq, ← hvol]
  exact sq_setIntegral_le (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) hint1 hint2

/-- The integrand of the Tonelli step. -/
def kernF (f' : ℝ → ℝ) (x s : ℝ) : ENNReal :=
  (Ι 0 x).indicator (fun s => ENNReal.ofReal (|x| * stdφ x) * ENNReal.ofReal (f' s ^ 2)) s

lemma measurable_kernF {f' : ℝ → ℝ} (hf' : Continuous f') :
    Measurable (Function.uncurry (kernF f')) := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ι 0 p.1} := by
    simp only [mem_uIoc, ofPred_or, ofPred_and]
    exact ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)).union
      ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  have hg : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (|p.1| * stdφ p.1) * ENNReal.ofReal (f' p.2 ^ 2)) :=
    (((continuous_abs.comp continuous_fst).mul (continuous_stdφ.comp continuous_fst)).measurable
      |>.ennreal_ofReal).mul (((hf'.comp continuous_snd).pow 2).measurable.ennreal_ofReal)
  have e : Function.uncurry (kernF f') = {p : ℝ × ℝ | p.2 ∈ Ι 0 p.1}.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1| * stdφ p.1) * ENNReal.ofReal (f' p.2 ^ 2)) := by
    ext ⟨x, s⟩
    by_cases h : s ∈ Ι 0 x
    · have h' : (x, s) ∈ {p : ℝ × ℝ | p.2 ∈ Ι 0 p.1} := h
      simp only [Function.uncurry_apply_pair, kernF, indicator_of_mem h, indicator_of_mem h']
    · have h' : (x, s) ∉ {p : ℝ × ℝ | p.2 ∈ Ι 0 p.1} := h
      simp only [Function.uncurry_apply_pair, kernF, indicator_of_notMem h,
        indicator_of_notMem h']
  rw [e]
  exact hg.indicator hS

lemma lintegral_kernF_x {f' : ℝ → ℝ} (x : ℝ) :
    ∫⁻ s, kernF f' x s = ENNReal.ofReal (|x| * stdφ x) * ∫⁻ s in Ι 0 x, ENNReal.ofReal (f' s ^ 2) := by
  simp only [kernF]
  rw [lintegral_indicator measurableSet_uIoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma lintegral_kernF_s {f' : ℝ → ℝ} (s : ℝ) :
    ∫⁻ x, kernF f' x s = ENNReal.ofReal (stdφ s) * ENNReal.ofReal (f' s ^ 2) := by
  rcases lt_or_ge 0 s with hs | hs
  · have e : ∀ x, kernF f' x s = (Ici s).indicator
        (fun x => ENNReal.ofReal (|x| * stdφ x) * ENNReal.ofReal (f' s ^ 2)) x := by
      intro x
      by_cases hx : s ≤ x
      · have h : s ∈ Ι 0 x := mem_uIoc.2 (Or.inl ⟨hs, hx⟩)
        rw [kernF, indicator_of_mem h, indicator_of_mem (show x ∈ Ici s from hx)]
      · have h : s ∉ Ι 0 x := by
          rw [mem_uIoc]
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact hx h
          · linarith
        rw [kernF, indicator_of_notMem h, indicator_of_notMem (show x ∉ Ici s from hx)]
    rw [lintegral_congr e, lintegral_indicator measurableSet_Ici,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ici_abs_mul_stdφ hs.le]
  · have e : ∀ x, kernF f' x s = (Iio s).indicator
        (fun x => ENNReal.ofReal (|x| * stdφ x) * ENNReal.ofReal (f' s ^ 2)) x := by
      intro x
      by_cases hx : x < s
      · have h : s ∈ Ι 0 x := mem_uIoc.2 (Or.inr ⟨hx, hs⟩)
        rw [kernF, indicator_of_mem h, indicator_of_mem (show x ∈ Iio s from hx)]
      · have h : s ∉ Ι 0 x := by
          rw [mem_uIoc]
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · linarith
          · exact hx h
        rw [kernF, indicator_of_notMem h, indicator_of_notMem (show x ∉ Iio s from hx)]
    rw [lintegral_congr e, lintegral_indicator measurableSet_Iio,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Iio_abs_mul_stdφ hs]

/-- The main estimate `E (f Z - f 0)² ≤ E f'(Z)²` in `ℝ≥0∞`. -/
lemma lintegral_sq_sub_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') :
    ∫⁻ x, ENNReal.ofReal ((f x - f 0) ^ 2) ∂(gaussianReal 0 1) ≤
      ∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂(gaussianReal 0 1) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hm1 : Measurable fun x => ENNReal.ofReal ((f x - f 0) ^ 2) :=
    ((hfc.sub continuous_const).pow 2).measurable.ennreal_ofReal
  have hm2 : Measurable fun x => ENNReal.ofReal (f' x ^ 2) :=
    (hf'.pow 2).measurable.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm2]
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal_zero_one]
  calc ∫⁻ x, ENNReal.ofReal (stdφ x) * ENNReal.ofReal ((f x - f 0) ^ 2)
      ≤ ∫⁻ x, ∫⁻ s, kernF f' x s := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_kernF_x, ENNReal.ofReal_mul (abs_nonneg x), mul_comm (ENNReal.ofReal |x|),
          mul_assoc]
        gcongr
        exact sq_sub_le_lintegral hf hf' x
    _ = ∫⁻ s, ∫⁻ x, kernF f' x s := lintegral_lintegral_swap (measurable_kernF hf').aemeasurable
    _ = ∫⁻ s, ENNReal.ofReal (stdφ s) * ENNReal.ofReal (f' s ^ 2) :=
        lintegral_congr fun s => lintegral_kernF_s s

theorem gaussian_poincare_1d {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hf2 : MemLp f 2 (gaussianReal 0 1))
    (hf'2 : Integrable (fun x => f' x ^ 2) (gaussianReal 0 1)) :
    ∫ x, (f x - ∫ y, f y ∂(gaussianReal 0 1)) ^ 2 ∂(gaussianReal 0 1) ≤
      ∫ x, f' x ^ 2 ∂(gaussianReal 0 1) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  -- Step A: the variance is at most the mean square deviation from `f 0`.
  have hA : ∫ x, (f x - ∫ y, f y ∂(gaussianReal 0 1)) ^ 2 ∂(gaussianReal 0 1) ≤
      ∫ x, (f x - f 0) ^ 2 ∂(gaussianReal 0 1) := by
    have h1 := variance_eq_integral (μ := gaussianReal 0 1) hfc.measurable.aemeasurable
    have h2 := variance_sub_const (μ := gaussianReal 0 1) hfc.aestronglyMeasurable (f 0)
    have h3 := variance_le_expectation_sq (μ := gaussianReal 0 1) (X := fun x => f x - f 0)
      (hfc.sub continuous_const).aestronglyMeasurable
    rw [h2, h1] at h3
    simpa only [Pi.pow_apply] using h3
  -- Step B: `E (f - f 0)² ≤ E f'²`.
  have hB : ∫ x, (f x - f 0) ^ 2 ∂(gaussianReal 0 1) ≤ ∫ x, f' x ^ 2 ∂(gaussianReal 0 1) := by
    have hc1 : Continuous fun x => (f x - f 0) ^ 2 := (hfc.sub continuous_const).pow 2
    have hc2 : Continuous fun x => f' x ^ 2 := hf'.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        hc1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        hc2.aestronglyMeasurable]
    exact ENNReal.toReal_mono hf'2.lintegral_lt_top.ne (lintegral_sq_sub_le hf hf')
  exact hA.trans hB

end GWCeiling.Q10

#print axioms GWCeiling.Q10.gaussian_poincare_1d
