-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.SecondMoment
import TauCeti.Analysis.SpecialFunctions.Bessel.I
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Stretch Target A4.1: Statistical depth ceiling with unknown phase

For complex signals `s = (u, v) ∈ ℝ^ι × ℝ^ι` with unknown phase `Θ ~ Unif[-π, π]` in additive
complex white Gaussian noise `Z ~ N(0, I_ι) × N(0, I_ι)`:
1. The phase-averaged signal law `phaseAvgGaussian s = Law(rotSignal s Θ + Z)` has density
 `phaseAvgLR s x = (2π)⁻¹ ∫_{-π}^{π} L_{rotSignal s θ}(x) dθ` against `stdComplexGaussian ι`.
2. **Key identity (`integral_phaseAvgLR_mul`):**
 `E_{P₀}[Λ_a Λ_b] = I₀(|⟪a, b⟫_ℂ|)`, where `I₀` is the modified Bessel function of order 0
 and `|⟪a, b⟫_ℂ| = √((⟪a.1, b.1⟫ + ⟪a.2, b.2⟫)² + (⟪a.1, b.2⟫ - ⟪a.2, b.1⟫)²)`.
3. **Second-moment bound (`statTvDist_phaseAvgMixture_le`):**
 `statTvDist P̄ P₀ ≤ (1/2) √((1/N²) ∑_{i,j} I₀(|⟪s_i, s_j⟫_ℂ|) - 1)`.
4. **Ceiling corollary (`phaseAvg_depth_ceiling`):**
 For `N` complex-orthogonal equal-norm signals (`‖s_i‖² = ρ²`), any test of level `α` and
 power `≥ 1 - β` (with `0 ≤ 1 - α - β`) requires
 `1 + 4 N (1 - α - β)² ≤ I₀(ρ²)`, and hence `log (1 + 4 N (1 - α - β)²) ≤ ρ²`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace GWCeiling

/-! ### Uniform phase measure on `(-π, π]` and Bessel circle integral -/

/-- The uniform probability measure on `(-π, π]`. -/
def uniformCircle : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)

instance isProbabilityMeasure_uniformCircle : IsProbabilityMeasure uniformCircle := by
  constructor
  rw [uniformCircle, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
  have hlen : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  rw [hlen]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Bochner integral against `uniformCircle` equals `(2π)⁻¹` times the interval integral on `[-π, π]`. -/
theorem integral_uniformCircle (g : ℝ → ℝ) :
    ∫ θ, g θ ∂uniformCircle = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g θ := by
  rw [uniformCircle, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

/-- Lower integral against `uniformCircle` of a continuous nonnegative function. -/
theorem lintegral_uniformCircle_ofReal_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nonneg : ∀ θ, 0 ≤ g θ) :
    ∫⁻ θ, ENNReal.ofReal (g θ) ∂uniformCircle =
      ENNReal.ofReal (∫ θ, g θ ∂uniformCircle) := by
  have hint : Integrable g uniformCircle := by
    have hcont : ContinuousOn g (Set.Icc (-Real.pi) Real.pi) := hg.continuousOn
    have hint_ioc : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [uniformCircle]
    exact hint_ioc.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hg_nonneg)).symm

/-- Phase-shifted circle integral of `exp (r * cos (θ - c))` equals `I₀(r)`. -/
theorem integral_uniformCircle_exp_cos_sub (r c : ℝ) :
    ∫ θ, Real.exp (r * Real.cos (θ - c)) ∂uniformCircle = Real.besselI 0 r := by
  rw [integral_uniformCircle]
  have hshift :
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (r * Real.cos (θ - c)) =
        ∫ θ in (-Real.pi - c)..(Real.pi - c), Real.exp (r * Real.cos θ) :=
    intervalIntegral.integral_comp_sub_right (fun θ => Real.exp (r * Real.cos θ)) c
  have hper : Function.Periodic (fun θ => Real.exp (r * Real.cos θ)) (2 * Real.pi) := by
    intro θ
    simp [Real.cos_add_two_pi]
  have hper_eq :
      ∫ θ in (-Real.pi - c)..(Real.pi - c), Real.exp (r * Real.cos θ) =
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (r * Real.cos θ) := by
    convert hper.intervalIntegral_add_eq (-Real.pi - c) (-Real.pi) using 2 <;> ring
  have hbessel :
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (r * Real.cos θ) = 2 * Real.pi * Real.besselI 0 r := by
    have h := Real.integral_exp_mul_cos_mul_cos r 0
    simpa using h
  rw [hshift, hper_eq, hbessel, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `I₀(r) ≤ exp(r)` for all `r ≥ 0` (immediate from the circle integral representation). -/
theorem besselI_zero_le_exp {r : ℝ} (hr : 0 ≤ r) : Real.besselI 0 r ≤ Real.exp r := by
  rw [← integral_uniformCircle_exp_cos_sub r 0]
  have hcont : Continuous fun θ : ℝ => Real.exp (r * Real.cos (θ - 0)) := by fun_prop
  have hint : Integrable (fun θ : ℝ => Real.exp (r * Real.cos (θ - 0))) uniformCircle := by
    rw [uniformCircle]
    exact ((hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).smul_measure
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')
  calc ∫ θ, Real.exp (r * Real.cos (θ - 0)) ∂uniformCircle
      ≤ ∫ _θ, Real.exp r ∂uniformCircle := by
        refine integral_mono hint (integrable_const _) fun θ => Real.exp_le_exp.2 ?_
        nlinarith [Real.cos_le_one (θ - 0)]
    _ = Real.exp r := by simp

/-- Polar form of any pair `(a, b) ∈ ℝ²`: `a = √(a² + b²) cos φ`, `b = √(a² + b²) sin φ`. -/
theorem exists_polar_coords (a b : ℝ) :
    ∃ φ : ℝ, a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos φ ∧
      b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin φ := by
  let z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  refine ⟨z.arg, ?_, ?_⟩
  · rw [← hnorm, Complex.norm_mul_cos_arg]
  · rw [← hnorm, Complex.norm_mul_sin_arg]

/-! ### Complex-vector Gaussian noise and phase rotation -/

/-- Standard complex Gaussian on `ℝ^ι × ℝ^ι`: independent real and imaginary `stdGaussian`. -/
def stdComplexGaussian (ι : Type*) [Fintype ι] :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).prod
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))

instance isProbabilityMeasure_stdComplexGaussian (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdComplexGaussian ι) := by
  unfold stdComplexGaussian; infer_instance

/-- Likelihood ratio on `ℝ^ι × ℝ^ι` for a known complex signal `a = (a.1, a.2)`. -/
def gaussLRPair {ι : Type*} [Fintype ι]
    (a x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  gaussLR a.1 x.1 * gaussLR a.2 x.2

theorem gaussLRPair_nonneg {ι : Type*} [Fintype ι]
    (a x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : 0 ≤ gaussLRPair a x :=
  mul_nonneg (gaussLR_nonneg _ _) (gaussLR_nonneg _ _)

@[fun_prop]
theorem continuous_gaussLRPair_left {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Continuous fun a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => gaussLRPair a x := by
  unfold gaussLRPair gaussLR; fun_prop

@[fun_prop]
theorem continuous_gaussLRPair_comp {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f g : α → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => gaussLRPair (f a) (g a) := by
  unfold gaussLRPair gaussLR
  have h1 : Continuous fun a => ⟪(f a).1, (g a).1⟫ :=
    (continuous_fst.comp hf).inner (continuous_fst.comp hg)
  have h2 : Continuous fun a => ‖(f a).1‖ ^ 2 / 2 :=
    ((continuous_fst.comp hf).norm.pow 2).div_const 2
  have h3 : Continuous fun a => ⟪(f a).2, (g a).2⟫ :=
    (continuous_snd.comp hf).inner (continuous_snd.comp hg)
  have h4 : Continuous fun a => ‖(f a).2‖ ^ 2 / 2 :=
    ((continuous_snd.comp hf).norm.pow 2).div_const 2
  exact (Real.continuous_exp.comp (h1.sub h2)).mul (Real.continuous_exp.comp (h3.sub h4))

/-- Product of two `withDensity` finite measures equals `withDensity` of the product density. -/
theorem prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity fun p => f p.1 * g p.2 := by
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht,
    ← lintegral_indicator (hs.prod ht), ← lintegral_indicator hs, ← lintegral_indicator ht]
  have hind : (s ×ˢ t).indicator (fun p : α × β => f p.1 * g p.2) =
      fun p => s.indicator f p.1 * t.indicator g p.2 := by
    ext ⟨x, y⟩; by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
  rw [hind, lintegral_prod_mul (hf.indicator hs).aemeasurable (hg.indicator ht).aemeasurable]

/-- Shifted complex Gaussian `Law((a.1 + Z₁, a.2 + Z₂))`. -/
def shiftedComplexGaussian {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (stdComplexGaussian ι).map fun z => (a.1 + z.1, a.2 + z.2)

/-- `shiftedComplexGaussian a` has density `gaussLRPair a` against `stdComplexGaussian ι`. -/
theorem shiftedComplexGaussian_eq_withDensity {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    shiftedComplexGaussian a =
      (stdComplexGaussian ι).withDensity fun x => ENNReal.ofReal (gaussLRPair a x) := by
  have hmap : shiftedComplexGaussian a = (shiftedGaussian a.1).prod (shiftedGaussian a.2) := by
    have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (a.1 + z.1, a.2 + z.2)) =
        Prod.map (fun z => a.1 + z) (fun z => a.2 + z) := rfl
    rw [shiftedComplexGaussian, hfun, stdComplexGaussian, shiftedGaussian, shiftedGaussian,
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have : SigmaFinite ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).withDensity
      fun x => ENNReal.ofReal (gaussLR a.1 x)) := by
    rw [← shiftedGaussian_eq_withDensity]; infer_instance
  have : SigmaFinite ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).withDensity
      fun x => ENNReal.ofReal (gaussLR a.2 x)) := by
    rw [← shiftedGaussian_eq_withDensity]; infer_instance
  rw [hmap, shiftedGaussian_eq_withDensity a.1, shiftedGaussian_eq_withDensity a.2,
    prod_withDensity_eq _ _ (measurable_gaussLR a.1).ennreal_ofReal
      (measurable_gaussLR a.2).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussLRPair, ENNReal.ofReal_mul (gaussLR_nonneg a.1 x.1)]

/-- Lower-integral product identity on `ℝ^ι × ℝ^ι`. -/
theorem lintegral_gaussLRPair_mul {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫⁻ x, ENNReal.ofReal (gaussLRPair a x * gaussLRPair b x) ∂(stdComplexGaussian ι) =
      ENNReal.ofReal (Real.exp (⟪a.1, b.1⟫ + ⟪a.2, b.2⟫)) := by
  have hprod : (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ENNReal.ofReal (gaussLRPair a x * gaussLRPair b x)) =
      fun x => ENNReal.ofReal (gaussLR a.1 x.1 * gaussLR b.1 x.1) *
        ENNReal.ofReal (gaussLR a.2 x.2 * gaussLR b.2 x.2) := by
    ext x
    rw [← ENNReal.ofReal_mul (mul_nonneg (gaussLR_nonneg _ _) (gaussLR_nonneg _ _))]
    congr 1
    unfold gaussLRPair
    ring
  rw [stdComplexGaussian, hprod, lintegral_prod_mul
    (by fun_prop : Measurable fun x₁ => ENNReal.ofReal (gaussLR a.1 x₁ * gaussLR b.1 x₁)).aemeasurable
    (by fun_prop : Measurable fun x₂ => ENNReal.ofReal (gaussLR a.2 x₂ * gaussLR b.2 x₂)).aemeasurable,
    lintegral_gaussLR_mul a.1 b.1, lintegral_gaussLR_mul a.2 b.2,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- Rotating a complex signal `s = (u, v)` by phase angle `θ`. -/
def rotSignal {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (θ : ℝ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (Real.cos θ • s.1 - Real.sin θ • s.2, Real.sin θ • s.1 + Real.cos θ • s.2)

@[fun_prop]
theorem continuous_rotSignal {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Continuous (rotSignal s) := by
  unfold rotSignal; fun_prop

/-- Real part of the Hermitian inner product `⟪a, b⟫_ℂ`. -/
def complexInnerRe {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ⟪a.1, b.1⟫ + ⟪a.2, b.2⟫

/-- Imaginary part of the Hermitian inner product `⟪a, b⟫_ℂ`. -/
def complexInnerIm {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ⟪a.1, b.2⟫ - ⟪a.2, b.1⟫

/-- Modulus `|⟪a, b⟫_ℂ|` of the Hermitian inner product. -/
def complexInnerNorm {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (complexInnerRe a b ^ 2 + complexInnerIm a b ^ 2)

/-- Inner product of two phase-rotated signals in terms of the angle difference `θ₁ - θ₂`. -/
theorem inner_rotSignal {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (θ₁ θ₂ : ℝ) :
    ⟪(rotSignal a θ₁).1, (rotSignal b θ₂).1⟫ + ⟪(rotSignal a θ₁).2, (rotSignal b θ₂).2⟫ =
      complexInnerRe a b * Real.cos (θ₁ - θ₂) + complexInnerIm a b * Real.sin (θ₁ - θ₂) := by
  simp only [rotSignal, complexInnerRe, complexInnerIm, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, Real.cos_sub, Real.sin_sub]
  ring

/-- The self Hermitian inner norm equals the squared Euclidean norm `‖a.1‖² + ‖a.2‖²`. -/
theorem complexInnerNorm_self {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexInnerNorm a a = ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 := by
  unfold complexInnerNorm complexInnerRe complexInnerIm
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a.2 a.1,
    sub_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]

/-! ### Phase-averaged signal law and likelihood ratio -/

/-- The law of `rotSignal s Θ + Z` where `Θ ~ Unif(-π, π]` is independent of `Z ~ P₀`. -/
def phaseAvgGaussian {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (uniformCircle.prod (stdComplexGaussian ι)).map fun p =>
    ((rotSignal s p.1).1 + p.2.1, (rotSignal s p.1).2 + p.2.2)

/-- The phase-averaged likelihood ratio `Λ_s(x) = (2π)⁻¹ ∫_{-π}^{π} L_{rotSignal s θ}(x) dθ`. -/
def phaseAvgLR {ι : Type*} [Fintype ι]
    (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ∫ θ, gaussLRPair (rotSignal s θ) x ∂uniformCircle

theorem phaseAvgLR_nonneg {ι : Type*} [Fintype ι]
    (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : 0 ≤ phaseAvgLR s x :=
  integral_nonneg fun θ => gaussLRPair_nonneg (rotSignal s θ) x

@[fun_prop]
theorem measurable_phaseAvgLR {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Measurable (phaseAvgLR s) := by
  unfold phaseAvgLR
  have hcont : Continuous fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × ℝ =>
      gaussLRPair (rotSignal s p.2) p.1 :=
    continuous_gaussLRPair_comp ((continuous_rotSignal s).comp continuous_snd) continuous_fst
  exact hcont.stronglyMeasurable.integral_prod_right.measurable

theorem ofReal_phaseAvgLR {ι : Type*} [Fintype ι]
    (s x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ENNReal.ofReal (phaseAvgLR s x) =
      ∫⁻ θ, ENNReal.ofReal (gaussLRPair (rotSignal s θ) x) ∂uniformCircle := by
  unfold phaseAvgLR
  exact (lintegral_uniformCircle_ofReal_continuous
    ((continuous_gaussLRPair_left x).comp (continuous_rotSignal s))
    (fun θ => gaussLRPair_nonneg _ _)).symm

/-- `phaseAvgGaussian s` has density `phaseAvgLR s` with respect to `stdComplexGaussian ι`. -/
theorem phaseAvgGaussian_eq_withDensity {ι : Type*} [Fintype ι]
    (s : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    phaseAvgGaussian s =
      (stdComplexGaussian ι).withDensity fun x => ENNReal.ofReal (phaseAvgLR s x) := by
  ext A hA
  let fadd : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun p => ((rotSignal s p.1).1 + p.2.1, (rotSignal s p.1).2 + p.2.2)
  have hmeas_add : Measurable fadd := Continuous.measurable (by unfold fadd; fun_prop)
  rw [phaseAvgGaussian, Measure.map_apply hmeas_add hA,
    ← lintegral_indicator_one (hmeas_add hA),
    lintegral_prod _ (measurable_one.indicator (hmeas_add hA)).aemeasurable]
  have hslice (θ : ℝ) :
      ∫⁻ z, (fadd ⁻¹' A).indicator 1 (θ, z) ∂(stdComplexGaussian ι) =
        ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (gaussLRPair (rotSignal s θ) x)) x
          ∂(stdComplexGaussian ι) := by
    have hind : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        (fadd ⁻¹' A).indicator (1 : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ≥0∞) (θ, z)) =
        fun z => A.indicator (1 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞)
          ((rotSignal s θ).1 + z.1, (rotSignal s θ).2 + z.2) := by
      ext z; by_cases hz : ((rotSignal s θ).1 + z.1, (rotSignal s θ).2 + z.2) ∈ A <;> simp [hz, fadd]
    rw [hind, ← lintegral_map (measurable_one.indicator hA) (Continuous.measurable (by fun_prop)),
      lintegral_indicator_one hA]
    change shiftedComplexGaussian (rotSignal s θ) A = _
    rw [shiftedComplexGaussian_eq_withDensity, withDensity_apply _ hA, ← lintegral_indicator hA]
  simp_rw [hslice]
  have hswap_meas : Measurable fun p : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
      A.indicator (fun x => ENNReal.ofReal (gaussLRPair (rotSignal s p.1) x)) p.2 := by
    have h1 : Measurable fun p : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
        ENNReal.ofReal (gaussLRPair (rotSignal s p.1) p.2) :=
      (continuous_gaussLRPair_comp ((continuous_rotSignal s).comp continuous_fst)
        continuous_snd).measurable.ennreal_ofReal
    have heq : (fun p : ℝ × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
        A.indicator (fun x => ENNReal.ofReal (gaussLRPair (rotSignal s p.1) x)) p.2) =
        (Set.univ ×ˢ A).indicator (fun p => ENNReal.ofReal (gaussLRPair (rotSignal s p.1) p.2)) := by
      ext ⟨θ, x⟩; by_cases hx : x ∈ A <;> simp [hx]
    rw [heq]
    exact h1.indicator (MeasurableSet.univ.prod hA)
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · simp [hx, ofReal_phaseAvgLR]
  · simp [hx]

/-! ### Stretch A4.1a: Exact second-moment identity `E_{P₀}[Λ_a Λ_b] = I₀(|⟪a, b⟫_ℂ|)` -/

/-- Lower-integral form of A4.1a. -/
theorem lintegral_phaseAvgLR_mul {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫⁻ x, ENNReal.ofReal (phaseAvgLR a x * phaseAvgLR b x) ∂(stdComplexGaussian ι) =
      ENNReal.ofReal (Real.besselI 0 (complexInnerNorm a b)) := by
  have hprod_x (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      ENNReal.ofReal (phaseAvgLR a x * phaseAvgLR b x) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussLRPair (rotSignal a p.1) x * gaussLRPair (rotSignal b p.2) x)
          ∂(uniformCircle.prod uniformCircle) := by
    have hca : Continuous fun θ : ℝ => gaussLRPair (rotSignal a θ) x :=
      (continuous_gaussLRPair_left x).comp (continuous_rotSignal a)
    have hcb : Continuous fun θ : ℝ => gaussLRPair (rotSignal b θ) x :=
      (continuous_gaussLRPair_left x).comp (continuous_rotSignal b)
    rw [ENNReal.ofReal_mul (phaseAvgLR_nonneg a x), ofReal_phaseAvgLR a x, ofReal_phaseAvgLR b x,
      ← lintegral_prod_mul hca.measurable.ennreal_ofReal.aemeasurable
        hcb.measurable.ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (gaussLRPair_nonneg _ _)]
  simp_rw [hprod_x]
  have hcont_joint : Continuous fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (ℝ × ℝ) =>
      gaussLRPair (rotSignal a q.2.1) q.1 * gaussLRPair (rotSignal b q.2.2) q.1 := by
    have hc1 : Continuous fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (ℝ × ℝ) =>
        gaussLRPair (rotSignal a q.2.1) q.1 :=
      continuous_gaussLRPair_comp ((continuous_rotSignal a).comp (continuous_fst.comp continuous_snd))
        continuous_fst
    have hc2 : Continuous fun q : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (ℝ × ℝ) =>
        gaussLRPair (rotSignal b q.2.2) q.1 :=
      continuous_gaussLRPair_comp ((continuous_rotSignal b).comp (continuous_snd.comp continuous_snd))
        continuous_fst
    exact hc1.mul hc2
  rw [lintegral_lintegral_swap hcont_joint.measurable.ennreal_ofReal.aemeasurable]
  refine (lintegral_congr fun p : ℝ × ℝ => lintegral_gaussLRPair_mul (rotSignal a p.1) (rotSignal b p.2)).trans ?_
  have hcont_exp : Continuous fun p : ℝ × ℝ =>
      Real.exp (⟪(rotSignal a p.1).1, (rotSignal b p.2).1⟫ +
        ⟪(rotSignal a p.1).2, (rotSignal b p.2).2⟫) := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · exact (continuous_fst.comp ((continuous_rotSignal a).comp continuous_fst)).inner
        (continuous_fst.comp ((continuous_rotSignal b).comp continuous_snd))
    · exact (continuous_snd.comp ((continuous_rotSignal a).comp continuous_fst)).inner
        (continuous_snd.comp ((continuous_rotSignal b).comp continuous_snd))
  rw [lintegral_prod _ hcont_exp.measurable.ennreal_ofReal.aemeasurable]
  obtain ⟨φ, hre, him⟩ := exists_polar_coords (complexInnerRe a b) (complexInnerIm a b)
  have hre' : complexInnerRe a b = complexInnerNorm a b * Real.cos φ := hre
  have him' : complexInnerIm a b = complexInnerNorm a b * Real.sin φ := him
  have hinner (θ₁ : ℝ) :
      ∫⁻ θ₂, ENNReal.ofReal (Real.exp (⟪(rotSignal a θ₁).1, (rotSignal b θ₂).1⟫ +
          ⟪(rotSignal a θ₁).2, (rotSignal b θ₂).2⟫)) ∂uniformCircle =
        ENNReal.ofReal (Real.besselI 0 (complexInnerNorm a b)) := by
    have htrig (θ₂ : ℝ) :
        Real.exp (⟪(rotSignal a θ₁).1, (rotSignal b θ₂).1⟫ +
            ⟪(rotSignal a θ₁).2, (rotSignal b θ₂).2⟫) =
          Real.exp (complexInnerNorm a b * Real.cos (θ₂ - (θ₁ - φ))) := by
      rw [inner_rotSignal, hre', him']
      congr 1
      have hcos : Real.cos (θ₂ - (θ₁ - φ)) = Real.cos ((θ₁ - θ₂) - φ) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hcos, Real.cos_sub (θ₁ - θ₂) φ]
      ring
    simp_rw [htrig]
    rw [lintegral_uniformCircle_ofReal_continuous (by fun_prop) (fun _ => (Real.exp_pos _).le),
      integral_uniformCircle_exp_cos_sub]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- Integrability of `phaseAvgLR a * phaseAvgLR b`. -/
theorem integrable_phaseAvgLR_mul {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Integrable (fun x => phaseAvgLR a x * phaseAvgLR b x) (stdComplexGaussian ι) := by
  refine ⟨((measurable_phaseAvgLR a).mul (measurable_phaseAvgLR b)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
      mul_nonneg (phaseAvgLR_nonneg a x) (phaseAvgLR_nonneg b x))).2 ?_⟩
  rw [lintegral_phaseAvgLR_mul]
  exact ENNReal.ofReal_lt_top

/-- **Stretch A4.1a (key identity):**
`E_{P₀}[Λ_a Λ_b] = I₀(|⟪a, b⟫_ℂ|)`. -/
theorem integral_phaseAvgLR_mul {ι : Type*} [Fintype ι]
    (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫ x, phaseAvgLR a x * phaseAvgLR b x ∂(stdComplexGaussian ι) =
      Real.besselI 0 (complexInnerNorm a b) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (phaseAvgLR_nonneg a x) (phaseAvgLR_nonneg b x))
    ((measurable_phaseAvgLR a).mul (measurable_phaseAvgLR b)).aestronglyMeasurable,
    lintegral_phaseAvgLR_mul,
    ENNReal.toReal_ofReal (Real.besselI_zero_left_pos _).le]

theorem integral_phaseAvgLR {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫ x, phaseAvgLR a x ∂(stdComplexGaussian ι) = 1 := by
  have h := integral_phaseAvgLR_mul a (0, 0)
  have h0 : ∀ x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, phaseAvgLR (0, 0) x = 1 := fun x => by
    simp [phaseAvgLR, rotSignal, gaussLRPair, gaussLR]
  have hnorm0 : complexInnerNorm a (0, 0) = 0 := by
    simp [complexInnerNorm, complexInnerRe, complexInnerIm]
  simp only [h0, mul_one, hnorm0, Real.besselI_zero, ite_true] at h
  exact h

theorem integrable_phaseAvgLR {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Integrable (phaseAvgLR a) (stdComplexGaussian ι) := by
  have h := integrable_phaseAvgLR_mul a (0, 0)
  have h0 : (fun x => phaseAvgLR a x * phaseAvgLR (0, 0) x) = phaseAvgLR a := by
    ext x; simp [phaseAvgLR, rotSignal, gaussLRPair, gaussLR]
  rwa [h0] at h

/-! ### Stretch A4.1b: Unknown-phase mixture bound and depth ceiling -/

/-- Uniform mixture of `N` unknown-phase complex signals. -/
def phaseAvgMixture {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, phaseAvgGaussian (s i)

/-- Likelihood ratio of the unknown-phase mixture. -/
def phaseAvgMixtureLR {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, phaseAvgLR (s i) x

theorem phaseAvgMixtureLR_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : 0 ≤ phaseAvgMixtureLR s x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ => phaseAvgLR_nonneg (s i) x)

@[fun_prop]
theorem measurable_phaseAvgMixtureLR {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Measurable (phaseAvgMixtureLR s) := by
  unfold phaseAvgMixtureLR
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_phaseAvgLR (s i))

theorem phaseAvgMixture_eq_withDensity {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    phaseAvgMixture s =
      (stdComplexGaussian ι).withDensity fun x => ENNReal.ofReal (phaseAvgMixtureLR s x) := by
  rw [phaseAvgMixture]
  simp_rw [phaseAvgGaussian_eq_withDensity]
  rw [sum_withDensity _ Finset.univ _ fun i _ => (measurable_phaseAvgLR (s i)).ennreal_ofReal,
    ← withDensity_smul _ (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_phaseAvgLR (s i)).ennreal_ofReal)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, phaseAvgMixtureLR]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => phaseAvgLR_nonneg (s i) x]

theorem integral_phaseAvgMixtureLR {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫ x, phaseAvgMixtureLR s x ∂(stdComplexGaussian ι) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [phaseAvgMixtureLR, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_phaseAvgLR (s i)]
  simp only [integral_phaseAvgLR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hN0

theorem integrable_phaseAvgMixtureLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    Integrable (fun x => (phaseAvgMixtureLR s x) ^ 2) (stdComplexGaussian ι) := by
  have hexp : (fun x => (phaseAvgMixtureLR s x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        phaseAvgLR (s i) x * phaseAvgLR (s j) x := by
    ext x
    rw [phaseAvgMixtureLR, mul_pow, inv_pow, sq (∑ i : Fin N, phaseAvgLR (s i) x),
      Finset.sum_mul_sum]
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => integrable_phaseAvgLR_mul (s i) (s j)).const_mul _

theorem integral_phaseAvgMixtureLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ∫ x, (phaseAvgMixtureLR s x) ^ 2 ∂(stdComplexGaussian ι) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, Real.besselI 0 (complexInnerNorm (s i) (s j)) := by
  have hexp : (fun x => (phaseAvgMixtureLR s x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        phaseAvgLR (s i) x * phaseAvgLR (s j) x := by
    ext x
    rw [phaseAvgMixtureLR, mul_pow, inv_pow, sq (∑ i : Fin N, phaseAvgLR (s i) x),
      Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => integrable_phaseAvgLR_mul (s i) (s j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => integrable_phaseAvgLR_mul (s i) (s j)]
  exact Finset.sum_congr rfl fun j _ => integral_phaseAvgLR_mul (s i) (s j)

/-- **Stretch A4.1b (TV bound for arbitrary unknown-phase complex signals):** -/
theorem statTvDist_phaseAvgMixture_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    statTvDist (phaseAvgMixture s) (stdComplexGaussian ι) ≤
      (1 / 2 : ℝ) * Real.sqrt
        (((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin N, ∑ j : Fin N, Real.besselI 0 (complexInnerNorm (s i) (s j))) - 1) := by
  rw [phaseAvgMixture_eq_withDensity hN s, ← integral_phaseAvgMixtureLR_sq s]
  exact statTvDist_withDensity_le_half_sqrt_chiSq (measurable_phaseAvgMixtureLR s)
    (phaseAvgMixtureLR_nonneg s) (integral_phaseAvgMixtureLR hN s)
    (integrable_phaseAvgMixtureLR_sq s)

/-- **Stretch A4.1b (test bound for arbitrary unknown-phase complex signals):** -/
theorem abs_integral_test_phaseAvgMixture_sub_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ x, φ x ∂(phaseAvgMixture s) - ∫ x, φ x ∂(stdComplexGaussian ι)| ≤
      (1 / 2 : ℝ) * Real.sqrt
        (((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin N, ∑ j : Fin N, Real.besselI 0 (complexInnerNorm (s i) (s j))) - 1) := by
  rw [phaseAvgMixture_eq_withDensity hN s, ← integral_phaseAvgMixtureLR_sq s]
  exact abs_integral_test_sub_le_half_sqrt_chiSq (measurable_phaseAvgMixtureLR s)
    (phaseAvgMixtureLR_nonneg s) (integral_phaseAvgMixtureLR hN s)
    (integrable_phaseAvgMixtureLR_sq s) hφ

/-- Algebraic simplification for complex-orthogonal equal-norm signals. -/
theorem double_sum_besselI_orth {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ρ : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → complexInnerNorm (s i) (s j) = 0)
    (hnorm : ∀ i : Fin N, ‖(s i).1‖ ^ 2 + ‖(s i).2‖ ^ 2 = ρ ^ 2) :
    ((N : ℝ) ^ 2)⁻¹ *
        (∑ i : Fin N, ∑ j : Fin N, Real.besselI 0 (complexInnerNorm (s i) (s j))) - 1 =
      (Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinner (i : Fin N) :
      ∑ j : Fin N, Real.besselI 0 (complexInnerNorm (s i) (s j)) =
        Real.besselI 0 (ρ ^ 2) + ((N : ℝ) - 1) := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun j : Fin N => Real.besselI 0 (complexInnerNorm (s i) (s j))) (Finset.mem_univ i)).symm
    rw [hsplit, complexInnerNorm_self, hnorm i]
    have hoff : ∑ j ∈ Finset.univ.erase i, Real.besselI 0 (complexInnerNorm (s i) (s j)) =
        (N : ℝ) - 1 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          Real.besselI 0 (complexInnerNorm (s i) (s j)) = 1 := fun j hj => by
        rw [horth i j (Finset.ne_of_mem_erase hj).symm, Real.besselI_zero]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hoff]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- **Stretch A4.1c (Unknown-phase statistical depth ceiling):**
For `N` complex-orthogonal equal-norm signals with unknown uniform phase, any test of level `α`
and power `≥ 1 - β` (with `0 ≤ 1 - α - β`) requires `1 + 4 N (1 - α - β)² ≤ I₀(ρ²)`. -/
theorem phaseAvg_depth_ceiling {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ρ α β : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → complexInnerNorm (s i) (s j) = 0)
    (hnorm : ∀ i : Fin N, ‖(s i).1‖ ^ 2 + ‖(s i).2‖ ^ 2 = ρ ^ 2)
    {φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hlevel : ∫ x, φ x ∂(stdComplexGaussian ι) ≤ α)
    (hpower : 1 - β ≤ ∫ x, φ x ∂(phaseAvgMixture s))
    (hmargin : 0 ≤ 1 - α - β) :
    1 + 4 * (N : ℝ) * (1 - α - β) ^ 2 ≤ Real.besselI 0 (ρ ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hbound := abs_integral_test_phaseAvgMixture_sub_le hN s hφ
  rw [double_sum_besselI_orth hN s ρ horth hnorm] at hbound
  have hdiff : 1 - α - β ≤ (1 / 2 : ℝ) * Real.sqrt ((Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ)) :=
    calc 1 - α - β
        ≤ ∫ x, φ x ∂(phaseAvgMixture s) - ∫ x, φ x ∂(stdComplexGaussian ι) := by linarith
      _ ≤ |∫ x, φ x ∂(phaseAvgMixture s) - ∫ x, φ x ∂(stdComplexGaussian ι)| := le_abs_self _
      _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ)) := hbound
  have hI0_ge : 1 ≤ Real.besselI 0 (ρ ^ 2) := Real.one_le_besselI_zero_left (ρ ^ 2)
  have hrad_nonneg : 0 ≤ (Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ) :=
    div_nonneg (sub_nonneg.2 hI0_ge) hNpos.le
  have hsq : (1 - α - β) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.sqrt ((Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hmargin hdiff 2
  rw [mul_pow, Real.sq_sqrt hrad_nonneg] at hsq
  have h4 : 4 * (1 - α - β) ^ 2 ≤ (Real.besselI 0 (ρ ^ 2) - 1) / (N : ℝ) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hNpos.le
  rw [mul_div_cancel₀ _ hNpos.ne'] at h5
  linarith

/-- Consequence: unknown phase implies at least the same log ceiling `ρ² ≥ log(1 + 4 N (1 - α - β)²)`. -/
theorem phaseAvg_depth_ceiling_log {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ρ α β : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → complexInnerNorm (s i) (s j) = 0)
    (hnorm : ∀ i : Fin N, ‖(s i).1‖ ^ 2 + ‖(s i).2‖ ^ 2 = ρ ^ 2)
    {φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hlevel : ∫ x, φ x ∂(stdComplexGaussian ι) ≤ α)
    (hpower : 1 - β ≤ ∫ x, φ x ∂(phaseAvgMixture s))
    (hmargin : 0 ≤ 1 - α - β) :
    Real.log (1 + 4 * (N : ℝ) * (1 - α - β) ^ 2) ≤ ρ ^ 2 := by
  have hI0 := phaseAvg_depth_ceiling hN s ρ α β horth hnorm hφ hlevel hpower hmargin
  have hle : 1 + 4 * (N : ℝ) * (1 - α - β) ^ 2 ≤ Real.exp (ρ ^ 2) :=
    hI0.trans (besselI_zero_le_exp (sq_nonneg ρ))
  have hpos : 0 < 1 + 4 * (N : ℝ) * (1 - α - β) ^ 2 := by positivity
  calc Real.log (1 + 4 * (N : ℝ) * (1 - α - β) ^ 2)
      ≤ Real.log (Real.exp (ρ ^ 2)) := Real.log_le_log hpos hle
    _ = ρ ^ 2 := Real.log_exp (ρ ^ 2)

theorem isProbabilityMeasure_phaseAvgMixture {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (s : Fin N → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (phaseAvgMixture s) := by
  rw [phaseAvgMixture_eq_withDensity hN s]
  exact isProbabilityMeasure_withDensity_ofReal (phaseAvgMixtureLR_nonneg s)
    (integrable_of_integrable_sq (measurable_phaseAvgMixtureLR s)
      (integrable_phaseAvgMixtureLR_sq s))
    (integral_phaseAvgMixtureLR hN s)

/-- **Non-vacuity witness for A4.1:** For every `N : ℕ` and `ρ : ℝ`, there exist `N`
complex-orthogonal signals in `ℝ^(Fin N) × ℝ^(Fin N)` of common squared norm `ρ²`. -/
theorem exists_complex_orth_equal_norm_signals (N : ℕ) (ρ : ℝ) :
    ∃ s : Fin N → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N),
      (∀ i j : Fin N, i ≠ j → complexInnerNorm (s i) (s j) = 0) ∧
      (∀ i : Fin N, ‖(s i).1‖ ^ 2 + ‖(s i).2‖ ^ 2 = ρ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  refine ⟨fun i => (ρ • b i, 0), ?_, ?_⟩
  · intro i j hij
    simp only [complexInnerNorm, complexInnerRe, complexInnerIm, inner_zero_right, inner_zero_left,
      add_zero, sub_zero, zero_pow two_ne_zero, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.1 b.orthonormal i j, ite_eq_right hij, mul_zero, Real.sqrt_zero]
  · intro i
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, sq_abs, norm_zero,
      zero_pow two_ne_zero, add_zero]

end GWCeiling
