-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Statistics.Experiments.Tests
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Statistical depth ceiling: Gaussian second-moment bound (Targets A1–A3)

This file formalizes:
1. A general chi-square / second-moment upper bound on statistical total variation distance and
 randomized-test advantage for any probability measure `P` with an `L²(P₀)` likelihood ratio.
2. **A1**: The exact Gaussian likelihood-ratio product expectation
 `E_{P₀}[L_a L_b] = exp ⟪a, b⟫` on `EuclideanSpace ℝ ι`, where `L_a = dP_a / dP₀`.
3. **A2**: The Gaussian mixture second-moment bound
 `statTvDist P̄ P₀ ≤ (1/2) * √((1/N²) ∑_{i,j} exp ⟪μ_i, μ_j⟫ - 1)` and the equivalent
 bound on `|E_{P̄}[φ] - E_{P₀}[φ]|` for every randomized test `φ : X → [0, 1]`.
4. **A3**: The orthogonal equal-norm ceiling corollary: if `⟪μ_i, μ_j⟫ = 0` (`i ≠ j`) and
 `‖μ_i‖² = ρ²`, then any test of level `α` and power `≥ 1 - β` (with `0 ≤ 1 - α - β`)
 requires `ρ² ≥ log (1 + 4 N (1 - α - β)²)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace GWCeiling

/-! ### Normalization of Statistical Total Variation Distance -/

/-- The statistical total variation distance `sup_A |μ(A) - ν(A)| ∈ [0, 1]` between finite
measures, equal to half of Mathlib's signed-measure norm `MeasureTheory.tvDist μ ν ∈ [0, 2]`. -/
def statTvDist {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

theorem statTvDist_nonneg {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ statTvDist μ ν :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem statTvDist_comm {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    statTvDist μ ν = statTvDist ν μ := by
  simp [statTvDist, MeasureTheory.tvDist_comm]

/-- For probability measures, `statTvDist μ ν` bounds `|μ.real s - ν.real s|` on every
measurable event `s`. -/
theorem abs_measureReal_sub_le_statTvDist {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ statTvDist μ ν := by
  have h1 : ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P.real s - Q.real s ≤ statTvDist P Q := by
    intro P Q _ _
    have hmass : P univ = Q univ := by simp
    have hle : etvDist P Q ≤ 2 * (etvDist P Q / 2) := by
      rw [div_eq_mul_inv, mul_comm (etvDist P Q), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    have hs_le : P s ≤ Q s + etvDist P Q / 2 :=
      (MeasureTheory.etvDist_le_two_mul_iff hmass).1 hle s hs
    have htoReal : P.real s ≤ Q.real s + (etvDist P Q / 2).toReal := by
      have hne : Q s + etvDist P Q / 2 ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨measure_ne_top Q s,
          ENNReal.div_ne_top (MeasureTheory.etvDist_ne_top P Q) two_ne_zero⟩
      calc P.real s = (P s).toReal := rfl
        _ ≤ (Q s + etvDist P Q / 2).toReal := ENNReal.toReal_mono hne hs_le
        _ = Q.real s + (etvDist P Q / 2).toReal :=
            ENNReal.toReal_add (measure_ne_top Q s)
              (ENNReal.div_ne_top (MeasureTheory.etvDist_ne_top P Q) two_ne_zero)
    have hdiv : (etvDist P Q / 2).toReal = statTvDist P Q := by
      rw [statTvDist, MeasureTheory.tvDist, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      ring
    linarith
  rw [abs_le]
  constructor
  · have h := h1 ν μ
    rw [statTvDist_comm] at h
    linarith
  · exact h1 μ ν

/-! ### General Second-Moment / Chi-Square Bound -/

/-- For a probability measure `P₀`, if `g` and `g²` are integrable, then `(∫ g)² ≤ ∫ g²`. -/
theorem sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} (hg : Integrable g P₀) (hg2 : Integrable (fun x => g x ^ 2) P₀) :
    (∫ x, g x ∂P₀) ^ 2 ≤ ∫ x, g x ^ 2 ∂P₀ := by
  set c : ℝ := ∫ x, g x ∂P₀
  have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂P₀ :=
    integral_nonneg fun x => sq_nonneg (g x - c)
  have hexp : (fun x => (g x - c) ^ 2) = fun x => g x ^ 2 - 2 * c * g x + c ^ 2 := by
    ext x; ring
  have hlin : Integrable (fun x => 2 * c * g x) P₀ := hg.const_mul (2 * c)
  have hsub : Integrable (fun x => g x ^ 2 - 2 * c * g x) P₀ := hg2.sub hlin
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hg2 hlin,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  dsimp only [c] at hnonneg ⊢
  nlinarith

/-- A measurable function with `P₀`-integrable square is itself `P₀`-integrable when `P₀` is
a probability measure. -/
theorem integrable_of_integrable_sq {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_sq : Integrable (fun x => f x ^ 2) P₀) :
    Integrable f P₀ := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]

/-- A probability measure weighted by a nonnegative measurable density of integral `1` is a
probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1) :
    IsProbabilityMeasure (P₀.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_intble (ae_of_all _ hf_nonneg), hf_int,
    ENNReal.ofReal_one]

/-- Integration against `P₀.withDensity (ENNReal.ofReal ∘ f)` equals weighting by `f`. -/
theorem integral_withDensity_ofReal_mul {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (g : X → ℝ) :
    ∫ x, g x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, f x * g x ∂P₀ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul]

/-- The variance of a unit-mean `L²` density is nonnegative, so `1 ≤ ∫ f² dP₀`. -/
theorem one_le_integral_sq_of_integral_eq_one {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_meas : Measurable f)
    (hf_int : ∫ x, f x ∂P₀ = 1) (hf_sq : Integrable (fun x => f x ^ 2) P₀) :
    1 ≤ ∫ x, f x ^ 2 ∂P₀ := by
  have hf_intble : Integrable f P₀ := integrable_of_integrable_sq hf_meas hf_sq
  have h := sq_integral_le_integral_sq hf_intble hf_sq
  rw [hf_int, one_pow] at h
  exact h

/-- **General chi-square / second-moment bound for randomized tests.**
If `P = f · P₀` with `f ≥ 0`, `∫ f dP₀ = 1`, and `f ∈ L²(P₀)`, then every randomized test
`φ : X → [0, 1]` has `|E_P[φ] - E_{P₀}[φ]| ≤ (1/2) √(E_{P₀}[f²] - 1)`. -/
theorem abs_integral_test_sub_le_half_sqrt_chiSq
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂P₀ = 1) (hf_sq : Integrable (fun x => f x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) - ∫ x, φ x ∂P₀| ≤
      (1 / 2 : ℝ) * Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1) := by
  have hf_intble : Integrable f P₀ := integrable_of_integrable_sq hf_meas hf_sq
  have hf_sub_intble : Integrable (fun x => f x - 1) P₀ := hf_intble.sub (integrable_const 1)
  have hf_sub_zero : ∫ x, (f x - 1) ∂P₀ = 0 := by
    rw [integral_sub hf_intble (integrable_const 1), hf_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hdiff :
      ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) - ∫ x, φ x ∂P₀ =
        ∫ x, (φ x - 1 / 2) * (f x - 1) ∂P₀ := by
    rw [integral_withDensity_ofReal_mul hf_meas hf_nonneg φ]
    have h1 : Integrable (fun x => f x * φ x) P₀ := by
      simpa only [mul_comm] using hφ.integrable_mul hf_intble
    have h2 : Integrable φ P₀ := hφ.integrable P₀
    have h12 : Integrable (fun x => f x * φ x - φ x) P₀ := h1.sub h2
    have h3 : Integrable (fun x => (1 / 2 : ℝ) * (f x - 1)) P₀ := hf_sub_intble.const_mul _
    rw [← integral_sub h1 h2]
    have hzero : ∫ x, (1 / 2 : ℝ) * (f x - 1) ∂P₀ = 0 := by
      rw [integral_const_mul, hf_sub_zero, mul_zero]
    rw [← sub_zero (∫ x, (f x * φ x - φ x) ∂P₀), ← hzero, ← integral_sub h12 h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have hprod_intble : Integrable (fun x => (φ x - 1 / 2) * (f x - 1)) P₀ := by
    refine hf_sub_intble.abs.const_mul (1 / 2 : ℝ) |>.mono'
      ((hφ.measurable.sub measurable_const).mul (hf_meas.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hφ_bd : |φ x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hφ.nonneg x], by linarith [hφ.le_one x]⟩
    exact mul_le_mul_of_nonneg_right hφ_bd (abs_nonneg _)
  have hL1 : |∫ x, (φ x - 1 / 2) * (f x - 1) ∂P₀| ≤ (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂P₀ := by
    calc |∫ x, (φ x - 1 / 2) * (f x - 1) ∂P₀|
        ≤ ∫ x, |(φ x - 1 / 2) * (f x - 1)| ∂P₀ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (1 / 2 : ℝ) * |f x - 1| ∂P₀ := by
          refine integral_mono hprod_intble.abs (hf_sub_intble.abs.const_mul _) fun x => ?_
          rw [abs_mul]
          have hφ_bd : |φ x - 1 / 2| ≤ 1 / 2 :=
            abs_le.2 ⟨by linarith [hφ.nonneg x], by linarith [hφ.le_one x]⟩
          exact mul_le_mul_of_nonneg_right hφ_bd (abs_nonneg _)
      _ = (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂P₀ := integral_const_mul _ _
  have hsub2 : Integrable (fun x => f x ^ 2 - 2 * f x) P₀ :=
    hf_sq.sub (hf_intble.const_mul 2)
  have hsq_sub_intble : Integrable (fun x => |f x - 1| ^ 2) P₀ := by
    have heq : (fun x => |f x - 1| ^ 2) = fun x => f x ^ 2 - 2 * f x + 1 := by
      ext x; rw [sq_abs]; ring
    rw [heq]
    exact hsub2.add (integrable_const 1)
  have hsq_eval : ∫ x, |f x - 1| ^ 2 ∂P₀ = (∫ x, f x ^ 2 ∂P₀) - 1 := by
    have heq : (fun x => |f x - 1| ^ 2) = fun x => f x ^ 2 - 2 * f x + 1 := by
      ext x; rw [sq_abs]; ring
    rw [heq, integral_add hsub2 (integrable_const 1),
      integral_sub hf_sq (hf_intble.const_mul 2), integral_const_mul, hf_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hCS : ∫ x, |f x - 1| ∂P₀ ≤ Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1) := by
    have hsq := sq_integral_le_integral_sq hf_sub_intble.abs hsq_sub_intble
    rw [hsq_eval] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  rw [hdiff]
  exact hL1.trans (mul_le_mul_of_nonneg_left hCS (by norm_num))

/-- **General chi-square / second-moment bound for statistical total variation distance.** -/
theorem statTvDist_withDensity_le_half_sqrt_chiSq
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂P₀ = 1) (hf_sq : Integrable (fun x => f x ^ 2) P₀) :
    statTvDist (P₀.withDensity fun x => ENNReal.ofReal (f x)) P₀ ≤
      (1 / 2 : ℝ) * Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1) := by
  have hf_intble : Integrable f P₀ := integrable_of_integrable_sq hf_meas hf_sq
  have : IsProbabilityMeasure (P₀.withDensity fun x => ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_intble hf_int
  set P := P₀.withDensity fun x => ENNReal.ofReal (f x)
  set B : ℝ := (1 / 2 : ℝ) * Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hmass : P univ = P₀ univ := by simp
  have hetv : etvDist P P₀ ≤ 2 * ENNReal.ofReal B := by
    refine (MeasureTheory.etvDist_le_two_mul_iff hmass).2 fun A hA => ?_
    have htest := abs_integral_test_sub_le_half_sqrt_chiSq hf_meas hf_nonneg hf_int hf_sq
      (TauCeti.isStatisticalTest_indicator_one_iff.2 hA)
    rw [integral_indicator_one hA, integral_indicator_one hA] at htest
    have hsub : P.real A ≤ P₀.real A + B := by
      change P.real A ≤ P₀.real A + (1 / 2 : ℝ) * Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1)
      have hle := (abs_le.1 htest).2
      dsimp only [P] at *
      linarith
    have hofReal := ENNReal.ofReal_le_ofReal hsub
    rw [ENNReal.ofReal_add measureReal_nonneg hB_nonneg,
      ofReal_measureReal (measure_ne_top P A), ofReal_measureReal (measure_ne_top P₀ A)] at hofReal
    exact hofReal
  have htv : MeasureTheory.tvDist P P₀ ≤ 2 * B := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hB_nonneg] at h
    exact h
  rw [statTvDist]
  linarith

/-- Mathlib-normalized (`tvDist ∈ [0, 2]`) form of the chi-square bound. -/
theorem tvDist_withDensity_le_sqrt_chiSq
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂P₀ = 1) (hf_sq : Integrable (fun x => f x ^ 2) P₀) :
    MeasureTheory.tvDist (P₀.withDensity fun x => ENNReal.ofReal (f x)) P₀ ≤
      Real.sqrt ((∫ x, f x ^ 2 ∂P₀) - 1) := by
  have h := statTvDist_withDensity_le_half_sqrt_chiSq hf_meas hf_nonneg hf_int hf_sq
  rw [statTvDist] at h
  linarith

/-! ### Target A1: Gaussian Likelihood Ratio and Key Identity -/

/-- One-dimensional Gaussian likelihood ratio `L_a(x) = exp(a x - a² / 2)`. -/
def gaussLR1D (a x : ℝ) : ℝ :=
  Real.exp (a * x - a ^ 2 / 2)

theorem gaussLR1D_pos (a x : ℝ) : 0 < gaussLR1D a x := Real.exp_pos _

theorem gaussLR1D_nonneg (a x : ℝ) : 0 ≤ gaussLR1D a x := (gaussLR1D_pos a x).le

@[fun_prop]
theorem measurable_gaussLR1D (a : ℝ) : Measurable (gaussLR1D a) := by
  unfold gaussLR1D; fun_prop

/-- In 1D, `N(a, 1)` is `N(0, 1)` weighted by `gaussLR1D a`. -/
theorem gaussianReal_eq_withDensity_gaussLR1D (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (gaussLR1D a x) := by
  rw [gaussianReal_of_var_ne_zero a one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (measurable_gaussLR1D a).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  congr 1
  simp only [gaussianPDFReal_def, gaussLR1D, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Target A1 (1D):** `E_{N(0,1)}[L_a L_b] = exp(a b)`. -/
theorem integral_gaussLR1D_mul (a b : ℝ) :
    ∫ x, gaussLR1D a x * gaussLR1D b x ∂(gaussianReal 0 1) = Real.exp (a * b) := by
  have heq : (fun x => gaussLR1D a x * gaussLR1D b x) =
      fun x => Real.exp (-(a ^ 2 / 2 + b ^ 2 / 2)) * Real.exp ((a + b) * x) := by
    ext x
    simp only [gaussLR1D, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul]
  have hmgf : ∫ x, Real.exp ((a + b) * x) ∂(gaussianReal 0 1) = Real.exp ((a + b) ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (a + b)
    simpa [mgf] using h
  rw [hmgf, ← Real.exp_add]
  congr 1
  ring

/-- In 1D, `L_a L_b` is integrable under `N(0, 1)`. -/
theorem integrable_gaussLR1D_mul (a b : ℝ) :
    Integrable (fun x => gaussLR1D a x * gaussLR1D b x) (gaussianReal 0 1) := by
  by_contra hnot
  have h0 : ∫ x, gaussLR1D a x * gaussLR1D b x ∂(gaussianReal 0 1) = 0 := integral_undef hnot
  rw [integral_gaussLR1D_mul] at h0
  exact (Real.exp_pos (a * b)).ne' h0

/-- The shifted standard Gaussian `P_a = Law(a + Z)` on `EuclideanSpace ℝ ι`. -/
def shiftedGaussian {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (fun z => a + z)

instance isProbabilityMeasure_shiftedGaussian {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (shiftedGaussian a) :=
  ⟨by rw [shiftedGaussian, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The `ι`-dimensional Gaussian likelihood ratio `L_a(x) = exp(⟪a, x⟫ - ‖a‖² / 2)`. -/
def gaussLR {ι : Type*} [Fintype ι] (a x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (⟪a, x⟫ - ‖a‖ ^ 2 / 2)

theorem gaussLR_pos {ι : Type*} [Fintype ι] (a x : EuclideanSpace ℝ ι) : 0 < gaussLR a x :=
  Real.exp_pos _

theorem gaussLR_nonneg {ι : Type*} [Fintype ι] (a x : EuclideanSpace ℝ ι) : 0 ≤ gaussLR a x :=
  (gaussLR_pos a x).le

@[fun_prop]
theorem measurable_gaussLR {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    Measurable (gaussLR a) := by
  unfold gaussLR
  exact (Continuous.measurable (by fun_prop))

/-- `gaussLR a` factors across coordinates as the product of 1D likelihood ratios. -/
theorem gaussLR_toLp {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    gaussLR a (WithLp.toLp 2 x) = ∏ i : ι, gaussLR1D (a i) (x i) := by
  simp only [gaussLR, gaussLR1D, ← Real.exp_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, star_trivial, Finset.sum_sub_distrib, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `shiftedGaussian a` is the product of `N(a i, 1)` pushed forward along `toLp 2`. -/
theorem shiftedGaussian_eq_map_pi {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    shiftedGaussian a =
      (Measure.pi fun i : ι => gaussianReal (a i) 1).map (MeasurableEquiv.toLp 2 (ι → ℝ)) := by
  rw [shiftedGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun z : EuclideanSpace ℝ ι => a + z) ∘ WithLp.toLp 2) =
      (MeasurableEquiv.toLp 2 (ι → ℝ)) ∘ (fun y : ι → ℝ => fun i => a i + y i) := by
    ext y i
    simp [MeasurableEquiv.coe_toLp]
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  congr 1
  have hpi : (fun i : ι => gaussianReal (a i) 1) =
      fun i : ι => (gaussianReal 0 1).map (fun r : ℝ => a i + r) := by
    ext i
    rw [gaussianReal_map_const_add, zero_add]
  rw [hpi, ← Measure.pi_map_pi fun i => (by fun_prop : Measurable fun r : ℝ => a i + r).aemeasurable]

/-- **Target A1a:** `shiftedGaussian a` has density `gaussLR a` with respect to `stdGaussian`. -/
theorem shiftedGaussian_eq_withDensity {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    shiftedGaussian a =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).withDensity
        fun x => ENNReal.ofReal (gaussLR a x) := by
  rw [shiftedGaussian_eq_map_pi]
  have hfam : (fun i : ι => gaussianReal (a i) 1) =
      fun i : ι => (gaussianReal 0 1).withDensity fun r => ENNReal.ofReal (gaussLR1D (a i) r) :=
    funext fun i => gaussianReal_eq_withDensity_gaussLR1D (a i)
  have : ∀ i : ι, SigmaFinite
      ((gaussianReal 0 1).withDensity fun r => ENNReal.ofReal (gaussLR1D (a i) r)) := fun i => by
    rw [← gaussianReal_eq_withDensity_gaussLR1D]
    infer_instance
  rw [hfam, TauCeti.pi_withDensity (fun _ : ι => gaussianReal 0 1)
    (fun i => (measurable_gaussLR1D (a i)).ennreal_ofReal),
    MeasurableEquiv.map_withDensity, MeasurableEquiv.coe_toLp,
    ProbabilityTheory.map_pi_eq_stdGaussian]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussLR1D_nonneg (a i) _]
  congr 1
  have hx : MeasurableEquiv.toLp 2 (ι → ℝ) ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm x) = x :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).apply_symm_apply x
  have h := gaussLR_toLp a ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm x)
  rw [← MeasurableEquiv.coe_toLp, hx] at h
  exact h.symm

/-- The Radon-Nikodym derivative `dP_a / dP₀` equals `ENNReal.ofReal ∘ gaussLR a` almost everywhere. -/
theorem rnDeriv_shiftedGaussian {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    (shiftedGaussian a).rnDeriv (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))
      =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)]
        fun x => ENNReal.ofReal (gaussLR a x) := by
  rw [shiftedGaussian_eq_withDensity]
  exact Measure.rnDeriv_withDensity _ (measurable_gaussLR a).ennreal_ofReal

/-- Lower-integral form of A1: `∫⁻ L_a L_b dP₀ = ENNReal.ofReal (exp ⟪a, b⟫)`. -/
theorem lintegral_gaussLR_mul {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    ∫⁻ x, ENNReal.ofReal (gaussLR a x * gaussLR b x)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (Real.exp ⟪a, b⟫) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    lintegral_map
      (by fun_prop : Measurable fun x => ENNReal.ofReal (gaussLR a x * gaussLR b x))
      (by fun_prop)]
  have hprod : (fun x : ι → ℝ =>
      ENNReal.ofReal (gaussLR a (WithLp.toLp 2 x) * gaussLR b (WithLp.toLp 2 x))) =
      fun x : ι → ℝ => ∏ i : ι, ENNReal.ofReal (gaussLR1D (a i) (x i) * gaussLR1D (b i) (x i)) := by
    ext x
    rw [gaussLR_toLp, gaussLR_toLp, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ =>
        mul_nonneg (gaussLR1D_nonneg _ _) (gaussLR1D_nonneg _ _)]
  rw [hprod, TauCeti.lintegral_fintype_prod_eq_prod _ fun i =>
    (by fun_prop : Measurable fun r => ENNReal.ofReal (gaussLR1D (a i) r * gaussLR1D (b i) r))]
  have h1d (i : ι) :
      ∫⁻ r, ENNReal.ofReal (gaussLR1D (a i) r * gaussLR1D (b i) r) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.exp (a i * b i)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussLR1D_mul (a i) (b i))
      (ae_of_all _ fun r => mul_nonneg (gaussLR1D_nonneg _ _) (gaussLR1D_nonneg _ _)),
      integral_gaussLR1D_mul]
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Target A1 (integrability):** `L_a L_b` is `P₀`-integrable for all `a, b ∈ ℝ^ι`. -/
theorem integrable_gaussLR_mul {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    Integrable (fun x => gaussLR a x * gaussLR b x)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  refine ⟨((measurable_gaussLR a).mul (measurable_gaussLR b)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
      mul_nonneg (gaussLR_nonneg a x) (gaussLR_nonneg b x))).2 ?_⟩
  rw [lintegral_gaussLR_mul]
  exact ENNReal.ofReal_lt_top

/-- **Target A1 (key identity):** `E_{P₀}[L_a L_b] = exp ⟪a, b⟫` for all `a, b ∈ ℝ^ι`. -/
theorem integral_gaussLR_mul {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℝ ι) :
    ∫ x, gaussLR a x * gaussLR b x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      Real.exp ⟪a, b⟫ := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (gaussLR_nonneg a x) (gaussLR_nonneg b x))
    ((measurable_gaussLR a).mul (measurable_gaussLR b)).aestronglyMeasurable,
    lintegral_gaussLR_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Single Gaussian LR has mean `1` under `P₀`. -/
theorem integral_gaussLR {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    ∫ x, gaussLR a x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  have h := integral_gaussLR_mul a 0
  have h0 : ∀ x : EuclideanSpace ℝ ι, gaussLR 0 x = 1 := fun x => by simp [gaussLR]
  simp only [h0, mul_one, inner_zero_right, Real.exp_zero] at h
  exact h

/-- Single Gaussian LR is `P₀`-integrable. -/
theorem integrable_gaussLR {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    Integrable (gaussLR a) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  have h := integrable_gaussLR_mul a 0
  have h0 : (fun x => gaussLR a x * gaussLR 0 x) = gaussLR a := by
    ext x; simp [gaussLR]
  rwa [h0] at h

/-! ### Target A2: Gaussian Mixture Second-Moment Bound -/

/-- Uniform mixture `P̄ = (1/N) ∑_{i : Fin N} P_{μ_i}` of `N` shifted Gaussians. -/
def gaussianMixture {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, shiftedGaussian (μ i)

/-- Likelihood ratio `L̄(x) = (1/N) ∑_{i : Fin N} L_{μ_i}(x)` of the uniform mixture. -/
def mixtureLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, gaussLR (μ i) x

theorem mixtureLR_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : 0 ≤ mixtureLR μ x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ => gaussLR_nonneg (μ i) x)

@[fun_prop]
theorem measurable_mixtureLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) : Measurable (mixtureLR μ) := by
  unfold mixtureLR
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => measurable_gaussLR (μ i))

/-- Finite sum of `withDensity` measures equals `withDensity` of the sum of densities. -/
theorem sum_withDensity {X α : Type*} [MeasurableSpace X] [DecidableEq α]
    (ν : Measure X) (s : Finset α) (g : α → X → ℝ≥0∞) (hg : ∀ i ∈ s, Measurable (g i)) :
    ∑ i ∈ s, ν.withDensity (g i) = ν.withDensity fun x => ∑ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ← withDensity_add_left (hg a (Finset.mem_insert_self a t))]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    simp [Finset.sum_insert ha]

/-- The uniform mixture `gaussianMixture μ` has density `mixtureLR μ` against `stdGaussian`. -/
theorem gaussianMixture_eq_withDensity {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) :
    gaussianMixture μ =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).withDensity
        fun x => ENNReal.ofReal (mixtureLR μ x) := by
  rw [gaussianMixture]
  simp_rw [shiftedGaussian_eq_withDensity]
  rw [sum_withDensity _ Finset.univ _ fun i _ => (measurable_gaussLR (μ i)).ennreal_ofReal,
    ← withDensity_smul _ (Finset.measurable_sum Finset.univ fun i _ =>
      (measurable_gaussLR (μ i)).ennreal_ofReal)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, mixtureLR]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => gaussLR_nonneg (μ i) x]

/-- The mixture likelihood ratio has mean `1` under `P₀` (for `N > 0`). -/
theorem integral_mixtureLR {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) :
    ∫ x, mixtureLR μ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [mixtureLR, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_gaussLR (μ i)]
  simp only [integral_gaussLR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ hN0

/-- `mixtureLR μ` is `P₀`-integrable. -/
theorem integrable_mixtureLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) :
    Integrable (mixtureLR μ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  unfold mixtureLR
  exact (integrable_finsetSum Finset.univ fun i _ => integrable_gaussLR (μ i)).const_mul _

/-- The uniform mixture of `N > 0` shifted Gaussians is a probability measure. -/
theorem isProbabilityMeasure_gaussianMixture {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (gaussianMixture μ) := by
  rw [gaussianMixture_eq_withDensity hN μ]
  exact isProbabilityMeasure_withDensity_ofReal (mixtureLR_nonneg μ)
    (integrable_mixtureLR μ) (integral_mixtureLR hN μ)

/-- `mixtureLR μ` is square-integrable under `P₀`. -/
theorem integrable_mixtureLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) :
    Integrable (fun x => (mixtureLR μ x) ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  have hexp : (fun x => (mixtureLR μ x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, gaussLR (μ i) x * gaussLR (μ j) x := by
    ext x
    rw [mixtureLR, mul_pow, inv_pow, sq (∑ i : Fin N, gaussLR (μ i) x), Finset.sum_mul_sum]
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => integrable_gaussLR_mul (μ i) (μ j)).const_mul _

/-- Exact second moment of the Gaussian mixture likelihood ratio. -/
theorem integral_mixtureLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) :
    ∫ x, (mixtureLR μ x) ^ 2 ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫ := by
  have hexp : (fun x => (mixtureLR μ x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, gaussLR (μ i) x * gaussLR (μ j) x := by
    ext x
    rw [mixtureLR, mul_pow, inv_pow, sq (∑ i : Fin N, gaussLR (μ i) x), Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => integrable_gaussLR_mul (μ i) (μ j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => integrable_gaussLR_mul (μ i) (μ j)]
  exact Finset.sum_congr rfl fun j _ => integral_gaussLR_mul (μ i) (μ j)

/-- **Target A2 (TV bound):**
`statTvDist P̄ P₀ ≤ (1/2) √((1/N²) ∑_{i,j} exp ⟪μ_i, μ_j⟫ - 1)`. -/
theorem statTvDist_gaussianMixture_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) :
    statTvDist (gaussianMixture μ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤
      (1 / 2 : ℝ) * Real.sqrt
        (((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫) - 1) := by
  rw [gaussianMixture_eq_withDensity hN μ, ← integral_mixtureLR_sq μ]
  exact statTvDist_withDensity_le_half_sqrt_chiSq (measurable_mixtureLR μ)
    (mixtureLR_nonneg μ) (integral_mixtureLR hN μ) (integrable_mixtureLR_sq μ)

/-- **Target A2 (test bound):** For every randomized test `φ : X → [0, 1]`,
`|E_{P̄}[φ] - E_{P₀}[φ]| ≤ (1/2) √((1/N²) ∑_{i,j} exp ⟪μ_i, μ_j⟫ - 1)`. -/
theorem abs_integral_test_gaussianMixture_sub_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ x, φ x ∂(gaussianMixture μ) -
        ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))| ≤
      (1 / 2 : ℝ) * Real.sqrt
        (((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫) - 1) := by
  rw [gaussianMixture_eq_withDensity hN μ, ← integral_mixtureLR_sq μ]
  exact abs_integral_test_sub_le_half_sqrt_chiSq (measurable_mixtureLR μ)
    (mixtureLR_nonneg μ) (integral_mixtureLR hN μ) (integrable_mixtureLR_sq μ) hφ

/-! ### Target A3: Orthogonal Equal-Norm Ceiling Corollary -/

/-- Algebraic simplification of the second-moment excess for pairwise orthogonal equal-norm
signals: `(1/N²) ∑_{i,j} exp ⟪μ_i, μ_j⟫ - 1 = (exp(ρ²) - 1) / N`. -/
theorem double_sum_exp_inner_orth {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (ρ : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0)
    (hnorm : ∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2) :
    ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫) - 1 =
      (Real.exp (ρ ^ 2) - 1) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinner (i : Fin N) :
      ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫ = Real.exp (ρ ^ 2) + ((N : ℝ) - 1) := by
    have hsplit : ∑ j : Fin N, Real.exp ⟪μ i, μ j⟫ =
        Real.exp ⟪μ i, μ i⟫ + ∑ j ∈ Finset.univ.erase i, Real.exp ⟪μ i, μ j⟫ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit, real_inner_self_eq_norm_sq, hnorm i]
    have hoff : ∑ j ∈ Finset.univ.erase i, Real.exp ⟪μ i, μ j⟫ = (N : ℝ) - 1 := by
      have hterm : ∀ j ∈ Finset.univ.erase i, Real.exp ⟪μ i, μ j⟫ = 1 := fun j hj => by
        rw [horth i j (Finset.ne_of_mem_erase hj).symm, Real.exp_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hoff]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- **Target A3a (TV bound for orthogonal equal-norm signals):** -/
theorem statTvDist_gaussianMixture_orth_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (ρ : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0)
    (hnorm : ∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2) :
    statTvDist (gaussianMixture μ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Real.exp (ρ ^ 2) - 1) / (N : ℝ)) := by
  simpa only [double_sum_exp_inner_orth hN μ ρ horth hnorm] using
    statTvDist_gaussianMixture_le hN μ

/-- **Target A3a (test bound for orthogonal equal-norm signals):** -/
theorem abs_integral_test_gaussianMixture_orth_sub_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (ρ : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0)
    (hnorm : ∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ x, φ x ∂(gaussianMixture μ) -
        ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))| ≤
      (1 / 2 : ℝ) * Real.sqrt ((Real.exp (ρ ^ 2) - 1) / (N : ℝ)) := by
  simpa only [double_sum_exp_inner_orth hN μ ρ horth hnorm] using
    abs_integral_test_gaussianMixture_sub_le hN μ hφ

/-- **Target A3b (Statistical depth ceiling):**
Any randomized test `φ : X → [0, 1]` of level `α` under `P₀` and power `≥ 1 - β` against the
uniform mixture of `N` pairwise orthogonal signals of squared norm `ρ²` (with `0 ≤ 1 - α - β`)
requires `ρ² ≥ log (1 + 4 N (1 - α - β)²)`. -/
theorem statistical_depth_ceiling {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (ρ α β : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0)
    (hnorm : ∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    (hlevel : ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤ α)
    (hpower : 1 - β ≤ ∫ x, φ x ∂(gaussianMixture μ))
    (hmargin : 0 ≤ 1 - α - β) :
    Real.log (1 + 4 * (N : ℝ) * (1 - α - β) ^ 2) ≤ ρ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hbound := abs_integral_test_gaussianMixture_orth_sub_le hN μ ρ horth hnorm hφ
  have hdiff : 1 - α - β ≤ (1 / 2 : ℝ) * Real.sqrt ((Real.exp (ρ ^ 2) - 1) / (N : ℝ)) :=
    calc 1 - α - β
        ≤ ∫ x, φ x ∂(gaussianMixture μ) -
            ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by linarith
      _ ≤ |∫ x, φ x ∂(gaussianMixture μ) -
            ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))| := le_abs_self _
      _ ≤ (1 / 2 : ℝ) * Real.sqrt ((Real.exp (ρ ^ 2) - 1) / (N : ℝ)) := hbound
  have hexp_ge : 1 ≤ Real.exp (ρ ^ 2) := Real.one_le_exp (sq_nonneg ρ)
  have hrad_nonneg : 0 ≤ (Real.exp (ρ ^ 2) - 1) / (N : ℝ) :=
    div_nonneg (sub_nonneg.2 hexp_ge) hNpos.le
  have hsq : (1 - α - β) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.sqrt ((Real.exp (ρ ^ 2) - 1) / (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hmargin hdiff 2
  rw [mul_pow, Real.sq_sqrt hrad_nonneg] at hsq
  have hmul : 4 * (N : ℝ) * (1 - α - β) ^ 2 ≤ Real.exp (ρ ^ 2) - 1 := by
    have h4 : 4 * (1 - α - β) ^ 2 ≤ (Real.exp (ρ ^ 2) - 1) / (N : ℝ) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hNpos.le
    rw [mul_div_cancel₀ _ hNpos.ne'] at h5
    linarith
  have hpos : 0 < 1 + 4 * (N : ℝ) * (1 - α - β) ^ 2 := by positivity
  calc Real.log (1 + 4 * (N : ℝ) * (1 - α - β) ^ 2)
      ≤ Real.log (Real.exp (ρ ^ 2)) := Real.log_le_log hpos (by linarith)
    _ = ρ ^ 2 := Real.log_exp (ρ ^ 2)

/-- Binary experiment packaging `H₀ = stdGaussian` (`false`) vs `H₁ = gaussianMixture μ` (`true`)
for direct use with TauCeti's `HasTestLevel` and `testPower`. -/
def gaussianDetectionExperiment {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) : Bool → Measure (EuclideanSpace ℝ ι)
  | false => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  | true => gaussianMixture μ

/-- **Target A3b in TauCeti's experiment framework (`HasTestLevel`, `testPower`).** -/
theorem statistical_depth_ceiling_hasTestLevel {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (ρ α β : ℝ)
    (horth : ∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0)
    (hnorm : ∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2)
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hlevel : TauCeti.HasTestLevel (gaussianDetectionExperiment μ) {false} α φ)
    (hpower : 1 - β ≤ TauCeti.testPower (gaussianDetectionExperiment μ) φ true)
    (hmargin : 0 ≤ 1 - α - β) :
    Real.log (1 + 4 * (N : ℝ) * (1 - α - β) ^ 2) ≤ ρ ^ 2 :=
  statistical_depth_ceiling hN μ ρ α β horth hnorm hlevel.1
    (by simpa [gaussianDetectionExperiment, TauCeti.testPower_def] using hlevel.2 false rfl)
    (by simpa [gaussianDetectionExperiment, TauCeti.testPower_def] using hpower)
    hmargin

/-- **Non-vacuity witness:** For every `N : ℕ` and `ρ : ℝ`, there exist `N` pairwise orthogonal
signals in `EuclideanSpace ℝ (Fin N)` of common squared norm `ρ²`. -/
theorem exists_orth_equal_norm_signals (N : ℕ) (ρ : ℝ) :
    ∃ μ : Fin N → EuclideanSpace ℝ (Fin N),
      (∀ i j : Fin N, i ≠ j → ⟪μ i, μ j⟫ = 0) ∧
      (∀ i : Fin N, ‖μ i‖ ^ 2 = ρ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  refine ⟨fun i => ρ • b i, ?_, ?_⟩
  · intro i j hij
    rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal i j]
    simp [hij]
  · intro i
    rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, sq_abs]

end GWCeiling
