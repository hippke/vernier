-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.FStatCeiling

/-!
# Truncated Second-Moment Depth Ceiling 

This file formalizes the sharp truncated second-moment impossibility bounds for the directed
continuous gravitational-wave search model:

1. **General truncated second-moment engine** (`P = f · P₀`, sub-density `0 ≤ g ≤ f` in `L²(P₀)`):
 - `abs_integral_test_sub_le_truncated_tv` and `statTvDist_withDensity_le_truncated`:
 `statTvDist P P₀ ≤ p / 2 + (1 / 2) * √(p² + V)` (and `≤ p + (1 / 2) * √V`),
 where `p = 1 - E₀[g]` and `V = Var₀(g)`.
 - `integral_test_le_truncated_cov`: for any test `φ` of size `E₀[φ] ≤ α ≤ 1 / 2`,
 `E_P[φ] ≤ p + α (1 - p) + √(α (1 - α)) √V`.
 At `α = 0.01`, `√(α (1 - α)) ≈ 0.0995` improves the Cauchy–Schwarz constant by `5×` over TV.
2. **Independent-cell mixture tensorization** (per-cell weight `0 ≤ w ≤ Λ` and global-event
 truncation `E = {Y | ∀ i, Y i ∈ A}`):
 - Exact `1 / N` variance reduction `variance_indepCellAvg`,
 - `statTvDist_indepCellMixture_le_truncated`, `integral_test_indepCellMixture_le_truncated_cov`,
 - `statTvDist_indepCellMixture_le_global_event`.
3. **Independent-cell `χ²_4` F-statistic model** (`fStatNull1`, `fStatMixture1`):
 - Hard-threshold truncation `chiSq4HardWeight lam t` (`Y_i ≤ t`),
 - Variationally optimal capped (Winsorized) truncation `chiSq4CapWeight lam τ` (`min(Λ, τ)`),
 with exact tail-probability and truncated second-moment identities.
4. **Population-averaged directed CW model** (`inclFactor c = ((1+c²)²/4 + c²)/0.8`):
 - Exact `∫ c in (0, 1], inclFactor c = 1`,
 - Impossibility certificates `fStat1_population_impossibility` and
 `fStat1_population_impossibility_lintegral`.
5. **Stretch (correlated real field)**:
 - `statTvDist_gaussianMixture_truncated_le` and
 `integral_test_gaussianMixture_truncated_cov_le`, extending `GWCeiling.SecondMoment` A2 to
 arbitrarily correlated Gaussian templates with per-template truncation events `A i`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace GWCeiling

/-! ### Part 1: General Truncated Second-Moment Engine -/

/-- Elementary Cauchy–Schwarz inequality for `L²(P₀)` functions, proved without `Lp` overhead. -/
theorem cauchy_schwarz_integral {X : Type*} [MeasurableSpace X] {P₀ : Measure X}
    {u v : X → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu2 : Integrable (fun x => u x ^ 2) P₀) (hv2 : Integrable (fun x => v x ^ 2) P₀) :
    (∫ x, u x * v x ∂P₀) ^ 2 ≤ (∫ x, u x ^ 2 ∂P₀) * (∫ x, v x ^ 2 ∂P₀) := by
  have huv : Integrable (fun x => u x * v x) P₀ := by
    refine ((hu2.add hv2).const_mul (1 / 2 : ℝ)).mono' (hu_meas.mul hv_meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have h1 : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    linarith
  set A : ℝ := ∫ x, u x ^ 2 ∂P₀
  set B : ℝ := ∫ x, u x * v x ∂P₀
  set C : ℝ := ∫ x, v x ^ 2 ∂P₀
  have hA_nonneg : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * u x - v x) ^ 2 ∂P₀ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * u x - v x) ^ 2) =
        fun x => (t ^ 2 * u x ^ 2 - (2 * t) * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x => t ^ 2 * u x ^ 2) P₀ := hu2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => (2 * t) * (u x * v x)) P₀ := huv.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * u x ^ 2 - (2 * t) * (u x * v x)) P₀ := h1.sub h2
    rw [hexp, integral_add h12 hv2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hA : A = 0
  · have hB : B = 0 := by
      by_contra hB0
      have h := hquad ((C + 1) / (2 * B))
      rw [hA, mul_zero, zero_sub] at h
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB0]
      linarith
    rw [hA, hB]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    have h := hquad (B / A)
    have hmul := mul_nonneg h hA_pos.le
    have hid : ((B / A) ^ 2 * A - 2 * (B / A) * B + C) * A = A * C - B ^ 2 := by
      field_simp [hA]
      ring
    rw [hid] at hmul
    linarith

/-- Variance of an `L²(P₀)` random variable on a probability space is nonnegative. -/
theorem variance_integral_nonneg {X : Type*} [MeasurableSpace X]
    {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_sq : Integrable (fun x => g x ^ 2) P₀) :
    0 ≤ (∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2 := by
  have hg_intble := integrable_of_integrable_sq hg_meas hg_sq
  have h := sq_integral_le_integral_sq hg_intble hg_sq
  linarith

/-- **Theorem T1 (test-advantage form):** General truncated second-moment bound for any randomized
test `φ : X → [0, 1]` and any measurable sub-density `0 ≤ g ≤ f` with `g ∈ L²(P₀)`. -/
theorem abs_integral_test_sub_le_truncated_tv
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (_hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    |∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) - ∫ x, φ x ∂P₀| ≤
      (1 - ∫ x, g x ∂P₀) / 2 +
        (1 / 2 : ℝ) * Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 +
          ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) := by
  have hg_intble : Integrable g P₀ := integrable_of_integrable_sq hg_meas hg_sq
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
  have hfg_intble : Integrable (fun x => f x - g x) P₀ := hf_intble.sub hg_intble
  have hg1_intble : Integrable (fun x => g x - 1) P₀ := hg_intble.sub (integrable_const 1)
  have htri : ∫ x, |f x - 1| ∂P₀ ≤ (∫ x, (f x - g x) ∂P₀) + ∫ x, |g x - 1| ∂P₀ := by
    calc ∫ x, |f x - 1| ∂P₀
        ≤ ∫ x, ((f x - g x) + |g x - 1|) ∂P₀ := by
          refine integral_mono hf_sub_intble.abs (hfg_intble.add hg1_intble.abs) fun x => ?_
          have h1 : f x - 1 = (f x - g x) + (g x - 1) := by ring
          rw [h1]
          calc |(f x - g x) + (g x - 1)|
              ≤ |f x - g x| + |g x - 1| := abs_add_le _ _
            _ = (f x - g x) + |g x - 1| := by rw [abs_of_nonneg (sub_nonneg.2 (hg_le x))]
      _ = (∫ x, (f x - g x) ∂P₀) + ∫ x, |g x - 1| ∂P₀ :=
          integral_add hfg_intble hg1_intble.abs
  have hfg_eval : ∫ x, (f x - g x) ∂P₀ = 1 - ∫ x, g x ∂P₀ := by
    rw [integral_sub hf_intble hg_intble, hf_int]
  have hsub2 : Integrable (fun x => g x ^ 2 - 2 * g x) P₀ :=
    hg_sq.sub (hg_intble.const_mul 2)
  have hsq_sub_intble : Integrable (fun x => |g x - 1| ^ 2) P₀ := by
    have heq : (fun x => |g x - 1| ^ 2) = fun x => g x ^ 2 - 2 * g x + 1 := by
      ext x; rw [sq_abs]; ring
    rw [heq]
    exact hsub2.add (integrable_const 1)
  have hsq_eval : ∫ x, |g x - 1| ^ 2 ∂P₀ =
      (1 - ∫ x, g x ∂P₀) ^ 2 + ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2) := by
    have heq : (fun x => |g x - 1| ^ 2) = fun x => g x ^ 2 - 2 * g x + 1 := by
      ext x; rw [sq_abs]; ring
    rw [heq, integral_add hsub2 (integrable_const 1),
      integral_sub hg_sq (hg_intble.const_mul 2), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hCS : ∫ x, |g x - 1| ∂P₀ ≤
      Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 + ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) := by
    have hsq := sq_integral_le_integral_sq hg1_intble.abs hsq_sub_intble
    rw [hsq_eval] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  rw [hdiff]
  calc |∫ x, (φ x - 1 / 2) * (f x - 1) ∂P₀|
      ≤ (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂P₀ := hL1
    _ ≤ (1 / 2 : ℝ) * ((1 - ∫ x, g x ∂P₀) +
          Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 + ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2))) := by
        linarith [htri, hCS, hfg_eval]
    _ = (1 - ∫ x, g x ∂P₀) / 2 +
          (1 / 2 : ℝ) * Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 +
            ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) := by ring

/-- **Theorem T1 (statistical TV form):**
`statTvDist (f · P₀) P₀ ≤ p / 2 + (1 / 2) √(p² + Var₀(g))` where `p = 1 - E₀[g]`. -/
theorem statTvDist_withDensity_le_truncated
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀) :
    statTvDist (P₀.withDensity fun x => ENNReal.ofReal (f x)) P₀ ≤
      (1 - ∫ x, g x ∂P₀) / 2 +
        (1 / 2 : ℝ) * Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 +
          ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) := by
  have : IsProbabilityMeasure (P₀.withDensity fun x => ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_intble hf_int
  set P := P₀.withDensity fun x => ENNReal.ofReal (f x)
  set B : ℝ := (1 - ∫ x, g x ∂P₀) / 2 +
    (1 / 2 : ℝ) * Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 +
      ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2))
  have hp_nonneg : 0 ≤ 1 - ∫ x, g x ∂P₀ := by
    have hle : ∫ x, g x ∂P₀ ≤ ∫ x, f x ∂P₀ :=
      integral_mono (integrable_of_integrable_sq hg_meas hg_sq) hf_intble hg_le
    linarith
  have hB_nonneg : 0 ≤ B := add_nonneg (by linarith) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hmass : P univ = P₀ univ := by simp
  have hetv : etvDist P P₀ ≤ 2 * ENNReal.ofReal B := by
    refine (MeasureTheory.etvDist_le_two_mul_iff hmass).2 fun A hA => ?_
    have htest := abs_integral_test_sub_le_truncated_tv hf_meas hf_nonneg hf_intble hf_int
      hg_meas hg_nonneg hg_le hg_sq (TauCeti.isStatisticalTest_indicator_one_iff.2 hA)
    rw [integral_indicator_one hA, integral_indicator_one hA] at htest
    have hsub : P.real A ≤ P₀.real A + B := by
      have hle := (abs_le.1 htest).2
      dsimp only [P, B] at *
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

/-- Classical additive corollary of Theorem T1:
`statTvDist (f · P₀) P₀ ≤ (1 - E₀[g]) + (1 / 2) √(Var₀(g))`. -/
theorem statTvDist_withDensity_le_truncated_add
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀) :
    statTvDist (P₀.withDensity fun x => ENNReal.ofReal (f x)) P₀ ≤
      (1 - ∫ x, g x ∂P₀) +
        (1 / 2 : ℝ) * Real.sqrt ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2) := by
  have h := statTvDist_withDensity_le_truncated hf_meas hf_nonneg hf_intble hf_int
    hg_meas hg_nonneg hg_le hg_sq
  have hp_nonneg : 0 ≤ 1 - ∫ x, g x ∂P₀ := by
    have hle : ∫ x, g x ∂P₀ ≤ ∫ x, f x ∂P₀ :=
      integral_mono (integrable_of_integrable_sq hg_meas hg_sq) hf_intble hg_le
    linarith
  have hV_nonneg : 0 ≤ (∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2 :=
    variance_integral_nonneg hg_meas hg_sq
  have hsqrt : Real.sqrt ((1 - ∫ x, g x ∂P₀) ^ 2 + ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) ≤
      (1 - ∫ x, g x ∂P₀) + Real.sqrt ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hV_nonneg, Real.sqrt_nonneg ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)]
  linarith

/-- **Theorem T2 (Sharp level-`α` Cauchy–Schwarz / covariance power bound):**
For any randomized test `φ : X → [0, 1]` of size `E₀[φ] ≤ α ≤ 1 / 2` and any measurable
sub-density `0 ≤ g ≤ f` in `L²(P₀)`,
`E_P[φ] ≤ (1 - E₀[g]) + α E₀[g] + √(α (1 - α)) √(Var₀(g))`. -/
theorem integral_test_le_truncated_cov
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂P₀ ≤ α) :
    ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - ∫ x, g x ∂P₀) + α * (∫ x, g x ∂P₀) +
        Real.sqrt (α * (1 - α)) *
          Real.sqrt ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2) := by
  have hg_intble : Integrable g P₀ := integrable_of_integrable_sq hg_meas hg_sq
  have hφ_intble : Integrable φ P₀ := hφ.integrable P₀
  set α₀ : ℝ := ∫ x, φ x ∂P₀
  set μg : ℝ := ∫ x, g x ∂P₀
  set V : ℝ := (∫ x, g x ^ 2 ∂P₀) - μg ^ 2
  have hα₀_nonneg : 0 ≤ α₀ := integral_nonneg hφ.nonneg
  have hμg_nonneg : 0 ≤ μg := integral_nonneg hg_nonneg
  have hV_nonneg : 0 ≤ V := variance_integral_nonneg hg_meas hg_sq
  rw [integral_withDensity_ofReal_mul hf_meas hf_nonneg φ]
  -- Split f * φ = (f - g) * φ + g * φ
  have hfg_intble : Integrable (fun x => f x - g x) P₀ := hf_intble.sub hg_intble
  have hterm1_intble : Integrable (fun x => (f x - g x) * φ x) P₀ := by
    simpa only [mul_comm] using hφ.integrable_mul hfg_intble
  have hterm2_intble : Integrable (fun x => g x * φ x) P₀ := by
    simpa only [mul_comm] using hφ.integrable_mul hg_intble
  have hsplit : ∫ x, f x * φ x ∂P₀ =
      (∫ x, (f x - g x) * φ x ∂P₀) + ∫ x, g x * φ x ∂P₀ := by
    rw [← integral_add hterm1_intble hterm2_intble]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have hbound1 : ∫ x, (f x - g x) * φ x ∂P₀ ≤ 1 - μg := by
    calc ∫ x, (f x - g x) * φ x ∂P₀
        ≤ ∫ x, (f x - g x) ∂P₀ := by
          refine integral_mono hterm1_intble hfg_intble fun x => ?_
          have h1 : 0 ≤ f x - g x := sub_nonneg.2 (hg_le x)
          nlinarith [hφ.le_one x]
      _ = 1 - μg := by rw [integral_sub hf_intble hg_intble, hf_int]
  -- Rewrite ∫ g * φ = α₀ * μg + ∫ (φ - α₀) * (g - μg)
  have hcov_eq : ∫ x, g x * φ x ∂P₀ - α₀ * μg = ∫ x, (φ x - α₀) * (g x - μg) ∂P₀ := by
    have h1 : Integrable (fun x => φ x * g x) P₀ := hφ.integrable_mul hg_intble
    have h2 : Integrable (fun x => φ x * μg) P₀ := hφ_intble.mul_const μg
    have h3 : Integrable (fun x => α₀ * g x) P₀ := hg_intble.const_mul α₀
    have h4 : Integrable (fun x => α₀ * μg) P₀ := integrable_const _
    have h12 : Integrable (fun x => φ x * g x - φ x * μg) P₀ := h1.sub h2
    have h123 : Integrable (fun x => φ x * g x - φ x * μg - α₀ * g x) P₀ := h12.sub h3
    have hexp : (fun x => (φ x - α₀) * (g x - μg)) =
        fun x => ((φ x * g x - φ x * μg) - α₀ * g x) + α₀ * μg := by
      ext x; ring
    rw [hexp, integral_add h123 h4, integral_sub h12 h3,
      integral_sub h1 h2, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcomm : ∫ x, φ x * g x ∂P₀ = ∫ x, g x * φ x ∂P₀ :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hcomm]
    dsimp only [α₀, μg]
    ring
  -- Integrability of (φ - α₀)² and (g - μg)²
  have hφ_sq : Integrable (fun x => φ x ^ 2) P₀ := by
    refine hφ_intble.mono' (hφ.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hφ.nonneg x, hφ.le_one x]
  have hφ_sub_lin : Integrable (fun x => φ x ^ 2 - (2 * α₀) * φ x) P₀ :=
    hφ_sq.sub (hφ_intble.const_mul (2 * α₀))
  have hg_sub_lin : Integrable (fun x => g x ^ 2 - (2 * μg) * g x) P₀ :=
    hg_sq.sub (hg_intble.const_mul (2 * μg))
  have hu2 : Integrable (fun x => (φ x - α₀) ^ 2) P₀ := by
    have hexp : (fun x => (φ x - α₀) ^ 2) = fun x => (φ x ^ 2 - (2 * α₀) * φ x) + α₀ ^ 2 := by
      ext x; ring
    rw [hexp]
    exact hφ_sub_lin.add (integrable_const _)
  have hv2 : Integrable (fun x => (g x - μg) ^ 2) P₀ := by
    have hexp : (fun x => (g x - μg) ^ 2) = fun x => (g x ^ 2 - (2 * μg) * g x) + μg ^ 2 := by
      ext x; ring
    rw [hexp]
    exact hg_sub_lin.add (integrable_const _)
  -- Variance bounds: Var(φ) ≤ α₀(1 - α₀), Var(g) = V
  have hvar_φ : ∫ x, (φ x - α₀) ^ 2 ∂P₀ ≤ α₀ * (1 - α₀) := by
    have hexp : (fun x => (φ x - α₀) ^ 2) = fun x => (φ x ^ 2 - (2 * α₀) * φ x) + α₀ ^ 2 := by
      ext x; ring
    rw [hexp, integral_add hφ_sub_lin (integrable_const _),
      integral_sub hφ_sq (hφ_intble.const_mul (2 * α₀)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hφ2_le : ∫ x, φ x ^ 2 ∂P₀ ≤ α₀ := by
      refine integral_mono hφ_sq hφ_intble fun x => ?_
      nlinarith [hφ.nonneg x, hφ.le_one x]
    dsimp only [α₀] at hφ2_le ⊢
    nlinarith
  have hvar_g : ∫ x, (g x - μg) ^ 2 ∂P₀ = V := by
    have hexp : (fun x => (g x - μg) ^ 2) = fun x => (g x ^ 2 - (2 * μg) * g x) + μg ^ 2 := by
      ext x; ring
    rw [hexp, integral_add hg_sub_lin (integrable_const _),
      integral_sub hg_sq (hg_intble.const_mul (2 * μg)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    dsimp only [μg, V]
    ring
  have hu_meas : Measurable fun x => φ x - α₀ := hφ.measurable.sub measurable_const
  have hv_meas : Measurable fun x => g x - μg := hg_meas.sub measurable_const
  have hCS := cauchy_schwarz_integral hu_meas hv_meas hu2 hv2
  rw [hvar_g] at hCS
  have hCS_le : (∫ x, (φ x - α₀) * (g x - μg) ∂P₀) ^ 2 ≤ α₀ * (1 - α₀) * V :=
    hCS.trans (mul_le_mul_of_nonneg_right hvar_φ hV_nonneg)
  have hα_mono : α₀ * (1 - α₀) ≤ α * (1 - α) := by nlinarith
  have hCS_α : (∫ x, (φ x - α₀) * (g x - μg) ∂P₀) ^ 2 ≤ α * (1 - α) * V :=
    hCS_le.trans (mul_le_mul_of_nonneg_right hα_mono hV_nonneg)
  have hcov_bd : ∫ x, (φ x - α₀) * (g x - μg) ∂P₀ ≤
      Real.sqrt (α * (1 - α)) * Real.sqrt V := by
    rw [← Real.sqrt_mul (by nlinarith)]
    exact Real.le_sqrt_of_sq_le hCS_α
  have hαμ : α₀ * μg ≤ α * μg := mul_le_mul_of_nonneg_right hlevel hμg_nonneg
  linarith

/-- Clamped (`min 1`) form of Theorem T2, since every randomized test satisfies `E_P[φ] ≤ 1`. -/
theorem integral_test_le_truncated_cov_min
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂P₀ ≤ α) :
    ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) ≤
      min 1 ((1 - ∫ x, g x ∂P₀) + α * (∫ x, g x ∂P₀) +
        Real.sqrt (α * (1 - α)) *
          Real.sqrt ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2)) := by
  have : IsProbabilityMeasure (P₀.withDensity fun x => ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_withDensity_ofReal hf_nonneg hf_intble hf_int
  refine le_min ?_ (integral_test_le_truncated_cov hf_meas hf_nonneg hf_intble hf_int
    hg_meas hg_nonneg hg_le hg_sq hφ hα_nonneg hα_le hlevel)
  calc ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x))
      ≤ ∫ _, (1 : ℝ) ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) :=
        integral_mono (hφ.integrable _) (integrable_const 1) hφ.le_one
    _ = 1 := by simp

/-! ### Part 2: Independent-Cell Mixture Tensorization -/

/-- Null product law on `N` independent cells with marginal `Q₀`. -/
def indepCellNull {Y : Type*} [MeasurableSpace Y] (N : ℕ) (Q₀ : Measure Y) :
    Measure (Fin N → Y) :=
  Measure.pi fun _ : Fin N => Q₀

/-- Law with signal planted at cell `i₀` (density `Λ` against `Q₀`), others null `Q₀`. -/
def indepCellPlanted {Y : Type*} [MeasurableSpace Y] (N : ℕ) (Q₀ : Measure Y)
    (Λ : Y → ℝ) (i₀ : Fin N) : Measure (Fin N → Y) :=
  Measure.pi fun i : Fin N =>
    if i = i₀ then Q₀.withDensity (fun y => ENNReal.ofReal (Λ y)) else Q₀

/-- Uniform mixture over the planted cell `i₀ ∈ Fin N`. -/
def indepCellMixture {Y : Type*} [MeasurableSpace Y] (N : ℕ) (Q₀ : Measure Y)
    (Λ : Y → ℝ) : Measure (Fin N → Y) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i₀ : Fin N, indepCellPlanted N Q₀ Λ i₀

/-- Average likelihood ratio `(1 / N) ∑_{i : Fin N} w (x i)` on `N` cells. -/
def indepCellAvg {Y : Type*} (N : ℕ) (w : Y → ℝ) (x : Fin N → Y) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, w (x i)

instance isProbabilityMeasure_indepCellNull {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀] :
    IsProbabilityMeasure (indepCellNull N Q₀) := by
  unfold indepCellNull; infer_instance

theorem indepCellAvg_nonneg {Y : Type*} (N : ℕ) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (x : Fin N → Y) : 0 ≤ indepCellAvg N w x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => hw _)

theorem indepCellAvg_mono {Y : Type*} (N : ℕ) {w Λ : Y → ℝ} (hle : ∀ y, w y ≤ Λ y)
    (x : Fin N → Y) : indepCellAvg N w x ≤ indepCellAvg N Λ x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hle _)
    (inv_nonneg.2 (Nat.cast_nonneg N))

@[fun_prop]
theorem measurable_indepCellAvg {Y : Type*} [MeasurableSpace Y] (N : ℕ)
    {w : Y → ℝ} (hw : Measurable w) : Measurable (indepCellAvg N w) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hw.comp (measurable_pi_apply i))

theorem indepCellPlanted_eq_withDensity {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1) (i₀ : Fin N) :
    indepCellPlanted N Q₀ Λ i₀ =
      (indepCellNull N Q₀).withDensity fun x => ENNReal.ofReal (Λ (x i₀)) := by
  have : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (Λ y)) :=
    isProbabilityMeasure_withDensity_ofReal hΛ_nonneg hΛ_intble hΛ_int
  have hfam : (fun i : Fin N =>
      if i = i₀ then Q₀.withDensity (fun y => ENNReal.ofReal (Λ y)) else Q₀) =
      fun i : Fin N => Q₀.withDensity fun y => if i = i₀ then ENNReal.ofReal (Λ y) else 1 := by
    funext i
    split_ifs <;> simp
  have : ∀ i : Fin N, SigmaFinite (Q₀.withDensity fun y =>
      if i = i₀ then ENNReal.ofReal (Λ y) else 1) := fun i => by
    have := congrFun hfam i
    rw [← this]
    split_ifs <;> infer_instance
  rw [indepCellPlanted, indepCellNull, hfam,
    TauCeti.pi_withDensity (fun _ : Fin N => Q₀) fun i => by
      split_ifs
      · exact hΛ_meas.ennreal_ofReal
      · exact measurable_const]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Finset.prod_ite_eq' Finset.univ i₀]
  simp

theorem indepCellMixture_eq_withDensity {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1) :
    indepCellMixture N Q₀ Λ =
      (indepCellNull N Q₀).withDensity fun x => ENNReal.ofReal (indepCellAvg N Λ x) := by
  rw [indepCellMixture]
  simp_rw [indepCellPlanted_eq_withDensity N Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
  have hmeas_term (i : Fin N) : Measurable fun x : Fin N → Y => ENNReal.ofReal (Λ (x i)) :=
    (hΛ_meas.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [sum_withDensity (indepCellNull N Q₀) Finset.univ
      (fun i x => ENNReal.ofReal (Λ (x i))) (fun i _ => hmeas_term i),
    ← withDensity_smul _ (Finset.measurable_sum Finset.univ fun i _ => hmeas_term i)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, indepCellAvg]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => hΛ_nonneg (x i)]

private theorem integrable_eval_indepCell {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_intble : Integrable w Q₀) (i : Fin N) :
    Integrable (fun x : Fin N → Y => w (x i)) (indepCellNull N Q₀) := by
  have hmp := measurePreserving_eval (fun _ : Fin N => Q₀) i
  have hmap : (indepCellNull N Q₀).map (fun x : Fin N → Y => x i) = Q₀ := hmp.map_eq
  rw [← hmap] at hw_intble
  exact (integrable_map_measure hw_intble.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hw_intble

private theorem integral_eval_indepCell {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (i : Fin N) :
    ∫ x, w (x i) ∂(indepCellNull N Q₀) = ∫ y, w y ∂Q₀ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => Q₀) i
  have hmap : (indepCellNull N Q₀).map (fun x : Fin N → Y => x i) = Q₀ := hmp.map_eq
  conv_rhs => rw [← hmap]
  rw [integral_map (measurable_pi_apply i).aemeasurable hw_meas.aestronglyMeasurable]

theorem integrable_indepCellAvg {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_intble : Integrable w Q₀) :
    Integrable (indepCellAvg N w) (indepCellNull N Q₀) :=
  (integrable_finsetSum Finset.univ fun i _ => integrable_eval_indepCell N Q₀ hw_intble i).const_mul _

theorem integral_indepCellAvg {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_intble : Integrable w Q₀) :
    ∫ x, indepCellAvg N w x ∂(indepCellNull N Q₀) = ∫ y, w y ∂Q₀ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [indepCellAvg, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_eval_indepCell N Q₀ hw_intble i]
  simp_rw [integral_eval_indepCell N Q₀ hw_meas]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN0, one_mul]

private theorem lintegral_eval_mul_indepCell {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) (i j : Fin N) :
    ∫⁻ x, ENNReal.ofReal (w (x i) * w (x j)) ∂(indepCellNull N Q₀) =
      if i = j then ENNReal.ofReal (∫ y, w y ^ 2 ∂Q₀)
      else ENNReal.ofReal ((∫ y, w y ∂Q₀) ^ 2) := by
  have hw_intble : Integrable w Q₀ := integrable_of_integrable_sq hw_meas hw_sq
  have hmean : ∫⁻ y, ENNReal.ofReal (w y) ∂Q₀ = ENNReal.ofReal (∫ y, w y ∂Q₀) :=
    (ofReal_integral_eq_lintegral_ofReal hw_intble (ae_of_all _ hw_nonneg)).symm
  have hsq : ∫⁻ y, ENNReal.ofReal (w y ^ 2) ∂Q₀ = ENNReal.ofReal (∫ y, w y ^ 2 ∂Q₀) :=
    (ofReal_integral_eq_lintegral_ofReal hw_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hmp := measurePreserving_eval (fun _ : Fin N => Q₀) i
    have hcomp : ∫⁻ x, ENNReal.ofReal (w (x i) * w (x i)) ∂(indepCellNull N Q₀) =
        ∫⁻ y, ENNReal.ofReal (w y ^ 2) ∂Q₀ := by
      have h := hmp.lintegral_comp (f := fun y => ENNReal.ofReal (w y ^ 2))
        (hw_meas.pow_const 2).ennreal_ofReal
      rw [indepCellNull]
      simpa only [Function.comp_def, sq] using h
    rw [hcomp, hsq]
  · rw [ite_eq_right hij]
    let g : Fin N → Y → ℝ≥0∞ := fun k y =>
      if k = i then ENNReal.ofReal (w y)
      else if k = j then ENNReal.ofReal (w y)
      else 1
    have hprod : (fun x : Fin N → Y => ENNReal.ofReal (w (x i) * w (x j))) =
        fun x => ∏ k : Fin N, g k (x k) := by
      ext x
      rw [ENNReal.ofReal_mul (hw_nonneg _),
        ← Finset.mul_prod_erase Finset.univ (fun k => g k (x k)) (Finset.mem_univ i)]
      have hgi : g i (x i) = ENNReal.ofReal (w (x i)) := by simp [g]
      rw [hgi]
      congr 1
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (x k)) hj_mem]
      have hgj : g j (x j) = ENNReal.ofReal (w (x j)) := by simp [g, Ne.symm hij]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [g, hki, hkj]
      rw [hgj, hrest, mul_one]
    have hg_meas (k : Fin N) : Measurable (g k) := by
      dsimp only [g]
      split_ifs
      · exact hw_meas.ennreal_ofReal
      · exact hw_meas.ennreal_ofReal
      · exact measurable_const
    rw [indepCellNull, hprod, TauCeti.lintegral_fintype_prod_eq_prod _ hg_meas]
    have hprod_eval : (∏ k : Fin N, ∫⁻ y, g k y ∂Q₀) =
        ENNReal.ofReal (∫ y, w y ∂Q₀) * ENNReal.ofReal (∫ y, w y ∂Q₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hti : ∫⁻ y, g i y ∂Q₀ = ENNReal.ofReal (∫ y, w y ∂Q₀) := by simp [g, hmean]
      rw [hti]
      congr 1
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have htj : ∫⁻ y, g j y ∂Q₀ = ENNReal.ofReal (∫ y, w y ∂Q₀) := by
        simp [g, Ne.symm hij, hmean]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∫⁻ y, g k y ∂Q₀ = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [g, hki, hkj]
      rw [htj, hrest, mul_one]
    rw [hprod_eval, ← ENNReal.ofReal_mul (integral_nonneg hw_nonneg), sq]

private theorem integrable_eval_mul_indepCell {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) (i j : Fin N) :
    Integrable (fun x : Fin N → Y => w (x i) * w (x j)) (indepCellNull N Q₀) := by
  have hmeas : Measurable fun x : Fin N → Y => w (x i) * w (x j) :=
    (hw_meas.comp (measurable_pi_apply i)).mul (hw_meas.comp (measurable_pi_apply j))
  refine ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => mul_nonneg (hw_nonneg _) (hw_nonneg _))).2 ?_⟩
  rw [lintegral_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq i j]
  split_ifs <;> exact ENNReal.ofReal_lt_top

private theorem integral_eval_mul_indepCell {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) (i j : Fin N) :
    ∫ x, w (x i) * w (x j) ∂(indepCellNull N Q₀) =
      if i = j then ∫ y, w y ^ 2 ∂Q₀ else (∫ y, w y ∂Q₀) ^ 2 := by
  have hmeas : Measurable fun x : Fin N → Y => w (x i) * w (x j) :=
    (hw_meas.comp (measurable_pi_apply i)).mul (hw_meas.comp (measurable_pi_apply j))
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => mul_nonneg (hw_nonneg _) (hw_nonneg _))
    hmeas.aestronglyMeasurable, lintegral_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq i j]
  split_ifs
  · exact ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)
  · exact ENNReal.toReal_ofReal (sq_nonneg _)

theorem integrable_indepCellAvg_sq {Y : Type*} [MeasurableSpace Y]
    (N : ℕ) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) :
    Integrable (fun x => (indepCellAvg N w x) ^ 2) (indepCellNull N Q₀) := by
  have hexp : (fun x => (indepCellAvg N w x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w (x i) * w (x j) := by
    ext x
    rw [indepCellAvg, mul_pow, inv_pow, sq (∑ i : Fin N, w (x i)), Finset.sum_mul_sum]
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq i j).const_mul _

/-- **Exact `1 / N` variance tensorization** for per-cell truncated averages on `N` independent cells. -/
theorem variance_indepCellAvg {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {w : Y → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) :
    (∫ x, (indepCellAvg N w x) ^ 2 ∂(indepCellNull N Q₀)) -
        (∫ x, indepCellAvg N w x ∂(indepCellNull N Q₀)) ^ 2 =
      ((∫ y, w y ^ 2 ∂Q₀) - (∫ y, w y ∂Q₀) ^ 2) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hw_intble : Integrable w Q₀ := integrable_of_integrable_sq hw_meas hw_sq
  rw [integral_indepCellAvg hN Q₀ hw_meas hw_intble]
  have hexp : (fun x => (indepCellAvg N w x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w (x i) * w (x j) := by
    ext x
    rw [indepCellAvg, mul_pow, inv_pow, sq (∑ i : Fin N, w (x i)), Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        integrable_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq i j]
  have hinner (i : Fin N) :
      ∫ x, (∑ j : Fin N, w (x i) * w (x j)) ∂(indepCellNull N Q₀) =
        (∫ y, w y ^ 2 ∂Q₀) + ((N : ℝ) - 1) * (∫ y, w y ∂Q₀) ^ 2 := by
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq i j]
    simp_rw [integral_eval_mul_indepCell N Q₀ hw_meas hw_nonneg hw_sq]
    rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm, ite_eq_left rfl]
    have hoff : ∑ j ∈ Finset.univ.erase i,
        (if i = j then ∫ y, w y ^ 2 ∂Q₀ else (∫ y, w y ∂Q₀) ^ 2) =
        ((N : ℝ) - 1) * (∫ y, w y ∂Q₀) ^ 2 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (if i = j then ∫ y, w y ^ 2 ∂Q₀ else (∫ y, w y ∂Q₀) ^ 2) = (∫ y, w y ∂Q₀) ^ 2 :=
        fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hoff]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- **Theorem T3 (independent-cell truncated TV bound):**
For any per-cell truncation weight `0 ≤ w ≤ Λ` in `L²(Q₀)`,
`statTvDist P₁ P₀ ≤ (1 - E₀[w]) / 2 + (1 / 2) √((1 - E₀[w])² + Var₀(w) / N)`. -/
theorem statTvDist_indepCellMixture_le_truncated {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ w : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1)
    (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y) (hw_le : ∀ y, w y ≤ Λ y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀) :
    statTvDist (indepCellMixture N Q₀ Λ) (indepCellNull N Q₀) ≤
      (1 - ∫ y, w y ∂Q₀) / 2 +
        (1 / 2 : ℝ) * Real.sqrt ((1 - ∫ y, w y ∂Q₀) ^ 2 +
          ((∫ y, w y ^ 2 ∂Q₀) - (∫ y, w y ∂Q₀) ^ 2) / (N : ℝ)) := by
  have hw_intble : Integrable w Q₀ := integrable_of_integrable_sq hw_meas hw_sq
  rw [indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
  have h := statTvDist_withDensity_le_truncated (measurable_indepCellAvg N hΛ_meas)
    (indepCellAvg_nonneg N hΛ_nonneg) (integrable_indepCellAvg N Q₀ hΛ_intble)
    ((integral_indepCellAvg hN Q₀ hΛ_meas hΛ_intble).trans hΛ_int)
    (measurable_indepCellAvg N hw_meas) (indepCellAvg_nonneg N hw_nonneg)
    (indepCellAvg_mono N hw_le) (integrable_indepCellAvg_sq N Q₀ hw_meas hw_nonneg hw_sq)
  rw [variance_indepCellAvg hN Q₀ hw_meas hw_nonneg hw_sq,
    integral_indepCellAvg hN Q₀ hw_meas hw_intble] at h
  exact h

/-- **Theorem T3 (independent-cell truncated level-`α` covariance power bound):**
Any test `φ` of level `≤ α ≤ 1 / 2` satisfies
`E_{P₁}[φ] ≤ (1 - E₀[w]) + α E₀[w] + √(α (1 - α)) √(Var₀(w) / N)`. -/
theorem integral_test_indepCellMixture_le_truncated_cov {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ w : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1)
    (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y) (hw_le : ∀ y, w y ≤ Λ y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀)
    {φ : (Fin N → Y) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(indepCellNull N Q₀) ≤ α) :
    ∫ x, φ x ∂(indepCellMixture N Q₀ Λ) ≤
      (1 - ∫ y, w y ∂Q₀) + α * (∫ y, w y ∂Q₀) +
        Real.sqrt (α * (1 - α)) *
          Real.sqrt (((∫ y, w y ^ 2 ∂Q₀) - (∫ y, w y ∂Q₀) ^ 2) / (N : ℝ)) := by
  have hw_intble : Integrable w Q₀ := integrable_of_integrable_sq hw_meas hw_sq
  rw [indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
  have h := integral_test_le_truncated_cov (measurable_indepCellAvg N hΛ_meas)
    (indepCellAvg_nonneg N hΛ_nonneg) (integrable_indepCellAvg N Q₀ hΛ_intble)
    ((integral_indepCellAvg hN Q₀ hΛ_meas hΛ_intble).trans hΛ_int)
    (measurable_indepCellAvg N hw_meas) (indepCellAvg_nonneg N hw_nonneg)
    (indepCellAvg_mono N hw_le) (integrable_indepCellAvg_sq N Q₀ hw_meas hw_nonneg hw_sq)
    hφ hα_nonneg hα_le hlevel
  rw [variance_indepCellAvg hN Q₀ hw_meas hw_nonneg hw_sq,
    integral_indepCellAvg hN Q₀ hw_meas hw_intble] at h
  exact h

/-- **Theorem T3g (Global-event truncation `E = {Y | ∀ i, Y i ∈ A}`):**
Restricting the full likelihood ratio `L̄` to the global product event `E = Set.univ.pi (fun _ => A)`
yields `statTvDist P₁ P₀ ≤ P₁(Eᶜ) + (1 / 2) √(Var₀(L̄ · 1_E))`, with exact complement probability
`P₁(Eᶜ) = 1 - Q₁(A) * Q₀(A)^(N - 1)`. -/
theorem statTvDist_indepCellMixture_le_global_event {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1)
    {A : Set Y} (hA : MeasurableSet A)
    (hΛ_sq_A : Integrable (fun y => (A.indicator Λ y) ^ 2) Q₀) :
    let E : Set (Fin N → Y) := Set.univ.pi (fun _ => A)
    statTvDist (indepCellMixture N Q₀ Λ) (indepCellNull N Q₀) ≤
      (indepCellMixture N Q₀ Λ).real Eᶜ +
        (1 / 2 : ℝ) * Real.sqrt
          ((∫ x, (E.indicator (indepCellAvg N Λ) x) ^ 2 ∂(indepCellNull N Q₀)) -
            (∫ x, E.indicator (indepCellAvg N Λ) x ∂(indepCellNull N Q₀)) ^ 2) := by
  intro E
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => hA
  have hL_meas : Measurable (indepCellAvg N Λ) := measurable_indepCellAvg N hΛ_meas
  have hL_nonneg : ∀ x, 0 ≤ indepCellAvg N Λ x := indepCellAvg_nonneg N hΛ_nonneg
  have hL_intble : Integrable (indepCellAvg N Λ) (indepCellNull N Q₀) :=
    integrable_indepCellAvg N Q₀ hΛ_intble
  have hL_int : ∫ x, indepCellAvg N Λ x ∂(indepCellNull N Q₀) = 1 :=
    (integral_indepCellAvg hN Q₀ hΛ_meas hΛ_intble).trans hΛ_int
  have hg_meas : Measurable (E.indicator (indepCellAvg N Λ)) := hL_meas.indicator hE
  have hg_nonneg : ∀ x, 0 ≤ E.indicator (indepCellAvg N Λ) x := fun x => by
    by_cases hx : x ∈ E
    · simp [hx, hL_nonneg x]
    · simp [hx]
  have hg_le : ∀ x, E.indicator (indepCellAvg N Λ) x ≤ indepCellAvg N Λ x := fun x => by
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, hL_nonneg x]
  have hg_sq : Integrable (fun x => (E.indicator (indepCellAvg N Λ) x) ^ 2) (indepCellNull N Q₀) := by
    have hdom := integrable_indepCellAvg_sq N Q₀ (hΛ_meas.indicator hA)
      (fun y => by by_cases hy : y ∈ A <;> simp [hy, hΛ_nonneg y]) hΛ_sq_A
    refine hdom.mono' (hg_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx]
      have heq : indepCellAvg N Λ x = indepCellAvg N (A.indicator Λ) x := by
        simp only [indepCellAvg]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hxi : x i ∈ A := hx i (Set.mem_univ i)
        simp [hxi]
      rw [heq]
    · simp [hx, sq_nonneg]
  have hmain := statTvDist_withDensity_le_truncated_add hL_meas hL_nonneg hL_intble hL_int
    hg_meas hg_nonneg hg_le hg_sq
  rw [← indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int] at hmain
  have : IsProbabilityMeasure (indepCellMixture N Q₀ Λ) := by
    rw [indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
    exact isProbabilityMeasure_withDensity_ofReal hL_nonneg hL_intble hL_int
  have hcompl : 1 - ∫ x, E.indicator (indepCellAvg N Λ) x ∂(indepCellNull N Q₀) =
      (indepCellMixture N Q₀ Λ).real Eᶜ := by
    have hE_eq : ∫ x, E.indicator (indepCellAvg N Λ) x ∂(indepCellNull N Q₀) =
        (indepCellMixture N Q₀ Λ).real E := by
      have h1 : (indepCellMixture N Q₀ Λ).real E =
          ∫ x, E.indicator (1 : (Fin N → Y) → ℝ) x ∂(indepCellMixture N Q₀ Λ) := by
        rw [integral_indicator_one hE]
      rw [h1, indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int,
        integral_withDensity_ofReal_mul hL_meas hL_nonneg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hE_eq, probReal_compl_eq_one_sub hE]
  rw [hcompl] at hmain
  exact hmain

private theorem finset_sum_measure_apply {X α : Type*} [MeasurableSpace X] [DecidableEq α]
    (s : Finset α) (μ : α → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Exact complement probability under `indepCellMixture` for the global event `E = ∀ i, Y i ∈ A`. -/
theorem indepCellMixture_real_global_compl {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1)
    {A : Set Y} (hA : MeasurableSet A) :
    (indepCellMixture N Q₀ Λ).real (Set.univ.pi fun _ : Fin N => A)ᶜ =
      1 - (Q₀.withDensity fun y => ENNReal.ofReal (Λ y)).real A * (Q₀.real A) ^ (N - 1) := by
  have : IsProbabilityMeasure (Q₀.withDensity fun y => ENNReal.ofReal (Λ y)) :=
    isProbabilityMeasure_withDensity_ofReal hΛ_nonneg hΛ_intble hΛ_int
  have : IsProbabilityMeasure (indepCellMixture N Q₀ Λ) := by
    rw [indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
    exact isProbabilityMeasure_withDensity_ofReal (indepCellAvg_nonneg N hΛ_nonneg)
      (integrable_indepCellAvg N Q₀ hΛ_intble)
      ((integral_indepCellAvg hN Q₀ hΛ_meas hΛ_intble).trans hΛ_int)
  have hE : MeasurableSet (Set.univ.pi fun _ : Fin N => A) := MeasurableSet.univ_pi fun _ => hA
  rw [probReal_compl_eq_one_sub hE]
  congr 1
  have hplanted (i₀ : Fin N) :
      (indepCellPlanted N Q₀ Λ i₀) (Set.univ.pi fun _ : Fin N => A) =
        (Q₀.withDensity fun y => ENNReal.ofReal (Λ y)) A * (Q₀ A) ^ (N - 1) := by
    have : ∀ i : Fin N, SigmaFinite
        (if i = i₀ then Q₀.withDensity (fun y => ENNReal.ofReal (Λ y)) else Q₀) := fun i => by
      split_ifs <;> infer_instance
    rw [indepCellPlanted, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    congr 1
    have hrest : ∀ i ∈ Finset.univ.erase i₀,
        (if i = i₀ then Q₀.withDensity (fun y => ENNReal.ofReal (Λ y)) else Q₀) A = Q₀ A :=
      fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hE_meas : (indepCellMixture N Q₀ Λ) (Set.univ.pi fun _ : Fin N => A) =
      (Q₀.withDensity fun y => ENNReal.ofReal (Λ y)) A * (Q₀ A) ^ (N - 1) := by
    rw [indepCellMixture, smul_apply, finset_sum_measure_apply]
    simp only [smul_eq_mul, hplanted, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hN.ne') (ENNReal.natCast_ne_top N),
      one_mul]
  rw [Measure.real, hE_meas, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rfl

/-! ### Part 3: Independent-Cell `χ²_4` F-Statistic Model (Hard & Capped Truncation) -/

/-- Null law on `N` independent `χ²_4(0)` cells (independent single-cell `χ²_4` model). -/
def fStatNull1 (N : ℕ) : Measure (Fin N → ℝ) :=
  indepCellNull N (noncentralChiSquaredMeasure 4 0)

/-- Nonnegative `χ²_4(λ) / χ²_4(0)` density ratio (`= chiSq4LR lam` a.e. under `χ²_4(0)`). -/
def chiSq4LRPos (lam : ℝ≥0) (y : ℝ) : ℝ :=
  max 0 (chiSq4LR lam y)

/-- Planted-cell uniform mixture on `N` independent `χ²_4` cells with noncentrality `lam`. -/
def fStatMixture1 (N : ℕ) (lam : ℝ≥0) : Measure (Fin N → ℝ) :=
  indepCellMixture N (noncentralChiSquaredMeasure 4 0) (chiSq4LRPos lam)

instance isProbabilityMeasure_chiSq4Null :
    IsProbabilityMeasure (noncentralChiSquaredMeasure 4 0) :=
  isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0

instance isProbabilityMeasure_chiSq4Sig (lam : ℝ≥0) :
    IsProbabilityMeasure (noncentralChiSquaredMeasure 4 lam) :=
  isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) lam

instance isProbabilityMeasure_fStatNull1 (N : ℕ) : IsProbabilityMeasure (fStatNull1 N) := by
  unfold fStatNull1; infer_instance

private theorem ae_chiSq4LR_nonneg (lam : ℝ≥0) :
    ∀ᵐ y ∂(noncentralChiSquaredMeasure 4 0), 0 ≤ chiSq4LR lam y := by
  have hpos : ∀ᵐ y ∂(noncentralChiSquaredMeasure 4 0), 0 ≤ y := by
    rw [noncentralChiSquaredMeasure_eq_withDensity (by norm_num) 0,
      ae_withDensity_iff (measurable_noncentralChiSquaredPDF 4 0)]
    refine ae_of_all _ fun y hy => ?_
    by_contra hlt
    exact hy (by simp [noncentralChiSquaredPDF_of_nonpos (not_le.1 hlt).le])
  filter_upwards [hpos] with y hy
  exact chiSq4LR_nonneg_of_nonneg lam hy

private theorem chiSq4LRPos_ae_eq (lam : ℝ≥0) :
    chiSq4LRPos lam =ᵐ[noncentralChiSquaredMeasure 4 0] chiSq4LR lam := by
  filter_upwards [ae_chiSq4LR_nonneg lam] with y hy
  exact max_eq_right hy

theorem measurable_chiSq4LRPos (lam : ℝ≥0) : Measurable (chiSq4LRPos lam) :=
  measurable_const.max (measurable_chiSq4LR lam)

theorem chiSq4LRPos_nonneg (lam : ℝ≥0) (y : ℝ) : 0 ≤ chiSq4LRPos lam y :=
  le_max_left _ _

theorem integrable_chiSq4LRPos (lam : ℝ≥0) :
    Integrable (chiSq4LRPos lam) (noncentralChiSquaredMeasure 4 0) :=
  (integrable_of_integrable_sq (measurable_chiSq4LR lam) (integrable_chiSq4LR_sq lam)).congr
    (chiSq4LRPos_ae_eq lam).symm

theorem integral_chiSq4LRPos (lam : ℝ≥0) :
    ∫ y, chiSq4LRPos lam y ∂(noncentralChiSquaredMeasure 4 0) = 1 :=
  (integral_congr_ae (chiSq4LRPos_ae_eq lam)).trans (integral_chiSq4LR lam)

theorem noncentralChiSquaredMeasure_four_eq_withDensity_pos (lam : ℝ≥0) :
    noncentralChiSquaredMeasure 4 lam =
      (noncentralChiSquaredMeasure 4 0).withDensity fun y => ENNReal.ofReal (chiSq4LRPos lam y) := by
  rw [noncentralChiSquaredMeasure_four_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [chiSq4LRPos]
  by_cases hy : 0 ≤ chiSq4LR lam y
  · rw [max_eq_right hy]
  · rw [max_eq_left (le_of_not_ge hy), ENNReal.ofReal_of_nonpos (le_of_not_ge hy), ENNReal.ofReal_zero]

/-! #### 3a. Hard-threshold truncation `Y ≤ t` -/

/-- Hard-threshold truncated cell likelihood ratio `Λ_4(λ; y) · 1_{y ≤ t}`. -/
def chiSq4HardWeight (lam : ℝ≥0) (t y : ℝ) : ℝ :=
  (Set.Iic t).indicator (chiSq4LRPos lam) y

theorem measurable_chiSq4HardWeight (lam : ℝ≥0) (t : ℝ) : Measurable (chiSq4HardWeight lam t) :=
  (measurable_chiSq4LRPos lam).indicator measurableSet_Iic

theorem chiSq4HardWeight_nonneg (lam : ℝ≥0) (t y : ℝ) : 0 ≤ chiSq4HardWeight lam t y := by
  unfold chiSq4HardWeight
  by_cases hy : y ∈ Set.Iic t <;> simp [hy, chiSq4LRPos_nonneg]

theorem chiSq4HardWeight_le (lam : ℝ≥0) (t y : ℝ) :
    chiSq4HardWeight lam t y ≤ chiSq4LRPos lam y := by
  unfold chiSq4HardWeight
  by_cases hy : y ∈ Set.Iic t <;> simp [hy, chiSq4LRPos_nonneg]

theorem integrable_chiSq4HardWeight_sq (lam : ℝ≥0) (t : ℝ) :
    Integrable (fun y => (chiSq4HardWeight lam t y) ^ 2) (noncentralChiSquaredMeasure 4 0) := by
  have hsq_pos : Integrable (fun y => (chiSq4LRPos lam y) ^ 2) (noncentralChiSquaredMeasure 4 0) := by
    refine (integrable_chiSq4LR_sq lam).congr ?_
    filter_upwards [chiSq4LRPos_ae_eq lam] with y hy
    rw [hy]
  refine hsq_pos.mono' ((measurable_chiSq4HardWeight lam t).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (chiSq4HardWeight_nonneg lam t y) (chiSq4HardWeight_le lam t y) 2

/-- Missing mass for hard truncation at `t` equals the exact noncentral `χ²_4(λ)` tail `P(Y > t)`. -/
theorem one_sub_integral_chiSq4HardWeight (lam : ℝ≥0) (t : ℝ) :
    1 - ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) =
      (noncentralChiSquaredMeasure 4 lam).real (Set.Ioi t) := by
  have hIic : ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) =
      (noncentralChiSquaredMeasure 4 lam).real (Set.Iic t) := by
    have h1 : (noncentralChiSquaredMeasure 4 lam).real (Set.Iic t) =
        ∫ y, (Set.Iic t).indicator (1 : ℝ → ℝ) y ∂(noncentralChiSquaredMeasure 4 lam) := by
      rw [integral_indicator_one measurableSet_Iic]
    rw [h1, noncentralChiSquaredMeasure_four_eq_withDensity_pos lam,
      integral_withDensity_ofReal_mul (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold chiSq4HardWeight
    by_cases hy : y ∈ Set.Iic t <;> simp [hy]
  rw [hIic, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem integral_chiSq4HardWeight_sq (lam : ℝ≥0) (t : ℝ) :
    ∫ y, (chiSq4HardWeight lam t y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) =
      ∫ y in Set.Iic t, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) := by
  rw [← integral_indicator measurableSet_Iic]
  refine integral_congr_ae ?_
  filter_upwards [chiSq4LRPos_ae_eq lam] with y hy
  unfold chiSq4HardWeight
  by_cases hmem : y ∈ Set.Iic t <;> simp [hmem, hy]

/-- **Theorem T4a (Hard-truncated TV bound for `N` independent `χ²_4` cells):** -/
theorem statTvDist_fStat1_le_hard_trunc {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) (t : ℝ) :
    let p := (noncentralChiSquaredMeasure 4 lam).real (Set.Ioi t)
    let M₂ := ∫ y in Set.Iic t, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)
    statTvDist (fStatMixture1 N lam) (fStatNull1 N) ≤
      p / 2 + (1 / 2 : ℝ) * Real.sqrt (p ^ 2 + (M₂ - (1 - p) ^ 2) / (N : ℝ)) := by
  intro p M₂
  have h := statTvDist_indepCellMixture_le_truncated hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam) (measurable_chiSq4HardWeight lam t)
    (chiSq4HardWeight_nonneg lam t) (chiSq4HardWeight_le lam t)
    (integrable_chiSq4HardWeight_sq lam t)
  have hp : 1 - ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) = p :=
    one_sub_integral_chiSq4HardWeight lam t
  have hμ : ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) = 1 - p := by linarith
  have hM : ∫ y, (chiSq4HardWeight lam t y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) = M₂ :=
    integral_chiSq4HardWeight_sq lam t
  rw [hp, hμ, hM] at h
  exact h

/-- **Theorem T4b (Hard-truncated level-`α` covariance power bound for `N` independent `χ²_4` cells):** -/
theorem integral_test_fStat1_le_hard_cov {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) (t : ℝ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α) :
    let p := (noncentralChiSquaredMeasure 4 lam).real (Set.Ioi t)
    let M₂ := ∫ y in Set.Iic t, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)
    ∫ x, φ x ∂(fStatMixture1 N lam) ≤
      p + α * (1 - p) +
        Real.sqrt (α * (1 - α)) * Real.sqrt ((M₂ - (1 - p) ^ 2) / (N : ℝ)) := by
  intro p M₂
  have h := integral_test_indepCellMixture_le_truncated_cov hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam) (measurable_chiSq4HardWeight lam t)
    (chiSq4HardWeight_nonneg lam t) (chiSq4HardWeight_le lam t)
    (integrable_chiSq4HardWeight_sq lam t) hφ hα_nonneg hα_le hlevel
  have hp : 1 - ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) = p :=
    one_sub_integral_chiSq4HardWeight lam t
  have hμ : ∫ y, chiSq4HardWeight lam t y ∂(noncentralChiSquaredMeasure 4 0) = 1 - p := by linarith
  have hM : ∫ y, (chiSq4HardWeight lam t y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) = M₂ :=
    integral_chiSq4HardWeight_sq lam t
  rw [hp, hμ, hM] at h
  exact h

/-! #### 3b. Variationally optimal capped (Winsorized) truncation `min(Λ, τ)` -/

/-- Capped (Winsorized) cell likelihood ratio `min(Λ_4(λ; y), τ)` for `τ ≥ 0`. -/
def chiSq4CapWeight (lam : ℝ≥0) (τ y : ℝ) : ℝ :=
  min (chiSq4LRPos lam y) τ

theorem measurable_chiSq4CapWeight (lam : ℝ≥0) (τ : ℝ) : Measurable (chiSq4CapWeight lam τ) :=
  (measurable_chiSq4LRPos lam).min measurable_const

theorem chiSq4CapWeight_nonneg (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) (y : ℝ) :
    0 ≤ chiSq4CapWeight lam τ y :=
  le_min (chiSq4LRPos_nonneg lam y) hτ

theorem chiSq4CapWeight_le (lam : ℝ≥0) (τ y : ℝ) :
    chiSq4CapWeight lam τ y ≤ chiSq4LRPos lam y :=
  min_le_left _ _

theorem integrable_chiSq4CapWeight_sq (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun y => (chiSq4CapWeight lam τ y) ^ 2) (noncentralChiSquaredMeasure 4 0) := by
  refine (integrable_const (τ ^ 2)).mono'
    ((measurable_chiSq4CapWeight lam τ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (chiSq4CapWeight_nonneg lam hτ y) (min_le_right _ _) 2

/-- Exact missing-mass formula for capped truncation:
`1 - E₀[min(Λ, τ)] = P₁(Λ > τ) - τ · P₀(Λ > τ)`. -/
theorem one_sub_integral_chiSq4CapWeight (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    let S : Set ℝ := {y | τ < chiSq4LR lam y}
    1 - ∫ y, chiSq4CapWeight lam τ y ∂(noncentralChiSquaredMeasure 4 0) =
      (noncentralChiSquaredMeasure 4 lam).real S -
        τ * (noncentralChiSquaredMeasure 4 0).real S := by
  intro S
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_chiSq4LR lam)
  have hw_intble : Integrable (chiSq4CapWeight lam τ) (noncentralChiSquaredMeasure 4 0) :=
    integrable_of_integrable_sq (measurable_chiSq4CapWeight lam τ)
      (integrable_chiSq4CapWeight_sq lam hτ)
  have hdiff_eq :
      1 - ∫ y, chiSq4CapWeight lam τ y ∂(noncentralChiSquaredMeasure 4 0) =
        ∫ y, (chiSq4LRPos lam y - chiSq4CapWeight lam τ y) ∂(noncentralChiSquaredMeasure 4 0) := by
    rw [integral_sub (integrable_chiSq4LRPos lam) hw_intble, integral_chiSq4LRPos lam]
  rw [hdiff_eq]
  have hpoint : (fun y => chiSq4LRPos lam y - chiSq4CapWeight lam τ y) =
      fun y => S.indicator (chiSq4LRPos lam) y - S.indicator (fun _ => τ) y := by
    ext y
    dsimp only [chiSq4CapWeight, chiSq4LRPos]
    by_cases hy : τ < chiSq4LR lam y
    · have hyS : y ∈ S := hy
      have hpos : 0 ≤ chiSq4LR lam y := le_trans hτ hy.le
      simp [hyS, chiSq4LRPos, max_eq_right hpos, min_eq_right hy.le]
    · have hyS : y ∉ S := hy
      have hle : chiSq4LR lam y ≤ τ := not_lt.1 hy
      have hmax_le : max 0 (chiSq4LR lam y) ≤ τ := max_le hτ hle
      simp [hyS, min_eq_left hmax_le]
  rw [hpoint, integral_sub ((integrable_chiSq4LRPos lam).indicator hS)
    ((integrable_const τ).indicator hS)]
  congr 1
  · have h1 : (noncentralChiSquaredMeasure 4 lam).real S =
        ∫ y, S.indicator (1 : ℝ → ℝ) y ∂(noncentralChiSquaredMeasure 4 lam) := by
      rw [integral_indicator_one hS]
    rw [h1, noncentralChiSquaredMeasure_four_eq_withDensity_pos lam,
      integral_withDensity_ofReal_mul (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ S <;> simp [hy]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- Exact second-moment formula for capped truncation:
`E₀[min(Λ, τ)²] = ∫_{Λ ≤ τ} Λ² dP₀ + τ² P₀(Λ > τ)`. -/
theorem integral_chiSq4CapWeight_sq (lam : ℝ≥0) {τ : ℝ} (_hτ : 0 ≤ τ) :
    let S : Set ℝ := {y | τ < chiSq4LR lam y}
    ∫ y, (chiSq4CapWeight lam τ y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0) =
      (∫ y in Sᶜ, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)) +
        τ ^ 2 * (noncentralChiSquaredMeasure 4 0).real S := by
  intro S
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_chiSq4LR lam)
  have hpoint : (fun y => (chiSq4CapWeight lam τ y) ^ 2) =ᵐ[noncentralChiSquaredMeasure 4 0]
      fun y => Sᶜ.indicator (fun y => (chiSq4LR lam y) ^ 2) y + S.indicator (fun _ => τ ^ 2) y := by
    filter_upwards [chiSq4LRPos_ae_eq lam] with y hy
    unfold chiSq4CapWeight
    rw [hy]
    by_cases hmem : y ∈ S
    · have hle : τ ≤ chiSq4LR lam y := le_of_lt hmem
      simp [hmem, min_eq_right hle]
    · have hle : chiSq4LR lam y ≤ τ := not_lt.1 hmem
      simp [hmem, min_eq_left hle]
  rw [integral_congr_ae hpoint,
    integral_add ((integrable_chiSq4LR_sq lam).indicator hS.compl)
      ((integrable_const (τ ^ 2)).indicator hS),
    integral_indicator hS.compl, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- Single-`λ` capped level-`α` covariance upper bound expression (evaluated numerically). -/
def chiSq4CapCovBound (N : ℕ) (lam : ℝ≥0) (α τ : ℝ) : ℝ :=
  let S : Set ℝ := {y | τ < chiSq4LR lam y}
  let p := (noncentralChiSquaredMeasure 4 lam).real S -
    τ * (noncentralChiSquaredMeasure 4 0).real S
  let M₂ := (∫ y in Sᶜ, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)) +
    τ ^ 2 * (noncentralChiSquaredMeasure 4 0).real S
  p + α * (1 - p) + Real.sqrt (α * (1 - α)) * Real.sqrt ((M₂ - (1 - p) ^ 2) / (N : ℝ))

/-- Single-`λ` capped TV upper bound expression. -/
def chiSq4CapTvBound (N : ℕ) (lam : ℝ≥0) (τ : ℝ) : ℝ :=
  let S : Set ℝ := {y | τ < chiSq4LR lam y}
  let p := (noncentralChiSquaredMeasure 4 lam).real S -
    τ * (noncentralChiSquaredMeasure 4 0).real S
  let M₂ := (∫ y in Sᶜ, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)) +
    τ ^ 2 * (noncentralChiSquaredMeasure 4 0).real S
  p / 2 + (1 / 2 : ℝ) * Real.sqrt (p ^ 2 + (M₂ - (1 - p) ^ 2) / (N : ℝ))

/-- **Theorem T4c (Capped / Winsorized TV bound for `N` independent `χ²_4` cells):** -/
theorem statTvDist_fStat1_le_cap_trunc {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    statTvDist (fStatMixture1 N lam) (fStatNull1 N) ≤ chiSq4CapTvBound N lam τ := by
  have h := statTvDist_indepCellMixture_le_truncated hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam) (measurable_chiSq4CapWeight lam τ)
    (chiSq4CapWeight_nonneg lam hτ) (chiSq4CapWeight_le lam τ)
    (integrable_chiSq4CapWeight_sq lam hτ)
  have hp := one_sub_integral_chiSq4CapWeight lam hτ
  have hM := integral_chiSq4CapWeight_sq lam hτ
  dsimp only at hp hM
  have hμ : ∫ y, chiSq4CapWeight lam τ y ∂(noncentralChiSquaredMeasure 4 0) =
      1 - ((noncentralChiSquaredMeasure 4 lam).real {y | τ < chiSq4LR lam y} -
        τ * (noncentralChiSquaredMeasure 4 0).real {y | τ < chiSq4LR lam y}) := by
    linarith
  dsimp only [chiSq4CapTvBound]
  rw [hp, hμ, hM] at h
  exact h

/-- **Theorem T4d (Capped / Winsorized level-`α` covariance power bound — achieves `D_up = 145.78`):** -/
theorem integral_test_fStat1_le_cap_cov {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α) :
    ∫ x, φ x ∂(fStatMixture1 N lam) ≤ chiSq4CapCovBound N lam α τ := by
  have h := integral_test_indepCellMixture_le_truncated_cov hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam) (measurable_chiSq4CapWeight lam τ)
    (chiSq4CapWeight_nonneg lam hτ) (chiSq4CapWeight_le lam τ)
    (integrable_chiSq4CapWeight_sq lam hτ) hφ hα_nonneg hα_le hlevel
  have hp := one_sub_integral_chiSq4CapWeight lam hτ
  have hM := integral_chiSq4CapWeight_sq lam hτ
  dsimp only at hp hM
  have hμ : ∫ y, chiSq4CapWeight lam τ y ∂(noncentralChiSquaredMeasure 4 0) =
      1 - ((noncentralChiSquaredMeasure 4 lam).real {y | τ < chiSq4LR lam y} -
        τ * (noncentralChiSquaredMeasure 4 0).real {y | τ < chiSq4LR lam y}) := by
    linarith
  dsimp only [chiSq4CapCovBound]
  rw [hp, hμ, hM] at h
  exact h

/-- `fStatMixture1 N lam` is a bona fide probability measure for `N > 0`. -/
theorem isProbabilityMeasure_fStatMixture1 {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) :
    IsProbabilityMeasure (fStatMixture1 N lam) := by
  rw [fStatMixture1, indepCellMixture_eq_withDensity hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam)]
  exact isProbabilityMeasure_withDensity_ofReal
    (indepCellAvg_nonneg N (chiSq4LRPos_nonneg lam))
    (integrable_indepCellAvg N _ (integrable_chiSq4LRPos lam))
    ((integral_indepCellAvg hN _ (measurable_chiSq4LRPos lam) (integrable_chiSq4LRPos lam)).trans
      (integral_chiSq4LRPos lam))

/-- Binary experiment packaging `H₀ = fStatNull1 N` (`false`) vs `H₁ = fStatMixture1 N lam` (`true`)
for direct use with TauCeti's `HasTestLevel` and `testPower`. -/
def fStat1Experiment (N : ℕ) (lam : ℝ≥0) : Bool → Measure (Fin N → ℝ)
  | false => fStatNull1 N
  | true => fStatMixture1 N lam

/-- **Theorem T4d in TauCeti's `HasTestLevel` / `testPower` framework:** -/
theorem fStat1_cap_cov_hasTestLevel {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    {φ : (Fin N → ℝ) → ℝ}
    (hlevel : TauCeti.HasTestLevel (fStat1Experiment N lam) {false} α φ) :
    TauCeti.testPower (fStat1Experiment N lam) φ true ≤ chiSq4CapCovBound N lam α τ :=
  integral_test_fStat1_le_cap_cov hN lam hτ hlevel.1 hα_nonneg hα_le
    (by simpa [fStat1Experiment, TauCeti.testPower_def] using hlevel.2 false rfl)

/-! ### Part 4: Population-Averaged Directed CW Model & Impossibility Certificate -/

/-- Exact inclination factor `g(c) = ((1 + c²)² / 4 + c²) / 0.8` for isotropic inclination. -/
def inclFactor (c : ℝ) : ℝ :=
  ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / (4 / 5)

theorem inclFactor_nonneg (c : ℝ) : 0 ≤ inclFactor c := by
  unfold inclFactor
  positivity

/-- The inclination factor has exact mean `1` under `c ~ Uniform(0, 1)`. -/
theorem integral_inclFactor : ∫ c in Set.Ioc (0 : ℝ) 1, inclFactor c = 1 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hexp : (fun c : ℝ => inclFactor c) =
      fun c => (5 / 16 : ℝ) * (1 + 6 * c ^ 2 + c ^ 4) := by
    ext c; unfold inclFactor; ring
  rw [hexp, intervalIntegral.integral_const_mul]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun c : ℝ => 6 * c ^ 2) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have h3 : IntervalIntegrable (fun c : ℝ => c ^ 4) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

/-- Noncentrality `λ(c) = ρ₂ * g(c)` as an `ℝ≥0` for `ρ₂ : ℝ≥0`. -/
def popLam (ρ₂ : ℝ≥0) (c : ℝ) : ℝ≥0 :=
  ⟨(ρ₂ : ℝ) * inclFactor c, mul_nonneg ρ₂.coe_nonneg (inclFactor_nonneg c)⟩

/-- Pointwise per-orientation upper bound for any test `φ` of level `≤ α ≤ 1 / 2`. -/
theorem integral_test_fStat1_pop_pointwise {N : ℕ} (hN : 0 < N) (ρ₂ : ℝ≥0)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α)
    {B : ℝ → ℝ}
    (hB : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBound N (popLam ρ₂ c) α τ ≤ B c) :
    ∀ c ∈ Set.Ioc (0 : ℝ) 1, ∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c)) ≤ B c := by
  intro c hc
  rcases hB c hc with h1 | ⟨τ, hτ, hτB⟩
  · have : IsProbabilityMeasure (fStatMixture1 N (popLam ρ₂ c)) :=
      isProbabilityMeasure_fStatMixture1 hN (popLam ρ₂ c)
    calc ∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c))
        ≤ ∫ _, (1 : ℝ) ∂(fStatMixture1 N (popLam ρ₂ c)) :=
          integral_mono (hφ.integrable _) (integrable_const 1) hφ.le_one
      _ = 1 := by simp
      _ ≤ B c := h1
  · exact (integral_test_fStat1_le_cap_cov hN (popLam ρ₂ c) hτ hφ hα_nonneg hα_le hlevel).trans hτB

/-- **Theorem T5 (Population-averaged impossibility certificate — Bochner integral form):**
If a profile `B` bounds `min 1 (inf_{τ ≥ 0} chiSq4CapCovBound)` at every inclination `c ∈ (0, 1]`
and satisfies `∫ c in (0, 1], B c < β_target`, then NO test `φ` of level `≤ α` can reach
population-averaged power `≥ β_target`. -/
theorem fStat1_population_impossibility {N : ℕ} (hN : 0 < N) (ρ₂ : ℝ≥0)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α)
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioc (0 : ℝ) 1) volume)
    (hB : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBound N (popLam ρ₂ c) α τ ≤ B c)
    (hcert : ∫ c in Set.Ioc (0 : ℝ) 1, B c < β_target)
    (hpow_int : IntegrableOn (fun c => ∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c)))
      (Set.Ioc (0 : ℝ) 1) volume) :
    ∫ c in Set.Ioc (0 : ℝ) 1, (∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c))) < β_target := by
  have hpt := integral_test_fStat1_pop_pointwise hN ρ₂ hφ hα_nonneg hα_le hlevel hB
  exact (setIntegral_mono_on hpow_int hB_int measurableSet_Ioc hpt).trans_lt hcert

/-- **Theorem T5' (Unconditional `lintegral` form — zero integrability hypothesis on `φ`):**
Requires no measurability/integrability assumption on `c ↦ E_{P_{1,c}}[φ]`. -/
theorem fStat1_population_impossibility_lintegral {N : ℕ} (hN : 0 < N) (ρ₂ : ℝ≥0)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α)
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioc (0 : ℝ) 1) volume)
    (hB_nonneg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B c)
    (hB : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBound N (popLam ρ₂ c) α τ ≤ B c)
    (hcert : ∫ c in Set.Ioc (0 : ℝ) 1, B c < β_target) :
    ∫⁻ c in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c))) <
      ENNReal.ofReal β_target := by
  have hpt := integral_test_fStat1_pop_pointwise hN ρ₂ hφ hα_nonneg hα_le hlevel hB
  have hle : ∫⁻ c in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c))) ≤
      ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (B c) := by
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun c hc => ENNReal.ofReal_le_ofReal (hpt c hc)
  have hB_eq : ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (B c) =
      ENNReal.ofReal (∫ c in Set.Ioc (0 : ℝ) 1, B c) := by
    have hnn : ∀ᵐ c ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ B c := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ hB_nonneg
    exact (ofReal_integral_eq_lintegral_ofReal hB_int hnn).symm
  have hβ_pos : 0 < β_target := by
    have hB_int_nonneg : 0 ≤ ∫ c in Set.Ioc (0 : ℝ) 1, B c :=
      setIntegral_nonneg measurableSet_Ioc hB_nonneg
    linarith
  exact hle.trans_lt (by rw [hB_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).2 hcert)

/-- **Theorem T5'' (Finite-bin step-function certificate):**
Given `K > 0` uniform bins `((k : ℝ)/K, ((k+1) : ℝ)/K]` and per-bin upper bounds `b : Fin K → ℝ`
whose average `(1/K) ∑_k b k < β_target`, no test `φ` of level `≤ α` can reach population power
`≥ β_target`. -/
theorem fStat1_population_impossibility_bins {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (ρ₂ : ℝ≥0)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α)
    (b : Fin K → ℝ) (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb : ∀ k : Fin K, ∀ c ∈ Set.Ioc ((k.val : ℝ) / K) (((k.val + 1 : ℕ) : ℝ) / K),
      1 ≤ b k ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBound N (popLam ρ₂ c) α τ ≤ b k)
    (hcert : ((K : ℝ)⁻¹ * ∑ k : Fin K, b k) < β_target) :
    ∫⁻ c in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (∫ x, φ x ∂(fStatMixture1 N (popLam ρ₂ c))) <
      ENNReal.ofReal β_target := by
  let bin : Fin K → Set ℝ := fun k => Set.Ioc ((k.val : ℝ) / K) (((k.val + 1 : ℕ) : ℝ) / K)
  let B : ℝ → ℝ := fun c => ∑ k : Fin K, (bin k).indicator (fun _ => b k) c
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hbin_meas (k : Fin K) : MeasurableSet (bin k) := measurableSet_Ioc
  have hB_int : IntegrableOn B (Set.Ioc (0 : ℝ) 1) volume := by
    change Integrable (fun c => ∑ k : Fin K, (bin k).indicator (fun _ => b k) c)
      (volume.restrict (Set.Ioc (0 : ℝ) 1))
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    exact ((integrable_const (b k)).indicator (hbin_meas k))
  have hB_nonneg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B c := fun c _ =>
    Finset.sum_nonneg fun k _ => by
      by_cases hc : c ∈ bin k <;> simp [hc, hb_nonneg k]
  have hB_pt : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBound N (popLam ρ₂ c) α τ ≤ B c := by
    intro c hc
    have hKc_pos : 0 < c * K := mul_pos hc.1 hKpos
    have hKc_le : c * K ≤ K := by nlinarith [hc.2]
    let m : ℕ := Nat.ceil (c * K) - 1
    have hceil_pos : 1 ≤ Nat.ceil (c * K) := Nat.succ_le_of_lt (Nat.ceil_pos.2 hKc_pos)
    have hceil_le : Nat.ceil (c * K) ≤ K := Nat.ceil_le.2 hKc_le
    have hm_lt : m < K := by omega
    let k₀ : Fin K := ⟨m, hm_lt⟩
    have hm1 : m + 1 = Nat.ceil (c * K) := Nat.sub_add_cancel hceil_pos
    have hc_mem : c ∈ bin k₀ := by
      dsimp only [bin, k₀]
      constructor
      · rw [div_lt_iff₀ hKpos]
        have hlt : (m : ℝ) < c * K := by
          by_contra hge
          have hle : Nat.ceil (c * K) ≤ m := Nat.ceil_le.2 (not_lt.1 hge)
          omega
        exact hlt
      · rw [le_div_iff₀ hKpos, hm1]
        exact Nat.le_ceil (c * K)
    have hle_B : b k₀ ≤ B c := by
      dsimp only [B]
      have hterm : (bin k₀).indicator (fun _ => b k₀) c = b k₀ := Set.indicator_of_mem hc_mem _
      rw [← hterm]
      exact Finset.single_le_sum (f := fun k : Fin K => (bin k).indicator (fun _ => b k) c)
        (fun k _ => by by_cases h : c ∈ bin k <;> simp [h, hb_nonneg k])
        (Finset.mem_univ k₀)
    rcases hb k₀ c hc_mem with h1 | ⟨τ, hτ, hτb⟩
    · exact Or.inl (h1.trans hle_B)
    · exact Or.inr ⟨τ, hτ, hτb.trans hle_B⟩
  have hB_eval : ∫ c in Set.Ioc (0 : ℝ) 1, B c = (K : ℝ)⁻¹ * ∑ k : Fin K, b k := by
    dsimp only [B]
    rw [integral_finsetSum Finset.univ fun k _ =>
      ((integrable_const (b k)).indicator (hbin_meas k))]
    have hterm (k : Fin K) :
        ∫ c in Set.Ioc (0 : ℝ) 1, (bin k).indicator (fun _ => b k) c = (K : ℝ)⁻¹ * b k := by
      have hsub : bin k ⊆ Set.Ioc (0 : ℝ) 1 := by
        intro c hc
        refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hKpos.le) hc.1, hc.2.trans ?_⟩
        rw [div_le_one hKpos]
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      rw [setIntegral_indicator (hbin_meas k), Set.inter_eq_right.2 hsub,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
      have hlen : (((k.val + 1 : ℕ) : ℝ) / K - (k.val : ℝ) / K) = (K : ℝ)⁻¹ := by
        push_cast; field_simp [hKpos.ne']; ring
      rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.2 hKpos.le)]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
  rw [← hB_eval] at hcert
  exact fStat1_population_impossibility_lintegral hN ρ₂ hφ hα_nonneg hα_le hlevel
    hB_int hB_nonneg hB_pt hcert

/-! ### Part 5 (Stretch): Correlated Real-Field Truncated Gaussian Second-Moment Bound -/

/-- Per-template truncated Gaussian mixture likelihood ratio
`L̃(x) = (1 / N) ∑_i 1_{A i}(x) L_{μ i}(x)` for arbitrarily correlated templates `μ i`. -/
def gaussianMixtureTruncLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (A i).indicator (gaussLR (μ i)) x

theorem gaussianMixtureTruncLR_nonneg {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : 0 ≤ gaussianMixtureTruncLR μ A x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ => by by_cases hx : x ∈ A i <;> simp [hx, gaussLR_nonneg])

theorem gaussianMixtureTruncLR_le {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : gaussianMixtureTruncLR μ A x ≤ mixtureLR μ x :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => by by_cases hx : x ∈ A i <;> simp [hx, gaussLR_nonneg])
    (inv_nonneg.2 (Nat.cast_nonneg N))

theorem measurable_gaussianMixtureTruncLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (gaussianMixtureTruncLR μ A) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_gaussLR (μ i)).indicator (hA i))

private theorem integral_indicator_gaussLR {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    ∫ x, s.indicator (gaussLR a) x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      (shiftedGaussian a).real s := by
  have h1 : (shiftedGaussian a).real s =
      ∫ x, s.indicator (1 : EuclideanSpace ℝ ι → ℝ) x ∂(shiftedGaussian a) := by
    rw [integral_indicator_one hs]
  rw [h1, shiftedGaussian_eq_withDensity,
    integral_withDensity_ofReal_mul (measurable_gaussLR a) (gaussLR_nonneg a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

theorem integral_gaussianMixtureTruncLR {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    ∫ x, gaussianMixtureTruncLR μ A x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (shiftedGaussian (μ i)).real (A i) := by
  simp only [gaussianMixtureTruncLR, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ =>
    (integrable_gaussLR (μ i)).indicator (hA i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_indicator_gaussLR (μ i) (hA i)

theorem integrable_gaussianMixtureTruncLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    Integrable (fun x => (gaussianMixtureTruncLR μ A x) ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  have hexp : (fun x => (gaussianMixtureTruncLR μ A x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (A i ∩ A j).indicator (fun x => gaussLR (μ i) x * gaussLR (μ j) x) x := by
    ext x
    rw [gaussianMixtureTruncLR, mul_pow, inv_pow,
      sq (∑ i : Fin N, (A i).indicator (gaussLR (μ i)) x), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
  rw [hexp]
  exact (integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (integrable_gaussLR_mul (μ i) (μ j)).indicator ((hA i).inter (hA j))).const_mul _

theorem integral_gaussianMixtureTruncLR_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    ∫ x, (gaussianMixtureTruncLR μ A x) ^ 2 ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ∫ x in A i ∩ A j, gaussLR (μ i) x * gaussLR (μ j) x
          ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  have hexp : (fun x => (gaussianMixtureTruncLR μ A x) ^ 2) =
      fun x => ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (A i ∩ A j).indicator (fun x => gaussLR (μ i) x * gaussLR (μ j) x) x := by
    ext x
    rw [gaussianMixtureTruncLR, mul_pow, inv_pow,
      sq (∑ i : Fin N, (A i).indicator (gaussLR (μ i)) x), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (integrable_gaussLR_mul (μ i) (μ j)).indicator ((hA i).inter (hA j))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ =>
    (integrable_gaussLR_mul (μ i) (μ j)).indicator ((hA i).inter (hA j))]
  refine Finset.sum_congr rfl fun j _ => integral_indicator ((hA i).inter (hA j))

/-- **Stretch (Correlated Real-Field Truncated Gaussian TV Bound, extending A2):**
For arbitrary correlated templates `μ : Fin N → EuclideanSpace ℝ ι` and measurable truncation
events `A i`, replaces `exp ⟪μ i, μ j⟫` by the truncated cross-moment
`∫_{A i ∩ A j} L_{μ i} L_{μ j} dP₀`. -/
theorem statTvDist_gaussianMixture_truncated_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    let μ_tr := (N : ℝ)⁻¹ * ∑ i : Fin N, (shiftedGaussian (μ i)).real (A i)
    let M₂_tr := ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      ∫ x in A i ∩ A j, gaussLR (μ i) x * gaussLR (μ j) x
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))
    statTvDist (gaussianMixture μ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤
      (1 - μ_tr) / 2 + (1 / 2 : ℝ) * Real.sqrt ((1 - μ_tr) ^ 2 + (M₂_tr - μ_tr ^ 2)) := by
  intro μ_tr M₂_tr
  rw [gaussianMixture_eq_withDensity hN μ]
  have h := statTvDist_withDensity_le_truncated (measurable_mixtureLR μ)
    (mixtureLR_nonneg μ) (integrable_mixtureLR μ) (integral_mixtureLR hN μ)
    (measurable_gaussianMixtureTruncLR μ A hA) (gaussianMixtureTruncLR_nonneg μ A)
    (gaussianMixtureTruncLR_le μ A) (integrable_gaussianMixtureTruncLR_sq μ A hA)
  rw [integral_gaussianMixtureTruncLR μ A hA, integral_gaussianMixtureTruncLR_sq μ A hA] at h
  exact h

/-- **Stretch (Correlated Real-Field Truncated Gaussian Level-`α` Covariance Power Bound):** -/
theorem integral_test_gaussianMixture_truncated_cov_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (μ : Fin N → EuclideanSpace ℝ ι) (A : Fin N → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i))
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hα_le : α ≤ 1 / 2)
    (hlevel : ∫ x, φ x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) ≤ α) :
    let μ_tr := (N : ℝ)⁻¹ * ∑ i : Fin N, (shiftedGaussian (μ i)).real (A i)
    let M₂_tr := ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      ∫ x in A i ∩ A j, gaussLR (μ i) x * gaussLR (μ j) x
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))
    ∫ x, φ x ∂(gaussianMixture μ) ≤
      (1 - μ_tr) + α * μ_tr + Real.sqrt (α * (1 - α)) * Real.sqrt (M₂_tr - μ_tr ^ 2) := by
  intro μ_tr M₂_tr
  rw [gaussianMixture_eq_withDensity hN μ]
  have h := integral_test_le_truncated_cov (measurable_mixtureLR μ)
    (mixtureLR_nonneg μ) (integrable_mixtureLR μ) (integral_mixtureLR hN μ)
    (measurable_gaussianMixtureTruncLR μ A hA) (gaussianMixtureTruncLR_nonneg μ A)
    (gaussianMixtureTruncLR_le μ A) (integrable_gaussianMixtureTruncLR_sq μ A hA)
    hφ hα_nonneg hα_le hlevel
  rw [integral_gaussianMixtureTruncLR μ A hA, integral_gaussianMixtureTruncLR_sq μ A hA] at h
  exact h

end GWCeiling
