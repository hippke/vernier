-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.TruncatedSecondMoment
import TauCeti.Statistics.Experiments.Risk
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Rigorous Sub-Span Ceiling Floor 

This file formalizes the mathematical foundation of the rigorous sub-span ceiling floor:

1. **Unified capped level-`α` covariance bound for arbitrary level `α ≥ 0`** (`varCoeff`,
 `chiSq4CapCovBoundAny`, `integral_test_le_truncated_cov_any`,
 `integral_test_indepCellMixture_le_truncated_cov_any`, `integral_test_fStat1_le_cap_cov_any`):
 removes the `α ≤ 1 / 2` restriction of `TruncatedSecondMoment.lean` by replacing
 `√(α (1 - α))` with `varCoeff α = √(min α (1/2) * (1 - min α (1/2)))`, which equals
 `√(α (1 - α))` for `α ≤ 1 / 2` and `1 / 2` for `α > 1 / 2`.
2. **Observation-restriction / data-processing transfer** (`testPower_le_of_isGarbling`,
 `fStat1_subspan_garbling_cap_cov`, `fStat1_subspan_map_cap_cov`, `fStat1_subspan_trim_cap_cov`,
 `fStat1_subspan_trim_population_impossibility`, `fStat1_subspan_trim_population_impossibility_bins`):
 any test using only the restricted sub-span observation (via a measurable projection, Markov
 kernel, TauCeti `IsGarbling`, or coarser sub-σ-algebra `m ≤ m₀`) inherits the full capped
 second-moment ceiling of the sub-span model.
3. **Adaptive sequential stopping-time data floor** (`haltedTest`, `isStatisticalTest_haltedTest`,
 `integral_haltedTest_le`, `stopping_tail_ge_of_subspan_impossibility`,
 `integral_nat_eq_sum_tail`, `expected_stopping_time_ge_grid`,
 `sequential_subspan_expected_cost_lower_bound`):
 for any adaptive sequential algorithm reading the data stream up to a bounded stopping time
 `τ ≤ M` adapted to a filtration `(F m)` and outputting an `F_τ`-adapted test `φ`,
 `E_{P₀}[τ] ≥ ∑ j, (m_{j+1} - m_j) * q_j` whenever sub-span `m_{j+1}` cannot achieve target
 population power at inflated level `α + q_j`.
4. **Discrete contiguous-span phase-metric optimality** (`strictMono_nat_sub_ge`,
 `sampleVariance_ge_contig`, `vandermonde_sq_sum_ge_contig`):
 among all strictly increasing `M`-sample discrete subsets `k : Fin M → ℕ`, a contiguous span
 simultaneously minimizes the 1D sample variance (`G_{11}`) and every `d`-dimensional
 Cauchy–Binet Vandermonde Gram sum (`det G^{(d)}`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace GWCeiling

/-! ### Part 1: Unified Capped Level-`α` Covariance Bound (Any Level `α ≥ 0`) -/

/-- Unified variance prefactor `√(min α (1/2) * (1 - min α (1/2)))`, equal to `√(α (1 - α))`
for `0 ≤ α ≤ 1/2` and `1/2` for `α ≥ 1/2`. -/
def varCoeff (α : ℝ) : ℝ :=
  Real.sqrt (min α (1 / 2) * (1 - min α (1 / 2)))

theorem varCoeff_nonneg (α : ℝ) : 0 ≤ varCoeff α :=
  Real.sqrt_nonneg _

theorem varCoeff_eq_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) :
    varCoeff α = Real.sqrt (α * (1 - α)) := by
  rw [varCoeff, min_eq_left hα]

theorem varCoeff_eq_half_of_ge_half {α : ℝ} (hα : 1 / 2 ≤ α) :
    varCoeff α = 1 / 2 := by
  rw [varCoeff, min_eq_right hα]
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Unified single-`λ` capped level-`α` covariance bound valid for any `α ≥ 0`. -/
def chiSq4CapCovBoundAny (N : ℕ) (lam : ℝ≥0) (α τ : ℝ) : ℝ :=
  let S : Set ℝ := {y | τ < chiSq4LR lam y}
  let p := (noncentralChiSquaredMeasure 4 lam).real S -
    τ * (noncentralChiSquaredMeasure 4 0).real S
  let M₂ := (∫ y in Sᶜ, (chiSq4LR lam y) ^ 2 ∂(noncentralChiSquaredMeasure 4 0)) +
    τ ^ 2 * (noncentralChiSquaredMeasure 4 0).real S
  p + α * (1 - p) + varCoeff α * Real.sqrt ((M₂ - (1 - p) ^ 2) / (N : ℝ))

theorem chiSq4CapCovBoundAny_eq_of_le_half (N : ℕ) (lam : ℝ≥0) {α : ℝ} (hα : α ≤ 1 / 2) (τ : ℝ) :
    chiSq4CapCovBoundAny N lam α τ = chiSq4CapCovBound N lam α τ := by
  simp [chiSq4CapCovBoundAny, chiSq4CapCovBound, varCoeff_eq_of_le_half hα]

/-- **Theorem S1 (General truncated covariance bound for any level `α ≥ 0`):**
Removes the `α ≤ 1/2` hypothesis from `integral_test_le_truncated_cov`. -/
theorem integral_test_le_truncated_cov_any
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hlevel : ∫ x, φ x ∂P₀ ≤ α) :
    ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - ∫ x, g x ∂P₀) + α * (∫ x, g x ∂P₀) +
        varCoeff α * Real.sqrt ((∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2) := by
  have hg_intble : Integrable g P₀ := integrable_of_integrable_sq hg_meas hg_sq
  have hφ_intble : Integrable φ P₀ := hφ.integrable P₀
  set α₀ : ℝ := ∫ x, φ x ∂P₀
  set μg : ℝ := ∫ x, g x ∂P₀
  set V : ℝ := (∫ x, g x ^ 2 ∂P₀) - μg ^ 2
  have hα₀_nonneg : 0 ≤ α₀ := integral_nonneg hφ.nonneg
  have hμg_nonneg : 0 ≤ μg := integral_nonneg hg_nonneg
  have hV_nonneg : 0 ≤ V := variance_integral_nonneg hg_meas hg_sq
  rw [integral_withDensity_ofReal_mul hf_meas hf_nonneg φ]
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
  have hα_mono : α₀ * (1 - α₀) ≤ min α (1 / 2) * (1 - min α (1 / 2)) := by
    by_cases h : α ≤ 1 / 2
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right (le_of_not_ge h)]; nlinarith [sq_nonneg (α₀ - 1 / 2)]
  have hmin_nn : 0 ≤ min α (1 / 2) * (1 - min α (1 / 2)) := by
    have h1 : 0 ≤ min α (1 / 2) := le_min hα_nonneg (by norm_num)
    have h2 : min α (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have hCS_α : (∫ x, (φ x - α₀) * (g x - μg) ∂P₀) ^ 2 ≤
      min α (1 / 2) * (1 - min α (1 / 2)) * V :=
    hCS_le.trans (mul_le_mul_of_nonneg_right hα_mono hV_nonneg)
  have hcov_bd : ∫ x, (φ x - α₀) * (g x - μg) ∂P₀ ≤ varCoeff α * Real.sqrt V := by
    rw [varCoeff, ← Real.sqrt_mul hmin_nn]
    exact Real.le_sqrt_of_sq_le hCS_α
  have hαμ : α₀ * μg ≤ α * μg := mul_le_mul_of_nonneg_right hlevel hμg_nonneg
  linarith

/-- Independent-cell mixture truncated covariance bound valid for any level `α ≥ 0`. -/
theorem integral_test_indepCellMixture_le_truncated_cov_any {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (Q₀ : Measure Y) [IsProbabilityMeasure Q₀]
    {Λ w : Y → ℝ} (hΛ_meas : Measurable Λ) (hΛ_nonneg : ∀ y, 0 ≤ Λ y)
    (hΛ_intble : Integrable Λ Q₀) (hΛ_int : ∫ y, Λ y ∂Q₀ = 1)
    (hw_meas : Measurable w) (hw_nonneg : ∀ y, 0 ≤ w y) (hw_le : ∀ y, w y ≤ Λ y)
    (hw_sq : Integrable (fun y => w y ^ 2) Q₀)
    {φ : (Fin N → Y) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ x, φ x ∂(indepCellNull N Q₀) ≤ α) :
    ∫ x, φ x ∂(indepCellMixture N Q₀ Λ) ≤
      (1 - ∫ y, w y ∂Q₀) + α * (∫ y, w y ∂Q₀) +
        varCoeff α * Real.sqrt (((∫ y, w y ^ 2 ∂Q₀) - (∫ y, w y ∂Q₀) ^ 2) / (N : ℝ)) := by
  have hw_intble : Integrable w Q₀ := integrable_of_integrable_sq hw_meas hw_sq
  rw [indepCellMixture_eq_withDensity hN Q₀ hΛ_meas hΛ_nonneg hΛ_intble hΛ_int]
  have h := integral_test_le_truncated_cov_any (measurable_indepCellAvg N hΛ_meas)
    (indepCellAvg_nonneg N hΛ_nonneg) (integrable_indepCellAvg N Q₀ hΛ_intble)
    ((integral_indepCellAvg hN Q₀ hΛ_meas hΛ_intble).trans hΛ_int)
    (measurable_indepCellAvg N hw_meas) (indepCellAvg_nonneg N hw_nonneg)
    (indepCellAvg_mono N hw_le) (integrable_indepCellAvg_sq N Q₀ hw_meas hw_nonneg hw_sq)
    hφ hα_nonneg hlevel
  rw [variance_indepCellAvg hN Q₀ hw_meas hw_nonneg hw_sq,
    integral_indepCellAvg hN Q₀ hw_meas hw_intble] at h
  exact h

/-- **Theorem S1 (`χ²_4` capped form, arbitrary level `α ≥ 0`):** -/
theorem integral_test_fStat1_le_cap_cov_any {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ x, φ x ∂(fStatNull1 N) ≤ α) :
    ∫ x, φ x ∂(fStatMixture1 N lam) ≤ chiSq4CapCovBoundAny N lam α τ := by
  have h := integral_test_indepCellMixture_le_truncated_cov_any hN (noncentralChiSquaredMeasure 4 0)
    (measurable_chiSq4LRPos lam) (chiSq4LRPos_nonneg lam) (integrable_chiSq4LRPos lam)
    (integral_chiSq4LRPos lam) (measurable_chiSq4CapWeight lam τ)
    (chiSq4CapWeight_nonneg lam hτ) (chiSq4CapWeight_le lam τ)
    (integrable_chiSq4CapWeight_sq lam hτ) hφ hα_nonneg hlevel
  have hp := one_sub_integral_chiSq4CapWeight lam hτ
  have hM := integral_chiSq4CapWeight_sq lam hτ
  dsimp only at hp hM
  have hμ : ∫ y, chiSq4CapWeight lam τ y ∂(noncentralChiSquaredMeasure 4 0) =
      1 - ((noncentralChiSquaredMeasure 4 lam).real {y | τ < chiSq4LR lam y} -
        τ * (noncentralChiSquaredMeasure 4 0).real {y | τ < chiSq4LR lam y}) := by
    linarith
  dsimp only [chiSq4CapCovBoundAny]
  rw [hp, hμ, hM] at h
  exact h

/-! ### Part 2: Sub-Span Observation Restriction / Data-Processing Transfer -/

/-- **Theorem S2 (Data-processing transfer under TauCeti garbling):**
If binary experiment `(Q₀, Q₁)` on `Y` is a garbling of `(P₀, P₁)` on `X`, then any power upper
bound valid for all level-`α` statistical tests on `(P₀, P₁)` transfers verbatim to all level-`α`
statistical tests on `(Q₀, Q₁)`. -/
theorem testPower_le_of_isGarbling
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P₀ P₁ : Measure X} {Q₀ Q₁ : Measure Y}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hgarb : TauCeti.IsGarbling (Bool.rec P₀ P₁) (Bool.rec Q₀ Q₁))
    {α B : ℝ}
    (hbound : ∀ φ : X → ℝ, TauCeti.IsStatisticalTest φ →
      ∫ x, φ x ∂P₀ ≤ α → ∫ x, φ x ∂P₁ ≤ B)
    {ψ : Y → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hlevel : ∫ y, ψ y ∂Q₀ ≤ α) :
    ∫ y, ψ y ∂Q₁ ≤ B := by
  obtain ⟨κ, hκ, hQ⟩ := (TauCeti.isGarbling_iff ..).mp hgarb
  have : IsMarkovKernel κ := hκ
  have h0 : Q₀ = κ ∘ₘ P₀ := hQ false
  have h1 : Q₁ = κ ∘ₘ P₁ := hQ true
  let φ : X → ℝ := fun x => ∫ y, ψ y ∂(κ x)
  have hφ : TauCeti.IsStatisticalTest φ :=
    TauCeti.IsStatisticalTest.mk hψ.measurable.stronglyMeasurable.integral_kernel.measurable
      fun x => hψ.integral_mem_Icc (κ x)
  have heq0 : ∫ y, ψ y ∂Q₀ = ∫ x, φ x ∂P₀ := by
    rw [h0]
    exact Measure.integral_bind κ.aemeasurable (hψ.integrable (κ ∘ₘ P₀))
  have heq1 : ∫ y, ψ y ∂Q₁ = ∫ x, φ x ∂P₁ := by
    rw [h1]
    exact Measure.integral_bind κ.aemeasurable (hψ.integrable (κ ∘ₘ P₁))
  rw [heq1]
  exact hbound φ hφ (heq0 ▸ hlevel)

/-- **Theorem S2 (Sub-span garbling + capped second-moment ceiling):**
Any test on a garbled sub-span experiment `(Q₀, Q₁)` of `(fStatNull1 N, fStatMixture1 N lam)`
satisfies the capped level-`α` covariance ceiling. -/
theorem fStat1_subspan_garbling_cap_cov
    {Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    {Q₀ Q₁ : Measure Y}
    (hgarb : TauCeti.IsGarbling
      (Bool.rec (fStatNull1 N) (fStatMixture1 N lam)) (Bool.rec Q₀ Q₁))
    {ψ : Y → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hlevel : ∫ y, ψ y ∂Q₀ ≤ α) :
    ∫ y, ψ y ∂Q₁ ≤ chiSq4CapCovBoundAny N lam α τ := by
  have : IsProbabilityMeasure (fStatMixture1 N lam) := isProbabilityMeasure_fStatMixture1 hN lam
  exact testPower_le_of_isGarbling hgarb
    (fun φ hφ hl => integral_test_fStat1_le_cap_cov_any hN lam hτ hφ hα_nonneg hl) hψ hlevel

/-- **Theorem S2' (Measurable projection / sub-span coordinate map):**
If `proj : Ω → (Fin N → ℝ)` extracts the sub-span sufficient statistics from the full-year data `Ω`
with pushforward laws `P₀.map proj = fStatNull1 N` and `P₁.map proj = fStatMixture1 N lam`, then any
test `ψ ∘ proj` using only the sub-span statistics satisfies the capped ceiling. -/
theorem fStat1_subspan_map_cap_cov
    {Ω : Type*} [MeasurableSpace Ω] {P₀ P₁ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    {proj : Ω → (Fin N → ℝ)} (hproj : Measurable proj)
    (hmap0 : P₀.map proj = fStatNull1 N) (hmap1 : P₁.map proj = fStatMixture1 N lam)
    {ψ : (Fin N → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ ω, ψ (proj ω) ∂P₀ ≤ α) :
    ∫ ω, ψ (proj ω) ∂P₁ ≤ chiSq4CapCovBoundAny N lam α τ := by
  have h0 : ∫ x, ψ x ∂(fStatNull1 N) = ∫ ω, ψ (proj ω) ∂P₀ := by
    rw [← hmap0, integral_map hproj.aemeasurable hψ.measurable.aestronglyMeasurable]
  have h1 : ∫ x, ψ x ∂(fStatMixture1 N lam) = ∫ ω, ψ (proj ω) ∂P₁ := by
    rw [← hmap1, integral_map hproj.aemeasurable hψ.measurable.aestronglyMeasurable]
  rw [← h1]
  exact integral_test_fStat1_le_cap_cov_any hN lam hτ hψ hα_nonneg (h0.symm ▸ hlevel)

section SubSigmaAlgebra

/-- **Theorem S3 (Sub-σ-algebra restriction + garbling + capped ceiling):**
Let `(Ω, m₀)` be the full observation space with laws `(P₀, P₁)`, and let `m ≤ m₀` be the
sub-σ-algebra of sub-span observations. If the trimmed experiment `(P₀.trim hm, P₁.trim hm)` is
a garbling of `(fStatNull1 N, fStatMixture1 N lam)`, then every `m`-measurable test `φ` on `Ω`
of full-space level `≤ α` has full-space power bounded by `chiSq4CapCovBoundAny N lam α τ`. -/
theorem fStat1_subspan_trim_cap_cov
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P₀ P₁ : @Measure Ω m₀} [@IsProbabilityMeasure Ω m₀ P₀] [@IsProbabilityMeasure Ω m₀ P₁]
    {N : ℕ} (hN : 0 < N) (lam : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgarb : @TauCeti.IsGarbling Bool (Fin N → ℝ) Ω _ m
      (Bool.rec (fStatNull1 N) (fStatMixture1 N lam))
      (Bool.rec (P₀.trim hm) (P₁.trim hm)))
    {φ : Ω → ℝ} (hφ : @TauCeti.IsStatisticalTest Ω m φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ ω, φ ω ∂P₀ ≤ α) :
    ∫ ω, φ ω ∂P₁ ≤ chiSq4CapCovBoundAny N lam α τ := by
  have hφm : Measurable[m] φ := ((@TauCeti.isStatisticalTest_iff Ω m φ).mp hφ).1
  have hφsm : StronglyMeasurable[m] φ := by
    let _ : MeasurableSpace Ω := m
    exact hφm.stronglyMeasurable
  have h0 : ∫ ω, φ ω ∂P₀ = @integral Ω ℝ _ _ m (P₀.trim hm) φ :=
    integral_trim hm hφsm
  have h1 : ∫ ω, φ ω ∂P₁ = @integral Ω ℝ _ _ m (P₁.trim hm) φ :=
    integral_trim hm hφsm
  rw [h1]
  exact @fStat1_subspan_garbling_cap_cov Ω m N hN lam τ hτ (P₀.trim hm) (P₁.trim hm)
    hgarb φ hφ α hα_nonneg (h0 ▸ hlevel)

/-- **Theorem S3' (Population-averaged sub-span ceiling impossibility — sub-σ-algebra form):**
If the sub-span trimmed experiment `(P₀.trim hm, (P₁ c).trim hm)` is a garbling of the `N`-cell
`χ²_4` sub-span model at SNR `popLam ρ₂' c` for every inclination `c ∈ (0, 1]`, and profile `B`
certifies `∫ c in (0, 1], B c < β_target` via `chiSq4CapCovBoundAny`, then NO `m`-measurable test
`φ` (using only the sub-span data) of level `≤ α` can achieve population power `≥ β_target`. -/
theorem fStat1_subspan_trim_population_impossibility
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P₀ : @Measure Ω m₀} [@IsProbabilityMeasure Ω m₀ P₀]
    {P₁ : ℝ → @Measure Ω m₀} [∀ c, @IsProbabilityMeasure Ω m₀ (P₁ c)]
    {N : ℕ} (hN : 0 < N) (ρ₂' : ℝ≥0)
    (hgarb : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      @TauCeti.IsGarbling Bool (Fin N → ℝ) Ω _ m
        (Bool.rec (fStatNull1 N) (fStatMixture1 N (popLam ρ₂' c)))
        (Bool.rec (P₀.trim hm) ((P₁ c).trim hm)))
    {φ : Ω → ℝ} (hφ : @TauCeti.IsStatisticalTest Ω m φ)
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ ω, φ ω ∂P₀ ≤ α)
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioc (0 : ℝ) 1) volume)
    (hB_nonneg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B c)
    (hB : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBoundAny N (popLam ρ₂' c) α τ ≤ B c)
    (hcert : ∫ c in Set.Ioc (0 : ℝ) 1, B c < β_target) :
    ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)) <
      ENNReal.ofReal β_target := by
  have hφ_m₀ : @TauCeti.IsStatisticalTest Ω m₀ φ := by
    have hpair := (@TauCeti.isStatisticalTest_iff Ω m φ).mp hφ
    exact @TauCeti.IsStatisticalTest.mk Ω m₀ φ (hpair.1.mono hm le_rfl) hpair.2
  have hpt : ∀ c ∈ Set.Ioc (0 : ℝ) 1, ∫ ω, φ ω ∂(P₁ c) ≤ B c := by
    intro c hc
    rcases hB c hc with h1 | ⟨τ, hτ, hτB⟩
    · calc ∫ ω, φ ω ∂(P₁ c)
          ≤ ∫ _, (1 : ℝ) ∂(P₁ c) :=
            integral_mono (hφ_m₀.integrable _) (integrable_const 1) hφ_m₀.le_one
        _ = 1 := by simp
        _ ≤ B c := h1
    · exact (fStat1_subspan_trim_cap_cov hm hN (popLam ρ₂' c) hτ (hgarb c hc)
        hφ hα_nonneg hlevel).trans hτB
  have hle : ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)) ≤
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

/-- **Theorem S3'' (Finite-bin certificate for sub-span population impossibility):** -/
theorem fStat1_subspan_trim_population_impossibility_bins
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P₀ : @Measure Ω m₀} [@IsProbabilityMeasure Ω m₀ P₀]
    {P₁ : ℝ → @Measure Ω m₀} [∀ c, @IsProbabilityMeasure Ω m₀ (P₁ c)]
    {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (ρ₂' : ℝ≥0)
    (hgarb : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      @TauCeti.IsGarbling Bool (Fin N → ℝ) Ω _ m
        (Bool.rec (fStatNull1 N) (fStatMixture1 N (popLam ρ₂' c)))
        (Bool.rec (P₀.trim hm) ((P₁ c).trim hm)))
    {φ : Ω → ℝ} (hφ : @TauCeti.IsStatisticalTest Ω m φ)
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ ω, φ ω ∂P₀ ≤ α)
    (b : Fin K → ℝ) (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb : ∀ k : Fin K, ∀ c ∈ Set.Ioc ((k.val : ℝ) / K) (((k.val + 1 : ℕ) : ℝ) / K),
      1 ≤ b k ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBoundAny N (popLam ρ₂' c) α τ ≤ b k)
    (hcert : ((K : ℝ)⁻¹ * ∑ k : Fin K, b k) < β_target) :
    ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)) <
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
    exact (integrable_const (b k)).indicator (hbin_meas k)
  have hB_nonneg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B c := fun c _ =>
    Finset.sum_nonneg fun k _ => by
      by_cases hc : c ∈ bin k <;> simp [hc, hb_nonneg k]
  have hB_pt : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ : ℝ, 0 ≤ τ ∧ chiSq4CapCovBoundAny N (popLam ρ₂' c) α τ ≤ B c := by
    intro c hc
    have hKc_pos : 0 < c * K := mul_pos hc.1 hKpos
    have hKc_le : c * K ≤ K := by nlinarith [hc.2]
    let idx : ℕ := Nat.ceil (c * K) - 1
    have hceil_pos : 1 ≤ Nat.ceil (c * K) := Nat.succ_le_of_lt (Nat.ceil_pos.2 hKc_pos)
    have hceil_le : Nat.ceil (c * K) ≤ K := Nat.ceil_le.2 hKc_le
    have hidx_lt : idx < K := by omega
    let k₀ : Fin K := ⟨idx, hidx_lt⟩
    have hidx1 : idx + 1 = Nat.ceil (c * K) := Nat.sub_add_cancel hceil_pos
    have hc_mem : c ∈ bin k₀ := by
      dsimp only [bin, k₀]
      constructor
      · rw [div_lt_iff₀ hKpos]
        by_contra hge
        have hle : Nat.ceil (c * K) ≤ idx := Nat.ceil_le.2 (not_lt.1 hge)
        omega
      · rw [le_div_iff₀ hKpos, hidx1]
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
      (integrable_const (b k)).indicator (hbin_meas k)]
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
  exact fStat1_subspan_trim_population_impossibility hm hN ρ₂' hgarb hφ hα_nonneg hlevel
    hB_int hB_nonneg hB_pt hcert

end SubSigmaAlgebra

/-! ### Part 3: Adaptive Sequential Stopping-Time Lower Bound (`E₀[τ] ≤ C`) -/

/-- Halted test at checkpoint `m`: agrees with `φ` if the algorithm stops by sample `m` (`τ ≤ m`),
and outputs `1` (alarm) immediately if the algorithm attempts to read past sample `m` (`m < τ`). -/
def haltedTest {Ω : Type*} (τ : Ω → ℕ) (φ : Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  if τ ω ≤ m then φ ω else 1

theorem haltedTest_eq_indicator_add {Ω : Type*} (τ : Ω → ℕ) (φ : Ω → ℝ) (m : ℕ) :
    haltedTest τ φ m =
      fun ω => Set.indicator {ω | τ ω ≤ m} φ ω + Set.indicator {ω | m < τ ω} (fun _ => (1 : ℝ)) ω := by
  ext ω
  dsimp only [haltedTest]
  by_cases h : τ ω ≤ m
  · have hn : ¬ m < τ ω := not_lt.2 h
    simp [h, hn]
  · have hlt : m < τ ω := not_le.1 h
    simp [h, hlt]

theorem haltedTest_ge {Ω : Type*} (τ : Ω → ℕ) {φ : Ω → ℝ} (hφ_le : ∀ ω, φ ω ≤ 1)
    (m : ℕ) (ω : Ω) : φ ω ≤ haltedTest τ φ m ω := by
  dsimp only [haltedTest]
  split_ifs
  · exact le_rfl
  · exact hφ_le ω

theorem haltedTest_le_add {Ω : Type*} (τ : Ω → ℕ) {φ : Ω → ℝ} (hφ_nn : ∀ ω, 0 ≤ φ ω)
    (m : ℕ) (ω : Ω) :
    haltedTest τ φ m ω ≤ φ ω + Set.indicator {ω | m < τ ω} (fun _ => (1 : ℝ)) ω := by
  dsimp only [haltedTest]
  split_ifs with h
  · have hn : ¬ m < τ ω := not_lt.2 h
    simp [hn]
  · have hlt : m < τ ω := not_le.1 h
    simp [hlt, hφ_nn ω]

/-- `haltedTest τ φ m` is a genuine `Fm`-measurable statistical test whenever `τ` is an
`F`-stopping time and `φ` is `F_τ`-adapted. -/
theorem isStatisticalTest_haltedTest {Ω : Type*} {Fm : MeasurableSpace Ω}
    {τ : Ω → ℕ} {φ : Ω → ℝ} {m : ℕ}
    (hτ_stop : MeasurableSet[Fm] {ω | τ ω ≤ m})
    (hφ_mem : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hφ_adapt : Measurable[Fm] (Set.indicator {ω | τ ω ≤ m} φ)) :
    @TauCeti.IsStatisticalTest Ω Fm (haltedTest τ φ m) := by
  let _ : MeasurableSpace Ω := Fm
  have hcompl : MeasurableSet {ω | m < τ ω} := by
    have heq : {ω | m < τ ω} = {ω | τ ω ≤ m}ᶜ := by
      ext ω; simp [not_le]
    rw [heq]
    exact hτ_stop.compl
  refine TauCeti.IsStatisticalTest.mk ?_ fun ω => ?_
  · rw [haltedTest_eq_indicator_add]
    exact hφ_adapt.add (measurable_const.indicator hcompl)
  · dsimp only [haltedTest]
    split_ifs
    · exact hφ_mem ω
    · exact ⟨zero_le_one, le_rfl⟩

/-- Size bound for `haltedTest`: `E₀[φ̃_m] ≤ E₀[φ] + P₀(τ > m)`. -/
theorem integral_haltedTest_le {Ω : Type*} {Fm m₀ : MeasurableSpace Ω} (hFm : Fm ≤ m₀)
    {P₀ : @Measure Ω m₀} [@IsProbabilityMeasure Ω m₀ P₀]
    {τ : Ω → ℕ} {φ : Ω → ℝ} {m : ℕ}
    (hτ_stop : MeasurableSet[Fm] {ω | τ ω ≤ m})
    (hφ_mem : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : Measurable[m₀] φ)
    (hφ_adapt : Measurable[Fm] (Set.indicator {ω | τ ω ≤ m} φ)) :
    ∫ ω, haltedTest τ φ m ω ∂P₀ ≤ (∫ ω, φ ω ∂P₀) + P₀.real {ω | m < τ ω} := by
  have htest_m : @TauCeti.IsStatisticalTest Ω Fm (haltedTest τ φ m) :=
    isStatisticalTest_haltedTest hτ_stop hφ_mem hφ_adapt
  have hpair := (@TauCeti.isStatisticalTest_iff Ω Fm (haltedTest τ φ m)).mp htest_m
  have htest_m₀ : @TauCeti.IsStatisticalTest Ω m₀ (haltedTest τ φ m) :=
    @TauCeti.IsStatisticalTest.mk Ω m₀ (haltedTest τ φ m) (hpair.1.mono hFm le_rfl) hpair.2
  have hφ_test : @TauCeti.IsStatisticalTest Ω m₀ φ :=
    @TauCeti.IsStatisticalTest.mk Ω m₀ φ hφ_meas hφ_mem
  have hlt_meas : MeasurableSet[m₀] {ω | m < τ ω} := by
    have heq : {ω | m < τ ω} = {ω | τ ω ≤ m}ᶜ := by ext ω; simp [not_le]
    rw [heq]
    exact (hFm _ hτ_stop).compl
  have hind_int : Integrable (Set.indicator {ω | m < τ ω} (1 : Ω → ℝ)) P₀ :=
    (integrable_const (1 : ℝ)).indicator hlt_meas
  calc ∫ ω, haltedTest τ φ m ω ∂P₀
      ≤ ∫ ω, (φ ω + Set.indicator {ω | m < τ ω} (1 : Ω → ℝ) ω) ∂P₀ :=
        integral_mono (htest_m₀.integrable P₀) ((hφ_test.integrable P₀).add hind_int)
          fun ω => by simpa only [Pi.one_def] using haltedTest_le_add τ (fun ω => (hφ_mem ω).1) m ω
    _ = (∫ ω, φ ω ∂P₀) + ∫ ω, Set.indicator {ω | m < τ ω} (1 : Ω → ℝ) ω ∂P₀ :=
        integral_add (hφ_test.integrable P₀) hind_int
    _ = (∫ ω, φ ω ∂P₀) + P₀.real {ω | m < τ ω} := by
        rw [integral_indicator_one hlt_meas]

/-- **Per-checkpoint tail lower bound:** if every `Fm`-measurable test of size `≤ α + q` has
population power strictly below `β_target`, then any `F_τ`-adapted test `φ` of level `≤ α`
and population power `≥ β_target` must satisfy `q ≤ P₀(τ > m)`. -/
theorem stopping_tail_ge_of_subspan_impossibility
    {Ω : Type*} {Fm m₀ : MeasurableSpace Ω} (hFm : Fm ≤ m₀)
    {P₀ : @Measure Ω m₀} [@IsProbabilityMeasure Ω m₀ P₀]
    {P₁ : ℝ → @Measure Ω m₀} [∀ c, @IsProbabilityMeasure Ω m₀ (P₁ c)]
    {τ : Ω → ℕ} {φ : Ω → ℝ} {m : ℕ}
    (hτ_stop : MeasurableSet[Fm] {ω | τ ω ≤ m})
    (hφ_mem : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : Measurable[m₀] φ)
    (hφ_adapt : Measurable[Fm] (Set.indicator {ω | τ ω ≤ m} φ))
    {α q β_target : ℝ} (hα_nonneg : 0 ≤ α) (hq_nonneg : 0 ≤ q)
    (hlevel : ∫ ω, φ ω ∂P₀ ≤ α)
    (hpow : ENNReal.ofReal β_target ≤
      ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)))
    {N : ℕ} (hN : 0 < N) (ρ₂' : ℝ≥0)
    (hgarb : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      @TauCeti.IsGarbling Bool (Fin N → ℝ) Ω _ Fm
        (Bool.rec (fStatNull1 N) (fStatMixture1 N (popLam ρ₂' c)))
        (Bool.rec (P₀.trim hFm) ((P₁ c).trim hFm)))
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioc (0 : ℝ) 1) volume)
    (hB_nonneg : ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B c)
    (hB : ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B c ∨ ∃ τ_cap : ℝ, 0 ≤ τ_cap ∧
        chiSq4CapCovBoundAny N (popLam ρ₂' c) (α + q) τ_cap ≤ B c)
    (hcert : ∫ c in Set.Ioc (0 : ℝ) 1, B c < β_target) :
    q ≤ P₀.real {ω | m < τ ω} := by
  by_contra hlt
  have hle_q : P₀.real {ω | m < τ ω} ≤ q := le_of_not_ge hlt
  have hht_test : @TauCeti.IsStatisticalTest Ω Fm (haltedTest τ φ m) :=
    isStatisticalTest_haltedTest hτ_stop hφ_mem hφ_adapt
  have hht_level : ∫ ω, haltedTest τ φ m ω ∂P₀ ≤ α + q := by
    have h1 := integral_haltedTest_le hFm (P₀ := P₀) hτ_stop hφ_mem hφ_meas hφ_adapt
    linarith
  have himp := fStat1_subspan_trim_population_impossibility hFm hN ρ₂' hgarb
    hht_test (add_nonneg hα_nonneg hq_nonneg) hht_level hB_int hB_nonneg hB hcert
  have hht_pow : ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)) ≤
      ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, haltedTest τ φ m ω ∂(P₁ c)) := by
    refine lintegral_mono fun c => ENNReal.ofReal_le_ofReal ?_
    have hpair := (@TauCeti.isStatisticalTest_iff Ω Fm (haltedTest τ φ m)).mp hht_test
    have hht_m₀ : @TauCeti.IsStatisticalTest Ω m₀ (haltedTest τ φ m) :=
      @TauCeti.IsStatisticalTest.mk Ω m₀ (haltedTest τ φ m) (hpair.1.mono hFm le_rfl) hpair.2
    have hφ_m₀ : @TauCeti.IsStatisticalTest Ω m₀ φ :=
      @TauCeti.IsStatisticalTest.mk Ω m₀ φ hφ_meas hφ_mem
    exact integral_mono (hφ_m₀.integrable (P₁ c)) (hht_m₀.integrable (P₁ c))
      fun ω => haltedTest_ge τ (fun ω => (hφ_mem ω).2) m ω
  exact not_lt.2 (hpow.trans hht_pow) himp

/-- Exact discrete layer-cake identity for any bounded `ℕ`-valued random variable `τ ≤ M`:
`E₀[τ] = ∑_{m < M} P₀(τ > m)`. -/
theorem integral_nat_eq_sum_tail
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {τ : Ω → ℕ} {M : ℕ} (hτ_meas : Measurable τ) (hτ_le : ∀ ω, τ ω ≤ M) :
    ∫ ω, (τ ω : ℝ) ∂P₀ = ∑ m ∈ Finset.range M, P₀.real {ω | m < τ ω} := by
  have hpoint : (fun ω => (τ ω : ℝ)) =
      fun ω => ∑ m ∈ Finset.range M, Set.indicator {ω | m < τ ω} (fun _ => (1 : ℝ)) ω := by
    ext ω
    have hfilter : (Finset.range M).filter (fun m => m < τ ω) = Finset.range (τ ω) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hτ_le ω), h⟩⟩
    calc (τ ω : ℝ)
        = ∑ _m ∈ Finset.range (τ ω), (1 : ℝ) := by simp
      _ = ∑ _m ∈ (Finset.range M).filter (fun m => m < τ ω), (1 : ℝ) := by rw [hfilter]
      _ = ∑ m ∈ Finset.range M, if m < τ ω then (1 : ℝ) else 0 := by rw [Finset.sum_filter]
      _ = ∑ m ∈ Finset.range M, Set.indicator {ω | m < τ ω} (fun _ => (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h : m < τ ω <;> simp [h]
  have hset_meas (m : ℕ) : MeasurableSet {ω | m < τ ω} :=
    measurableSet_lt measurable_const hτ_meas
  rw [hpoint, integral_finsetSum (Finset.range M) fun m _ =>
    (integrable_const (1 : ℝ)).indicator (hset_meas m)]
  refine Finset.sum_congr rfl fun m _ => integral_indicator_one (hset_meas m)

/-- Helper: telescoping sum of a function on `Finset.range (sched (Fin.last K))` along any
monotone schedule `sched : Fin (K + 1) → ℕ` starting at `0`. -/
private theorem sum_range_eq_sum_Ico {K : ℕ} (f : ℕ → ℝ) :
    ∀ (sched : Fin (K + 1) → ℕ), sched 0 = 0 → Monotone sched →
      ∑ m ∈ Finset.range (sched (Fin.last K)), f m =
        ∑ j : Fin K, ∑ m ∈ Finset.Ico (sched j.castSucc) (sched j.succ), f m := by
  induction K with
  | zero =>
    intro sched h0 _
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, h0]
    simp
  | succ K ih =>
    intro sched h0 hmono
    let sched' : Fin (K + 1) → ℕ := fun i => sched i.castSucc
    have h0' : sched' 0 = 0 := h0
    have hmono' : Monotone sched' := fun i j hij => hmono (Fin.castSucc_le_castSucc_iff.2 hij)
    have hle : sched (Fin.last K).castSucc ≤ sched (Fin.last (K + 1)) := by
      refine hmono ?_
      exact Fin.le_last _
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∑ m ∈ Finset.range (sched (Fin.last (K + 1))), f m =
        (∑ m ∈ Finset.range (sched (Fin.last K).castSucc), f m) +
          ∑ m ∈ Finset.Ico (sched (Fin.last K).castSucc) (sched (Fin.last (K + 1))), f m :=
      (Finset.sum_range_add_sum_Ico f hle).symm
    rw [hsplit]
    have hih := ih sched' h0' hmono'
    dsimp only [sched'] at hih
    rw [hih]
    rfl

/-- Finite-grid lower bound on `E₀[τ]` from checkpoint tail lower bounds `q j ≤ P₀(τ > sched (j+1))`. -/
theorem expected_stopping_time_ge_grid
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {τ : Ω → ℕ} {M : ℕ} (hτ_meas : Measurable τ) (hτ_le : ∀ ω, τ ω ≤ M)
    {K : ℕ} (sched : Fin (K + 1) → ℕ)
    (hsched_zero : sched 0 = 0) (hsched_mono : Monotone sched) (hsched_le : sched (Fin.last K) ≤ M)
    (q : Fin K → ℝ) (hq : ∀ j : Fin K, q j ≤ P₀.real {ω | sched j.succ < τ ω}) :
    ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j ≤
      ∫ ω, (τ ω : ℝ) ∂P₀ := by
  rw [integral_nat_eq_sum_tail hτ_meas hτ_le]
  have hsub : Finset.range (sched (Fin.last K)) ⊆ Finset.range M :=
    Finset.range_mono hsched_le
  have h1 : ∑ m ∈ Finset.range (sched (Fin.last K)), P₀.real {ω | m < τ ω} ≤
      ∑ m ∈ Finset.range M, P₀.real {ω | m < τ ω} :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => measureReal_nonneg
  refine le_trans ?_ h1
  rw [sum_range_eq_sum_Ico (fun m => P₀.real {ω | m < τ ω}) sched hsched_zero hsched_mono]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm : ∀ m ∈ Finset.Ico (sched j.castSucc) (sched j.succ),
      q j ≤ P₀.real {ω | m < τ ω} := by
    intro m hm
    have hlt : m < sched j.succ := (Finset.mem_Ico.1 hm).2
    refine (hq j).trans ?_
    exact measureReal_mono (fun ω (hω : sched j.succ < τ ω) => lt_trans hlt hω) (measure_ne_top _ _)
  calc ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j
      = ∑ _m ∈ Finset.Ico (sched j.castSucc) (sched j.succ), q j := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Ico (sched j.castSucc) (sched j.succ), P₀.real {ω | m < τ ω} :=
        Finset.sum_le_sum hterm

/-- Measurability of a stopping time `τ : Ω → ℕ` in `m₀` follows automatically from
`∀ m, MeasurableSet[F m] {ω | τ ω ≤ m}` and `∀ m, F m ≤ m₀`. -/
theorem measurable_of_stopping_time {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ m, F m ≤ m₀)
    {τ : Ω → ℕ} (hτ_stop : ∀ m, MeasurableSet[F m] {ω | τ ω ≤ m}) :
    Measurable τ := by
  intro s _
  have hs : τ ⁻¹' s = ⋃ n ∈ s, τ ⁻¹' {n} := by ext ω; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ => ?_
  cases n with
  | zero =>
    have heq : τ ⁻¹' {0} = {ω | τ ω ≤ 0} := by ext ω; simp
    rw [heq]
    exact hF 0 _ (hτ_stop 0)
  | succ k =>
    have heq : τ ⁻¹' {k + 1} = {ω | τ ω ≤ k + 1} \ {ω | τ ω ≤ k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [heq]
    exact (hF (k + 1) _ (hτ_stop (k + 1))).diff (hF k _ (hτ_stop k))

/-- **Theorem S4 (End-to-End Sequential Sub-Span Expected-Cost Lower Bound):**
Any adaptive sequential stopping-time test `(τ, φ)` of level `≤ α` achieving population power
`≥ β_target` must satisfy `E₀[τ] ≥ ∑_j (m_{j+1} - m_j) * q_j`, where each checkpoint `m_{j+1}`
is certified impossible at inflated level `α + q_j` by the unified capped second-moment bound. -/
theorem sequential_subspan_expected_cost_lower_bound
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {P₁ : ℝ → Measure Ω} [∀ c, IsProbabilityMeasure (P₁ c)]
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ m, F m ≤ m₀)
    {τ : Ω → ℕ} {M : ℕ} (hτ_le : ∀ ω, τ ω ≤ M)
    (hτ_stop : ∀ m, MeasurableSet[F m] {ω | τ ω ≤ m})
    {φ : Ω → ℝ} (hφ_mem : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1)
    (hφ_meas : Measurable φ)
    (hφ_adapt : ∀ m, Measurable[F m] (Set.indicator {ω | τ ω ≤ m} φ))
    {α β_target : ℝ} (hα_nonneg : 0 ≤ α)
    (hlevel : ∫ ω, φ ω ∂P₀ ≤ α)
    (hpow : ENNReal.ofReal β_target ≤
      ∫⁻ c in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (∫ ω, φ ω ∂(P₁ c)))
    {K : ℕ} (sched : Fin (K + 1) → ℕ)
    (hsched_zero : sched 0 = 0) (hsched_mono : Monotone sched) (hsched_le : sched (Fin.last K) ≤ M)
    (N_cell : Fin K → ℕ) (hN : ∀ j, 0 < N_cell j)
    (ρ₂_sub : Fin K → ℝ≥0)
    (hgarb : ∀ j : Fin K, ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      @TauCeti.IsGarbling Bool (Fin (N_cell j) → ℝ) Ω _ (F (sched j.succ))
        (Bool.rec (fStatNull1 (N_cell j)) (fStatMixture1 (N_cell j) (popLam (ρ₂_sub j) c)))
        (Bool.rec (P₀.trim (hF (sched j.succ))) ((P₁ c).trim (hF (sched j.succ)))))
    (q : Fin K → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j)
    (B : Fin K → ℝ → ℝ)
    (hB_int : ∀ j, IntegrableOn (B j) (Set.Ioc (0 : ℝ) 1) volume)
    (hB_nonneg : ∀ j, ∀ c ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ B j c)
    (hB : ∀ j, ∀ c ∈ Set.Ioc (0 : ℝ) 1,
      1 ≤ B j c ∨ ∃ τ_cap : ℝ, 0 ≤ τ_cap ∧
        chiSq4CapCovBoundAny (N_cell j) (popLam (ρ₂_sub j) c) (α + q j) τ_cap ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Ioc (0 : ℝ) 1, B j c < β_target) :
    ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j ≤
      ∫ ω, (τ ω : ℝ) ∂P₀ := by
  have hτ_meas : Measurable τ := measurable_of_stopping_time F hF hτ_stop
  refine expected_stopping_time_ge_grid hτ_meas hτ_le sched hsched_zero hsched_mono hsched_le q ?_
  intro j
  exact stopping_tail_ge_of_subspan_impossibility (hF (sched j.succ))
    (hτ_stop (sched j.succ)) hφ_mem hφ_meas (hφ_adapt (sched j.succ))
    hα_nonneg (hq_nonneg j) hlevel hpow (hN j) (ρ₂_sub j) (hgarb j)
    (hB_int j) (hB_nonneg j) (hB j) (hcert j)

/-! ### Part 4: Discrete Contiguous-Span Metric Optimality (Non-Contiguous Subsets) -/

/-- Any strictly increasing sequence `k : Fin M → ℕ` satisfies `k i + (j - i) ≤ k j` for `i ≤ j`. -/
theorem strictMono_nat_add_le {M : ℕ} {k : Fin M → ℕ} (hk : StrictMono k)
    {i j : Fin M} (hij : i ≤ j) : k i + (j.val - i.val) ≤ k j := by
  have haux : ∀ n : ℕ, ∀ (hi : i.val + n < M),
      k i + n ≤ k ⟨i.val + n, hi⟩ := by
    intro n
    induction n with
    | zero => intro hi; simp
    | succ n ih =>
      intro hi
      have hi' : i.val + n < M := by omega
      have hprev := ih hi'
      have hlt : k ⟨i.val + n, hi'⟩ < k ⟨i.val + (n + 1), hi⟩ :=
        hk (show (⟨i.val + n, hi'⟩ : Fin M) < ⟨i.val + (n + 1), hi⟩ by
          change i.val + n < i.val + (n + 1); omega)
      omega
  have hfin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin M) = j := by
    ext
    dsimp
    omega
  have h := haux (j.val - i.val) (by omega)
  rwa [hfin] at h

/-- **Theorem S5a:** Every pairwise gap `k j - k i` of a strictly increasing discrete sample
subset is at least the contiguous gap `j - i`. -/
theorem strictMono_nat_sub_ge {M : ℕ} {k : Fin M → ℕ} (hk : StrictMono k)
    {i j : Fin M} (hij : i ≤ j) :
    (j.val - i.val : ℕ) ≤ k j - k i := by
  have h := strictMono_nat_add_le hk hij
  omega

/-- Real-valued squared pairwise gap lower bound `((j : ℝ) - (i : ℝ))² ≤ ((k j : ℝ) - (k i : ℝ))²`. -/
theorem strictMono_real_sq_sub_ge {M : ℕ} {k : Fin M → ℕ} (hk : StrictMono k) (i j : Fin M) :
    ((j.val : ℝ) - (i.val : ℝ)) ^ 2 ≤ ((k j : ℝ) - (k i : ℝ)) ^ 2 := by
  rcases le_total i j with hij | hji
  · have hsub := strictMono_nat_sub_ge hk hij
    have hk_le : k i ≤ k j := hk.monotone hij
    have hcast : ((j.val : ℝ) - (i.val : ℝ)) ≤ ((k j : ℝ) - (k i : ℝ)) := by
      have h1 : ((j.val - i.val : ℕ) : ℝ) ≤ ((k j - k i : ℕ) : ℝ) := by exact_mod_cast hsub
      rw [Nat.cast_sub (Fin.le_def.1 hij), Nat.cast_sub hk_le] at h1
      exact h1
    have hnn : 0 ≤ (j.val : ℝ) - (i.val : ℝ) := by
      have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Fin.le_def.1 hij
      linarith
    nlinarith
  · have hsub := strictMono_nat_sub_ge hk hji
    have hk_le : k j ≤ k i := hk.monotone hji
    have hcast : ((i.val : ℝ) - (j.val : ℝ)) ≤ ((k i : ℝ) - (k j : ℝ)) := by
      have h1 : ((i.val - j.val : ℕ) : ℝ) ≤ ((k i - k j : ℕ) : ℝ) := by exact_mod_cast hsub
      rw [Nat.cast_sub (Fin.le_def.1 hji), Nat.cast_sub hk_le] at h1
      exact h1
    have hnn : 0 ≤ (i.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Fin.le_def.1 hji
      linarith
    nlinarith

/-- **Theorem S5b (Contiguous span minimizes 1D sample variance / coherent frequency metric `G₁₁`):** -/
theorem sampleVariance_ge_contig {M : ℕ} {k : Fin M → ℕ} (hk : StrictMono k) :
    ∑ i : Fin M, ∑ j : Fin M, ((j.val : ℝ) - (i.val : ℝ)) ^ 2 ≤
      ∑ i : Fin M, ∑ j : Fin M, ((k j : ℝ) - (k i : ℝ)) ^ 2 :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => strictMono_real_sq_sub_ge hk i j

private theorem prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (le_trans hfa hga)

/-- **Theorem S5c (Contiguous span minimizes every `d`-dimensional Cauchy–Binet Vandermonde sum):**
By Cauchy–Binet, dividing by `M^(d+1)` yields `det Cov(t, t², ..., tᵈ)`, so a contiguous span
simultaneously minimizes `G₁₁`, `det G₁:₂`, and `det G₁:₃` among all non-adaptive `M`-sample
subsets. -/
theorem vandermonde_sq_sum_ge_contig {M d : ℕ} {k : Fin M → ℕ} (hk : StrictMono k) :
    ∑ idx : {f : Fin (d + 1) → Fin M // StrictMono f},
        ∏ p : {ab : Fin (d + 1) × Fin (d + 1) // ab.1 < ab.2},
          (((idx.val p.val.2).val : ℝ) - ((idx.val p.val.1).val : ℝ)) ^ 2 ≤
      ∑ idx : {f : Fin (d + 1) → Fin M // StrictMono f},
        ∏ p : {ab : Fin (d + 1) × Fin (d + 1) // ab.1 < ab.2},
          ((k (idx.val p.val.2) : ℝ) - (k (idx.val p.val.1) : ℝ)) ^ 2 := by
  classical
  refine Finset.sum_le_sum fun idx _ => ?_
  exact prod_le_prod_of_nonneg Finset.univ (fun p _ => sq_nonneg _)
    (fun p _ => strictMono_real_sq_sub_ge hk (idx.val p.val.1) (idx.val p.val.2))

end GWCeiling
