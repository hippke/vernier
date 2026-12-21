-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q11Sequential
import GWCeiling.Q12Monotone
import GWCeiling.Q13Ops

/-!
# Unconditional Theorems S1+ & S2 (Disjoint-Shell Additive DAG Bound)
# and Conditional Chirp-Bound Helpers (`GWCeiling.Q11`, `Q12`, `Q13`, `D1`)

Completes the Lean 4 formalisation of the shell-dual bound on top of `GWCeiling.Q11Sequential`,
`GWCeiling.Q12Monotone`, and `GWCeiling.Q13Ops`, incorporating all three referee refinements
from `the accompanying paper`:

1. **Pointwise-in-`c` interval packing** (`lintegral_Icc_le_bin_sum`): avoids any measurability
 assumption on `c ↦ π c`, matching `Q11.theoremP_expected_cost` exactly.
2. **Exact-mean Theorem P bounds** (`integral_test_cov_exact`, `theoremP_data_approx_exact`,
 `theoremP_data_approx_ge`): uses exact `√(p(1 - p))` for all `p ∈ [0, 1]` instead of `varCoeff`.
3. **Suffix-slack parameter `D_neg ≤ 0`** in `theoremS2_expected_cost`, matching the 160-bit
 `arb` certificates (`cert_S2_*.json`) directly.

Also proves the Q12 depth-monotonicity (`GWCeiling.Q12.certS2_mono_depth`,
`powerS2_lt_of_cert_region`) and Q13 RAM-operations (`GWCeiling.Q13.opsS2_power_lt`) corollaries
for Theorem S2, plus the conditional chirp-bound helpers (`GWCeiling.D1.triangle_le_gauss2`,
`GWCeiling.D1.laguerre_var_le_mu3`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace GWCeiling.Q11

open GWCeiling.Q10

/-! ### 1. Exact-mean Cauchy–Schwarz and Theorem P upper/lower bounds -/

/-- Exact-mean covariance bound for any statistical test `φ : X → [0, 1]` with `p = E₀[φ]`:
`|E₀[g φ] - p · E₀[g]| ≤ √(p(1 - p)) · √Var₀(g)` for all `p ∈ [0, 1]` (without capping at `1/2`). -/
theorem integral_test_cov_exact
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {g : X → ℝ} (hg_meas : Measurable g) (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    let p := ∫ x, φ x ∂P₀
    let μg := ∫ x, g x ∂P₀
    |∫ x, g x * φ x ∂P₀ - p * μg| ≤
      Real.sqrt (p * (1 - p)) * Real.sqrt (∫ x, (g x - μg) ^ 2 ∂P₀) := by
  intro p μg
  have hg_intble : Integrable g P₀ := integrable_of_integrable_sq hg_meas hg_sq
  have hφ_intble : Integrable φ P₀ := hφ.integrable P₀
  have hp0 : 0 ≤ p := integral_nonneg hφ.nonneg
  have hp1 : p ≤ 1 := by
    calc p = ∫ x, φ x ∂P₀ := rfl
      _ ≤ ∫ _x, (1 : ℝ) ∂P₀ := integral_mono hφ_intble (integrable_const 1) hφ.le_one
      _ = 1 := by simp
  have hp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.2 hp1)
  have hV_nn : 0 ≤ ∫ x, (g x - μg) ^ 2 ∂P₀ := integral_nonneg fun x => sq_nonneg _
  have hcov_eq : ∫ x, g x * φ x ∂P₀ - p * μg = ∫ x, (φ x - p) * (g x - μg) ∂P₀ := by
    have h1 : Integrable (fun x => φ x * g x) P₀ := hφ.integrable_mul hg_intble
    have h2 : Integrable (fun x => φ x * μg) P₀ := hφ_intble.mul_const μg
    have h3 : Integrable (fun x => p * g x) P₀ := hg_intble.const_mul p
    have h4 : Integrable (fun x => p * μg) P₀ := integrable_const _
    have h12 : Integrable (fun x => φ x * g x - φ x * μg) P₀ := h1.sub h2
    have h123 : Integrable (fun x => φ x * g x - φ x * μg - p * g x) P₀ := h12.sub h3
    have hexp : (fun x => (φ x - p) * (g x - μg)) =
        fun x => ((φ x * g x - φ x * μg) - p * g x) + p * μg := by
      ext x; ring
    rw [hexp, integral_add h123 h4, integral_sub h12 h3,
      integral_sub h1 h2, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hcomm : ∫ x, φ x * g x ∂P₀ = ∫ x, g x * φ x ∂P₀ :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hcomm]
    dsimp only [p, μg]
    ring
  have hφ_sq : Integrable (fun x => φ x ^ 2) P₀ := by
    refine hφ_intble.mono' (hφ.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hφ.nonneg x, hφ.le_one x]
  have hφ_sub_lin : Integrable (fun x => φ x ^ 2 - (2 * p) * φ x) P₀ :=
    hφ_sq.sub (hφ_intble.const_mul (2 * p))
  have hg_sub_lin : Integrable (fun x => g x ^ 2 - (2 * μg) * g x) P₀ :=
    hg_sq.sub (hg_intble.const_mul (2 * μg))
  have hu2 : Integrable (fun x => (φ x - p) ^ 2) P₀ := by
    have hexp : (fun x => (φ x - p) ^ 2) = fun x => (φ x ^ 2 - (2 * p) * φ x) + p ^ 2 := by
      ext x; ring
    rw [hexp]
    exact hφ_sub_lin.add (integrable_const _)
  have hv2 : Integrable (fun x => (g x - μg) ^ 2) P₀ := by
    have hexp : (fun x => (g x - μg) ^ 2) = fun x => (g x ^ 2 - (2 * μg) * g x) + μg ^ 2 := by
      ext x; ring
    rw [hexp]
    exact hg_sub_lin.add (integrable_const _)
  have hvar_φ : ∫ x, (φ x - p) ^ 2 ∂P₀ ≤ p * (1 - p) := by
    have hexp : (fun x => (φ x - p) ^ 2) = fun x => (φ x ^ 2 - (2 * p) * φ x) + p ^ 2 := by
      ext x; ring
    rw [hexp, integral_add hφ_sub_lin (integrable_const _),
      integral_sub hφ_sq (hφ_intble.const_mul (2 * p)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hφ2_le : ∫ x, φ x ^ 2 ∂P₀ ≤ p := by
      refine integral_mono hφ_sq hφ_intble fun x => ?_
      nlinarith [hφ.nonneg x, hφ.le_one x]
    dsimp only [p] at hφ2_le ⊢
    nlinarith
  have hCS := cauchy_schwarz_integral (hφ.measurable.sub measurable_const)
    (hg_meas.sub measurable_const) hu2 hv2
  have hCS_le : (∫ x, (φ x - p) * (g x - μg) ∂P₀) ^ 2 ≤
      p * (1 - p) * ∫ x, (g x - μg) ^ 2 ∂P₀ :=
    hCS.trans (mul_le_mul_of_nonneg_right hvar_φ hV_nn)
  rw [hcov_eq, ← Real.sqrt_mul hp_nn]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hCS_le)

/-- Exact-mean Theorem P upper bound from the data (C¹ bounded `h`):
uses `p = E₀[φ]` and `√(p(1-p))` directly instead of `varCoeff α`. -/
theorem theoremP_data_exact
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    {wt : Θ → ℝ} {U : Θ → T → Fin d → ℝ} {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}
    (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (hR : Reg h Bh Bd) (hh0 : ∀ x, 0 ≤ h x) (hcap : ∀ y, h y ≤ Lmix π y)
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    let p := ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ)
    mixPower dd wt U π φ ≤
      (1 - ∫ z, h z ∂(μn d)) + p * (∫ z, h z ∂(μn d)) +
        Real.sqrt (p * (1 - p)) * Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) := by
  intro p
  obtain ⟨hf0, hf_int, hf_one⟩ := fmix_props (π := π) hframe hw hw1
  rw [mixPower_eq hframe hw hw1 hφ]
  have hp_eq : p = ∫ z, φ z ∂(μn C) := size_eq hφ
  rw [hp_eq]
  set f := fmix dd wt U π
  set g := gfun wt U h (canon dd) 0
  have hf_meas : Measurable f := fmix_meas hframe wt
  have hg_meas : Measurable g := gfun_meas hR (canon_meas dd) 0
  have hg_sq : Integrable (fun ω => g ω ^ 2) (μn C) :=
    integrable_of_abs_le (hg_meas.pow_const 2) _ fun ω => abs_sq_le (gfun_bdd hR (canon dd) 0 ω)
  have hg_int : Integrable g (μn C) := integrable_of_integrable_sq hg_meas hg_sq
  have hg_le : ∀ ω, g ω ≤ f ω := fun ω => by
    unfold g gfun f fmix
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
    simp only [Pi.zero_apply, zero_add, tr_canon]
    exact hcap _
  have hmean : ∫ ω, g ω ∂(μn C) = ∫ z, h z ∂(μn d) :=
    theoremP_mean hw1 (canon dd) (canon_adapted dd) (canon_meas dd)
      (fun θ ω i j => hframe θ ω i j) hR
  have hV : ∫ ω, (g ω - ∫ ω', g ω' ∂(μn C)) ^ 2 ∂(μn C) ≤
      c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) :=
    theoremP_variance hw hw1 hc hF (canon dd) (canon_adapted dd) (canon_meas dd)
      (canon_inj dd) (fun θ ω i j => hframe θ ω i j) hR
  rw [integral_withDensity_ofReal_mul hf_meas hf0 φ]
  have hfg_int : Integrable (fun x => f x - g x) (μn C) := hf_int.sub hg_int
  have hterm1 : Integrable (fun x => (f x - g x) * φ x) (μn C) := by
    simpa only [mul_comm] using hφ.integrable_mul hfg_int
  have hterm2 : Integrable (fun x => g x * φ x) (μn C) := by
    simpa only [mul_comm] using hφ.integrable_mul hg_int
  have hsplit : ∫ x, f x * φ x ∂(μn C) =
      (∫ x, (f x - g x) * φ x ∂(μn C)) + ∫ x, g x * φ x ∂(μn C) := by
    rw [← integral_add hterm1 hterm2]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hbound1 : ∫ x, (f x - g x) * φ x ∂(μn C) ≤ 1 - ∫ ω, g ω ∂(μn C) := by
    calc ∫ x, (f x - g x) * φ x ∂(μn C)
        ≤ ∫ x, (f x - g x) ∂(μn C) := integral_mono hterm1 hfg_int fun x => by
          have h1 : 0 ≤ f x - g x := sub_nonneg.2 (hg_le x)
          nlinarith [hφ.le_one x]
      _ = 1 - ∫ ω, g ω ∂(μn C) := by rw [integral_sub hf_int hg_int, hf_one]
  have hcov := integral_test_cov_exact hg_meas hg_sq hφ
  have hcov_up : ∫ x, g x * φ x ∂(μn C) - (∫ x, φ x ∂(μn C)) * ∫ ω, g ω ∂(μn C) ≤
      Real.sqrt ((∫ x, φ x ∂(μn C)) * (1 - ∫ x, φ x ∂(μn C))) *
        Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) :=
    (le_abs_self _).trans (hcov.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV)
      (Real.sqrt_nonneg _)))
  rw [hmean] at hbound1 hcov_up
  linarith

/-- Exact-mean Theorem P upper bound for non-smooth `h` through C¹ approximations. -/
theorem theoremP_data_approx_exact
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    {wt : Θ → ℝ} {U : Θ → T → Fin d → ℝ}
    (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {H0 E : ℝ}
    (happrox : ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix π y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) :
    let p := ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ)
    mixPower dd wt U π φ ≤ (1 - H0) + p * H0 + Real.sqrt (p * (1 - p)) * Real.sqrt (c * E) := by
  intro p
  have hp0 : 0 ≤ p := integral_nonneg fun x => hφ.nonneg _
  have hp1 : p ≤ 1 := by
    have h1 := size_eq (dd := dd) hφ
    rw [show p = ∫ z, φ z ∂(μn C) from h1]
    calc ∫ z, φ z ∂(μn C) ≤ ∫ _z, (1 : ℝ) ∂(μn C) :=
          integral_mono (hφ.integrable _) (integrable_const 1) hφ.le_one
      _ = 1 := by simp
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨h', Bh', Bd', hR, hh0, hcap, hmean, hgrad⟩ := happrox δ hδ
  have hP := theoremP_data_exact hw hw1 hc hF dd hframe π hR hh0 hcap hφ
  have hsq : Real.sqrt (c * ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d)) ≤ Real.sqrt (c * E) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgrad hc.le)
  have hv := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (p * (1 - p)))
  have h1 : (1 - ∫ z, h' z ∂(μn d)) + p * ∫ z, h' z ∂(μn d) ≤ (1 - H0) + p * H0 + δ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hmean), mul_nonneg hp0 hδ.le]
  linarith

/-- Exact-mean Theorem P **lower** bound from the data (C¹ bounded `h`), used on disjoint-shell
accept sub-tests in Theorem S2 (Referee item 4, fix #2):
`p * E[h] - √(p(1-p)) * √(c E|∇h|²) ≤ mixPower dd wt U π ψ`. -/
theorem theoremP_data_ge
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    {wt : Θ → ℝ} {U : Θ → T → Fin d → ℝ} {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}
    (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (hR : Reg h Bh Bd) (hcap : ∀ y, h y ≤ Lmix π y)
    {ψ : (Fin C → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    let p := ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ)
    p * (∫ z, h z ∂(μn d)) -
        Real.sqrt (p * (1 - p)) * Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) ≤
      mixPower dd wt U π ψ := by
  intro p
  obtain ⟨hf0, hf_int, -⟩ := fmix_props (π := π) hframe hw hw1
  rw [mixPower_eq hframe hw hw1 hψ]
  have hp_eq : p = ∫ z, ψ z ∂(μn C) := size_eq hψ
  rw [hp_eq]
  set f := fmix dd wt U π
  set g := gfun wt U h (canon dd) 0
  have hf_meas : Measurable f := fmix_meas hframe wt
  have hg_meas : Measurable g := gfun_meas hR (canon_meas dd) 0
  have hg_sq : Integrable (fun ω => g ω ^ 2) (μn C) :=
    integrable_of_abs_le (hg_meas.pow_const 2) _ fun ω => abs_sq_le (gfun_bdd hR (canon dd) 0 ω)
  have hg_int : Integrable g (μn C) := integrable_of_integrable_sq hg_meas hg_sq
  have hg_le : ∀ ω, g ω ≤ f ω := fun ω => by
    unfold g gfun f fmix
    refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
    simp only [Pi.zero_apply, zero_add, tr_canon]
    exact hcap _
  have hmean : ∫ ω, g ω ∂(μn C) = ∫ z, h z ∂(μn d) :=
    theoremP_mean hw1 (canon dd) (canon_adapted dd) (canon_meas dd)
      (fun θ ω i j => hframe θ ω i j) hR
  have hV : ∫ ω, (g ω - ∫ ω', g ω' ∂(μn C)) ^ 2 ∂(μn C) ≤
      c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d) :=
    theoremP_variance hw hw1 hc hF (canon dd) (canon_adapted dd) (canon_meas dd)
      (canon_inj dd) (fun θ ω i j => hframe θ ω i j) hR
  rw [integral_withDensity_ofReal_mul hf_meas hf0 ψ]
  have hle_int : ∫ x, g x * ψ x ∂(μn C) ≤ ∫ x, f x * ψ x ∂(μn C) := by
    refine integral_mono ?_ ?_ fun x => mul_le_mul_of_nonneg_right (hg_le x) (hψ.nonneg x)
    · simpa only [mul_comm] using hψ.integrable_mul hg_int
    · simpa only [mul_comm] using hψ.integrable_mul hf_int
  have hcov := integral_test_cov_exact hg_meas hg_sq hψ
  have hcov_lo : (∫ x, ψ x ∂(μn C)) * ∫ ω, g ω ∂(μn C) - ∫ x, g x * ψ x ∂(μn C) ≤
      Real.sqrt ((∫ x, ψ x ∂(μn C)) * (1 - ∫ x, ψ x ∂(μn C))) *
        Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) := by
    have h1 := (abs_le.1 hcov).1
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV)
      (Real.sqrt_nonneg ((∫ x, ψ x ∂(μn C)) * (1 - ∫ x, ψ x ∂(μn C))))
    linarith
  rw [hmean] at hcov_lo
  linarith

/-- Exact-mean Theorem P **lower** bound for non-smooth `h` through C¹ approximations
(Referee item 4, fix #2). -/
theorem theoremP_data_approx_ge
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    {wt : Θ → ℝ} {U : Θ → T → Fin d → ℝ}
    (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    {ψ : (Fin C → ℝ) → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    {H0 E : ℝ}
    (happrox : ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix π y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) :
    let p := ∫ x, ψ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ)
    p * H0 - Real.sqrt (p * (1 - p)) * Real.sqrt (c * E) ≤ mixPower dd wt U π ψ := by
  intro p
  have hp0 : 0 ≤ p := integral_nonneg fun x => hψ.nonneg _
  have hp1 : p ≤ 1 := by
    have h1 := size_eq (dd := dd) hψ
    rw [show p = ∫ z, ψ z ∂(μn C) from h1]
    calc ∫ z, ψ z ∂(μn C) ≤ ∫ _z, (1 : ℝ) ∂(μn C) :=
          integral_mono (hψ.integrable _) (integrable_const 1) hψ.le_one
      _ = 1 := by simp
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨h', Bh', Bd', hR, -, hcap, hmean, hgrad⟩ := happrox δ hδ
  have hP := theoremP_data_ge hw hw1 hc hF dd hframe π hR hcap hψ
  have hsq : Real.sqrt (c * ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d)) ≤ Real.sqrt (c * E) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgrad hc.le)
  have hv := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (p * (1 - p)))
  have h1 : p * H0 ≤ p * ∫ z, h' z ∂(μn d) + δ := by
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 hmean), mul_nonneg (sub_nonneg.2 hp1) hδ.le]
  linarith

/-! ### 2. Exact lower bound on the null size of the halted test -/

/-- Companion to `integral_haltedTest_le`: since `haltedTest τ φ m = 1` on `{m < τ}` and
`∈ [0, 1]` everywhere, its null expectation is at least `P₀(τ > m)`.
Combined with `integral_haltedTest_le`, this pins `a_m := E₀[ψ_m] ∈ [q_m, min 1 (α + q_m)]`. -/
lemma integral_haltedTest_ge
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {τ : Ω → ℕ} {φ : Ω → ℝ} {m : ℕ}
    (hτm : MeasurableSet {ω | τ ω ≤ m})
    (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hφm : Measurable φ) :
    P₀.real {ω | m < τ ω} ≤ ∫ ω, haltedTest τ φ m ω ∂P₀ := by
  have hlt_meas : MeasurableSet {ω | m < τ ω} := by
    have heq : {ω | m < τ ω} = {ω | τ ω ≤ m}ᶜ := by ext ω; simp [not_le]
    rw [heq]; exact hτm.compl
  have hind_int : Integrable (Set.indicator {ω | m < τ ω} (fun _ => (1 : ℝ))) P₀ :=
    (integrable_const (1 : ℝ)).indicator hlt_meas
  have hht_meas : Measurable (haltedTest τ φ m) := by
    unfold haltedTest
    exact Measurable.ite hτm hφm measurable_const
  have hht_int : Integrable (haltedTest τ φ m) P₀ :=
    Integrable.of_bound (C := 1) hht_meas.aestronglyMeasurable (ae_of_all _ fun ω => by
      unfold haltedTest
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 ω)]; exact hφ1 ω
      · simp)
  rw [← integral_indicator_one hlt_meas]
  refine integral_mono hind_int hht_int fun ω => ?_
  unfold haltedTest
  by_cases h : τ ω ≤ m
  · have hn : ¬ m < τ ω := not_lt.2 h
    simp [h, hn, hφ0 ω]
  · have hlt : m < τ ω := not_le.1 h
    simp [h, hlt]

/-! ### 3. Concavity tangent of `p ↦ √(p(1 - p))` and coupled `(a, q)` bound -/

/-- Exact tangent upper bound for the concave function `p ↦ √(p * (1 - p))` on `[0, 1]` at any
interior knot `p₀ ∈ (0, 1)`. -/
lemma sqrt_concavity_le {p p₀ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1) :
    let v₀ := Real.sqrt (p₀ * (1 - p₀))
    let v₁ := (1 / 2 - p₀) / v₀
    Real.sqrt (p * (1 - p)) ≤ v₀ + v₁ * (p - p₀) := by
  intro v₀ v₁
  have hp01_pos : 0 < p₀ * (1 - p₀) := mul_pos hp₀_pos (sub_pos.2 hp₀_lt)
  have hv₀_pos : 0 < v₀ := Real.sqrt_pos.2 hp01_pos
  have hv₀_ne : v₀ ≠ 0 := hv₀_pos.ne'
  have hv₀_sq : v₀ ^ 2 = p₀ * (1 - p₀) := Real.sq_sqrt hp01_pos.le
  have hrhs_nn : 0 ≤ v₀ + v₁ * (p - p₀) := by
    have hnum : 0 ≤ p * (1 - p₀) + (1 - p) * p₀ := by nlinarith
    have heq : v₀ + v₁ * (p - p₀) = (p * (1 - p₀) + (1 - p) * p₀) / (2 * v₀) := by
      dsimp only [v₁]
      field_simp [hv₀_ne]
      nlinarith [hv₀_sq]
    rw [heq]
    exact div_nonneg hnum (by positivity)
  refine Real.sqrt_le_iff.2 ⟨hrhs_nn, ?_⟩
  have hdiff : (v₀ + v₁ * (p - p₀)) ^ 2 - p * (1 - p) = ((p - p₀) / (2 * v₀)) ^ 2 := by
    dsimp only [v₁]
    field_simp [hv₀_ne]
    nlinarith [hv₀_sq]
  nlinarith [sq_nonneg ((p - p₀) / (2 * v₀))]

/-- Exact concavity of `a ↦ √(a * (1 - a))` on `[0, 1]`, yielding a single-line affine upper bound
in `q` valid simultaneously for every `a ∈ [q, min 1 (α + q)]` and every tangent knot `a₀ ∈ (0, 1)`. -/
lemma coupled_tangent_le
    {α q a H₀ σ a₀ : ℝ}
    (hα : 0 ≤ α) (hq0 : 0 ≤ q) (ha_lo : q ≤ a) (ha_hi : a ≤ α + q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hH₀ : 0 ≤ H₀) (hσ : 0 ≤ σ)
    (ha₀_pos : 0 < a₀) (ha₀_lt : a₀ < 1) :
    let v₀ := Real.sqrt (a₀ * (1 - a₀))
    let v₁ := (1 / 2 - a₀) / v₀
    let s := H₀ + v₁ * σ
    let u := (1 - (1 - a₀) * H₀ + v₀ * σ) - s * a₀ + α * max s 0
    1 - (1 - a) * H₀ + Real.sqrt (a * (1 - a)) * σ ≤ u + s * q := by
  intro v₀ v₁ s u
  have hsq : Real.sqrt (a * (1 - a)) ≤ v₀ + v₁ * (a - a₀) :=
    sqrt_concavity_le ha0 ha1 ha₀_pos ha₀_lt
  have h1 : Real.sqrt (a * (1 - a)) * σ ≤ (v₀ + v₁ * (a - a₀)) * σ :=
    mul_le_mul_of_nonneg_right hsq hσ
  have h2 : 1 - (1 - a) * H₀ + (v₀ + v₁ * (a - a₀)) * σ =
      (1 - (1 - a₀) * H₀ + v₀ * σ) + s * (a - a₀) := by
    dsimp only [s]; ring
  have h3 : s * (a - a₀) ≤ -s * a₀ + α * max s 0 + s * q := by
    by_cases hs : 0 ≤ s
    · rw [max_eq_left hs]; nlinarith
    · push Not at hs
      rw [max_eq_right hs.le]; nlinarith
  dsimp only [u]
  linarith

/-! ### 4. Discrete Dual Engines over `ℝ` (`Fin K`) -/

/-- Exact telescoping sum over `Fin K`: `∑ r ∈ filter (j ≤ ·), (q r - q_{r+1}) = q j`. -/
private lemma sum_filter_ge_sub_next {K : ℕ} (q : Fin K → ℝ) (j : Fin K) :
    ∑ r ∈ univ.filter (j ≤ ·),
      (q r - if h : (r : ℕ) + 1 < K then q ⟨(r : ℕ) + 1, h⟩ else 0) = q j := by
  let qext : ℕ → ℝ := fun n => if h : n < K then q ⟨n, h⟩ else 0
  have hrew : ∑ r ∈ univ.filter (j ≤ ·),
      (q r - if h : (r : ℕ) + 1 < K then q ⟨(r : ℕ) + 1, h⟩ else 0) =
      ∑ k ∈ Finset.Ico (j : ℕ) K, (qext k - qext (k + 1)) := by
    refine Finset.sum_nbij (fun r : Fin K => (r : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      exact Finset.mem_Ico.2 ⟨hr, r.isLt⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk
      obtain ⟨hjk, hkK⟩ := Finset.mem_Ico.1 hk
      refine ⟨⟨k, hkK⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      exact hjk
    · intro r _
      simp only [qext, r.isLt, dite_true]
  rw [hrew]
  have htelesc : ∀ n : ℕ, (j : ℕ) ≤ n →
      ∑ k ∈ Finset.Ico (j : ℕ) n, (qext k - qext (k + 1)) = qext (j : ℕ) - qext n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      ring
  rw [htelesc K j.isLt.le]
  simp [qext, j.isLt]

/-- Exact Abel summation bound (allows signed `S j`!): if `q : Fin K → ℝ` is antitone and `≥ 0`,
and every prefix sum `∑_{j ≤ r} S j ≤ Λ * sched r.succ`, then
`∑ j, S j * q j ≤ Λ * ∑ j, (sched j.succ - sched j.castSucc) * q j`. -/
lemma abel_sum_bound
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (q S : Fin K → ℝ) (hq_anti : Antitone q) (hq_nonneg : ∀ j, 0 ≤ q j)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpref : ∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), S j ≤ Λ * (sched r.succ : ℝ)) :
    ∑ j : Fin K, S j * q j ≤
      Λ * ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j := by
  let dq : Fin K → ℝ := fun r => q r - if h : (r : ℕ) + 1 < K then q ⟨(r : ℕ) + 1, h⟩ else 0
  have hdq_nn : ∀ r : Fin K, 0 ≤ dq r := by
    intro r
    dsimp only [dq]
    split_ifs with h
    · exact sub_nonneg.2 (hq_anti (show r ≤ ⟨(r : ℕ) + 1, h⟩ by exact Nat.le_succ _))
    · rw [sub_zero]; exact hq_nonneg r
  have habel : ∀ f : Fin K → ℝ,
      ∑ j : Fin K, f j * q j = ∑ r : Fin K, (∑ j ∈ univ.filter (· ≤ r), f j) * dq r := by
    intro f
    calc ∑ j : Fin K, f j * q j
        = ∑ j : Fin K, f j * ∑ r ∈ univ.filter (j ≤ ·), dq r :=
          Finset.sum_congr rfl fun j _ => by rw [sum_filter_ge_sub_next q j]
      _ = ∑ j : Fin K, ∑ r ∈ univ.filter (j ≤ ·), f j * dq r :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin K, ∑ r : Fin K, if j ≤ r then f j * dq r else 0 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
      _ = ∑ r : Fin K, ∑ j : Fin K, if j ≤ r then f j * dq r else 0 := Finset.sum_comm
      _ = ∑ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), f j * dq r :=
          Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
      _ = ∑ r : Fin K, (∑ j ∈ univ.filter (· ≤ r), f j) * dq r :=
          Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
  have hsched_pref : ∀ r : Fin K,
      ∑ j ∈ univ.filter (· ≤ r), ((sched j.succ - sched j.castSucc : ℕ) : ℝ) =
        (sched r.succ : ℝ) := by
    intro r
    let schedExt : ℕ → ℝ := fun k => if h : k ≤ K then (sched ⟨k, Nat.lt_succ_of_le h⟩ : ℝ) else 0
    have hrew : ∑ j ∈ univ.filter (· ≤ r), ((sched j.succ - sched j.castSucc : ℕ) : ℝ) =
        ∑ k ∈ Finset.range ((r : ℕ) + 1), (schedExt (k + 1) - schedExt k) := by
      refine Finset.sum_nbij (fun j : Fin K => (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        exact Finset.mem_range.2 (Nat.lt_succ_of_le hj)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have hk' : k ≤ (r : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine ⟨⟨k, lt_of_le_of_lt hk' r.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; exact hk'
      · intro j _
        have hle : sched j.castSucc ≤ sched j.succ := hmono (Fin.castSucc_le_succ j)
        have h1 : (j : ℕ) + 1 ≤ K := j.isLt
        have h2 : (j : ℕ) ≤ K := j.isLt.le
        rw [Nat.cast_sub hle]
        simp only [schedExt, h1, h2, dite_true]
        rfl
    have htelesc : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (schedExt (k + 1) - schedExt k) = schedExt n - schedExt 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hrew, htelesc ((r : ℕ) + 1)]
    have h1 : (r : ℕ) + 1 ≤ K := r.isLt
    have h0 : (0 : ℕ) ≤ K := Nat.zero_le K
    simp only [schedExt, h1, h0, dite_true]
    have hs0 : sched ⟨0, Nat.lt_succ_of_le h0⟩ = 0 := hsched0
    have hsr : sched ⟨(r : ℕ) + 1, Nat.lt_succ_of_le h1⟩ = sched r.succ := rfl
    rw [hs0, hsr]
    simp
  rw [habel S, habel (fun j => ((sched j.succ - sched j.castSucc : ℕ) : ℝ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [hsched_pref r, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpref r) (hdq_nn r)

/-- Real-valued interval-packing telescoping lemma for Theorem S2 (`Fin K` / `Finset` form). -/
lemma interval_packing_telescope_real
    {K L : ℕ} (M_fn : ℕ → ℝ) (hM0 : M_fn 0 = 0)
    (hM_mono : ∀ v : Fin K, M_fn (v : ℕ) ≤ M_fn ((v : ℕ) + 1))
    (s : Finset (Fin L)) (a_act : Fin L → ℕ) (b_act : Fin L → Fin K) (w_act : Fin L → ℝ)
    (hab : ∀ l, a_act l < (b_act l : ℕ) + 1)
    {W : ℝ}
    (hpack : ∀ v : Fin K,
      ∑ l ∈ s.filter (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)), w_act l ≤ W) :
    ∑ l ∈ s, w_act l * (M_fn ((b_act l : ℕ) + 1) - M_fn (a_act l)) ≤ W * M_fn K := by
  have hdiff : ∀ l : Fin L,
      M_fn ((b_act l : ℕ) + 1) - M_fn (a_act l) =
        ∑ v ∈ univ.filter (fun v : Fin K => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
          (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) := by
    intro l
    have hrew : ∑ v ∈ univ.filter (fun v : Fin K => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) =
        ∑ k ∈ Finset.Ico (a_act l) ((b_act l : ℕ) + 1), (M_fn (k + 1) - M_fn k) := by
      refine Finset.sum_nbij (fun v : Fin K => (v : ℕ)) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        exact Finset.mem_Ico.2 ⟨hv.1, Nat.lt_succ_of_le hv.2⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
        have hkK : k < K := lt_of_le_of_lt (Nat.lt_succ_iff.1 h2) (b_act l).isLt
        refine ⟨⟨k, hkK⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        exact ⟨h1, Nat.lt_succ_iff.1 h2⟩
      · intro _ _; rfl
    rw [hrew]
    have htelesc : ∀ n : ℕ, a_act l ≤ n →
        ∑ k ∈ Finset.Ico (a_act l) n, (M_fn (k + 1) - M_fn k) = M_fn n - M_fn (a_act l) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]; ring
    exact (htelesc ((b_act l : ℕ) + 1) (hab l).le).symm
  have hswap : ∑ l ∈ s, w_act l * (M_fn ((b_act l : ℕ) + 1) - M_fn (a_act l)) =
      ∑ v : Fin K,
        (∑ l ∈ s.filter (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)), w_act l) *
          (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) := by
    calc ∑ l ∈ s, w_act l * (M_fn ((b_act l : ℕ) + 1) - M_fn (a_act l))
        = ∑ l ∈ s, w_act l *
            ∑ v ∈ univ.filter (fun v : Fin K => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
              (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) :=
          Finset.sum_congr rfl fun l _ => by rw [hdiff l]
      _ = ∑ l ∈ s, ∑ v : Fin K,
            if a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ) then
              w_act l * (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ v : Fin K, ∑ l ∈ s,
            if a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ) then
              w_act l * (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) else 0 := Finset.sum_comm
      _ = ∑ v : Fin K,
            (∑ l ∈ s.filter (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)), w_act l) *
              (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
  rw [hswap]
  have hle : ∑ v : Fin K,
      (∑ l ∈ s.filter (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)), w_act l) *
        (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) ≤
      ∑ v : Fin K, W * (M_fn ((v : ℕ) + 1) - M_fn (v : ℕ)) :=
    Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (hpack v) (sub_nonneg.2 (hM_mono v))
  refine hle.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun v => M_fn (v + 1) - M_fn v) K]
  have htelesc : ∀ n : ℕ, ∑ v ∈ Finset.range n, (M_fn (v + 1) - M_fn v) = M_fn n - M_fn 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htelesc K, hM0, sub_zero]

/-- Real-valued suffix Abel summation for non-decreasing `0 ≤ P 0 ≤ ... ≤ P (K-1) ≤ 1`,
supporting negative suffix slack `D_neg ≤ 0` (Referee item 4, fix #3). -/
lemma suffix_abel_nondecreasing_real
    {K : ℕ} (ν C P : Fin K → ℝ)
    (hP_nn : ∀ j, 0 ≤ P j) (hP_le1 : ∀ j, P j ≤ 1) (hP_mono : Monotone P)
    {D_neg : ℝ} (hDneg : D_neg ≤ 0)
    (hSuf : ∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤ ∑ j ∈ univ.filter (r ≤ ·), C j) :
    ∑ j : Fin K, ν j * P j + D_neg ≤ ∑ j : Fin K, C j * P j := by
  let P_prev : Fin K → ℝ := fun r => if h : 0 < (r : ℕ) then P ⟨(r : ℕ) - 1, by omega⟩ else 0
  let dP : Fin K → ℝ := fun r => P r - P_prev r
  have hdP_nn : ∀ r : Fin K, 0 ≤ dP r := by
    intro r
    dsimp only [dP, P_prev]
    split_ifs with h
    · exact sub_nonneg.2 (hP_mono (show (⟨(r : ℕ) - 1, by omega⟩ : Fin K) ≤ r by
        change (r : ℕ) - 1 ≤ (r : ℕ); omega))
    · rw [sub_zero]; exact hP_nn r
  have hP_telesc : ∀ j : Fin K, ∑ r ∈ univ.filter (· ≤ j), dP r = P j := by
    intro j
    let Pext : ℕ → ℝ := fun n => if h : 0 < n ∧ n ≤ K then P ⟨n - 1, by omega⟩ else 0
    have hrew : ∑ r ∈ univ.filter (· ≤ j), dP r =
        ∑ k ∈ Finset.range ((j : ℕ) + 1), (Pext (k + 1) - Pext k) := by
      refine Finset.sum_nbij (fun r : Fin K => (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr
        exact Finset.mem_range.2 (Nat.lt_succ_of_le hr)
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hk' : k ≤ (j : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine ⟨⟨k, lt_of_le_of_lt hk' j.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; exact hk'
      · intro r _
        have h1 : 0 < (r : ℕ) + 1 ∧ (r : ℕ) + 1 ≤ K := ⟨Nat.succ_pos _, r.isLt⟩
        simp only [dP, P_prev, Pext, h1, and_self, dite_true, Nat.add_sub_cancel]
        by_cases h0 : 0 < (r : ℕ)
        · have h2 : 0 < (r : ℕ) ∧ (r : ℕ) ≤ K := ⟨h0, r.isLt.le⟩
          simp [h0, h2]
        · simp [h0]
    have htelesc : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Pext (k + 1) - Pext k) = Pext n - Pext 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hrew, htelesc ((j : ℕ) + 1)]
    have h1 : 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ K := ⟨Nat.succ_pos _, j.isLt⟩
    simp [Pext, h1]
  have hsuf_id : ∀ f : Fin K → ℝ,
      ∑ j : Fin K, f j * P j = ∑ r : Fin K, (∑ j ∈ univ.filter (r ≤ ·), f j) * dP r := by
    intro f
    calc ∑ j : Fin K, f j * P j
        = ∑ j : Fin K, f j * ∑ r ∈ univ.filter (· ≤ j), dP r :=
          Finset.sum_congr rfl fun j _ => by rw [hP_telesc j]
      _ = ∑ j : Fin K, ∑ r ∈ univ.filter (· ≤ j), f j * dP r :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin K, ∑ r : Fin K, if r ≤ j then f j * dP r else 0 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
      _ = ∑ r : Fin K, ∑ j : Fin K, if r ≤ j then f j * dP r else 0 := Finset.sum_comm
      _ = ∑ r : Fin K, ∑ j ∈ univ.filter (r ≤ ·), f j * dP r :=
          Finset.sum_congr rfl fun r _ => (Finset.sum_filter _ _).symm
      _ = ∑ r : Fin K, (∑ j ∈ univ.filter (r ≤ ·), f j) * dP r :=
          Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
  have hsum_dP_le1 : ∑ r : Fin K, dP r ≤ 1 := by
    cases K with
    | zero => simp
    | succ k =>
      have hu : (univ : Finset (Fin (k + 1))) = univ.filter (· ≤ Fin.last k) := by
        ext r; simp [Fin.le_last]
      rw [hu, hP_telesc (Fin.last k)]
      exact hP_le1 (Fin.last k)
  have hdiff : ∑ j : Fin K, C j * P j - ∑ j : Fin K, ν j * P j =
      ∑ r : Fin K, (∑ j ∈ univ.filter (r ≤ ·), (C j - ν j)) * dP r := by
    rw [← Finset.sum_sub_distrib]
    have : ∑ j : Fin K, (C j * P j - ν j * P j) = ∑ j : Fin K, (C j - ν j) * P j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsuf_id (fun j => C j - ν j)]
  have hge : D_neg * ∑ r : Fin K, dP r ≤
      ∑ r : Fin K, (∑ j ∈ univ.filter (r ≤ ·), (C j - ν j)) * dP r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hdP_nn r)
    rw [Finset.sum_sub_distrib]
    linarith [hSuf r]
  have hD_le : D_neg ≤ D_neg * ∑ r : Fin K, dP r := by nlinarith
  linarith

/-! ### 5. Pointwise-in-`c` bin-covering `lintegral` bound (no measurability of `c ↦ π c`) -/

/-- If `f ≥ 0` is bounded pointwise on each bin `I_i = [i/M, (i+1)/M]` by a constant `B i`,
then `∫⁻ c in [0, 1], ofReal (f c) ≤ ofReal (∑_i (1/M) * B i)`, with ZERO measurability
assumption on `f` (Referee item 4, fix #1). -/
lemma lintegral_Icc_le_bin_sum {M : ℕ} (hM : 0 < M)
    (f : ℝ → ℝ) (hf_nn : ∀ c, 0 ≤ f c)
    (B : Fin M → ℝ)
    (hB : ∀ i : Fin M, ∀ c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M), f c ≤ B i) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f c) ≤
      ENNReal.ofReal (∑ i : Fin M, (1 : ℝ) / M * B i) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hB_nn : ∀ i : Fin M, 0 ≤ B i := fun i => by
    have hmem : ((i : ℝ) / M) ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M) := by
      refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩
    exact (hf_nn _).trans (hB i _ hmem)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i : Fin M, Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M) := by
    intro c ⟨hc0, hc1⟩
    rw [Set.mem_iUnion]
    by_cases h1 : c = 1
    · refine ⟨⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, ?_, ?_⟩
      · rw [h1]; refine div_le_one_of_le₀ ?_ hMpos.le
        exact_mod_cast Nat.sub_le M 1
      · rw [h1]
        have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          have : (M - 1 : ℕ) + 1 = M := Nat.sub_add_cancel hM
          exact_mod_cast this
        rw [hcast, div_self hMpos.ne']
    · have hc_lt : c < 1 := lt_of_le_of_ne hc1 h1
      have hcm_nn : 0 ≤ c * (M : ℝ) := mul_nonneg hc0 hMpos.le
      have hcm_lt : c * (M : ℝ) < (M : ℝ) := by nlinarith
      set k := Nat.floor (c * (M : ℝ))
      have hk_le : (k : ℝ) ≤ c * (M : ℝ) := Nat.floor_le hcm_nn
      have hk_lt_add : c * (M : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_lt_M : k < M := by
        by_contra hge
        push Not at hge
        have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      refine ⟨⟨k, hk_lt_M⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hMpos).2 hk_le
      · exact (le_div_iff₀ hMpos).2 hk_lt_add.le
  calc ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f c)
      ≤ ∫⁻ c in ⋃ i : Fin M, Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
          ENNReal.ofReal (f c) := lintegral_mono_set hcov
    _ ≤ ∑' i : Fin M, ∫⁻ c in Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
          ENNReal.ofReal (f c) := lintegral_iUnion_le _ _
    _ = ∑ i : Fin M, ∫⁻ c in Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
          ENNReal.ofReal (f c) := tsum_fintype _
    _ ≤ ∑ i : Fin M, ∫⁻ _c in Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
          ENNReal.ofReal (B i) :=
        Finset.sum_le_sum fun i _ =>
          setLIntegral_mono' measurableSet_Icc fun c hc => ENNReal.ofReal_le_ofReal (hB i c hc)
    _ = ∑ i : Fin M, ENNReal.ofReal ((1 : ℝ) / M * B i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [setLIntegral_const, Real.volume_Icc]
        have hsub : (((i : ℕ) + 1 : ℝ) / M) - ((i : ℝ) / M) = (1 : ℝ) / M := by
          field_simp [hMpos.ne']; ring
        rw [hsub, ← ENNReal.ofReal_mul (hB_nn i), mul_comm]
    _ = ENNReal.ofReal (∑ i : Fin M, (1 : ℝ) / M * B i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (hB_nn i)]

/-! ### 6. Main UNCONDITIONAL Theorem S1+ (drop-in upgrade to `theoremP_expected_cost`) -/

/-- **Theorem S1+ (Unconditional Joint Multi-Checkpoint Dual Expected-Cost Bound).**
Zero new model assumptions beyond `Q11.theoremP_expected_cost`! -/
theorem theoremS1_expected_cost
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {N d : ℕ}
    (dd : GwQ7.Design T N)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    {α β : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u_wf : Θ → T → Fin d → ℝ) (π : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (π c)]
    (hpow : ENNReal.ofReal β ≤
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u_wf (π c) φ))
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (hle : sched (Fin.last K) ≤ N)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j))
    (hsig : ∀ j θ m, GwQ7.signal (u_wf θ) m = GwQ7.signal (W j θ) (A j m))
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {M L : ℕ} (hM : 0 < M)
    (j_act : Fin L → Fin K) (i_act : Fin L → Fin M)
    (w_act u_act s_act : Fin L → ℝ)
    (hw_nn : ∀ l, 0 ≤ w_act l)
    (hw_bin : ∀ i : Fin M, ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l ≤ (1 : ℝ) / M)
    (hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      ∃ (H0 E a₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < a₀ ∧ a₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((π c).map (A (j_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (a₀ * (1 - a₀))
         let v₁ := (1 / 2 - a₀) / v₀
         let σ := Real.sqrt (cF (j_act l) * E)
         let s₀ := H0 + v₁ * σ
         let u₀ := (1 - (1 - a₀) * H0 + v₀ * σ) - s₀ * a₀ + α * max s₀ 0
         u₀ ≤ u_act l ∧ s₀ ≤ s_act l))
    (U Λ : ℝ) (hΛ_pos : 0 < Λ)
    (hU : ∑ l : Fin L, w_act l * u_act l +
          ∑ i : Fin M, ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) ≤ U)
    (hS : ∀ r : Fin K,
      ∑ l ∈ univ.filter (fun l => j_act l ≤ r), w_act l * s_act l ≤ Λ * (sched r.succ : ℝ)) :
    (β - U) / Λ ≤ ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := by
  set P₀ := GwQ7.dataLaw (0 : T → ℝ)
  let q_real : Fin K → ℝ := fun j => P₀.real {x | sched j.succ < τ (dd.tr x)}
  have hq_nn : ∀ j, 0 ≤ q_real j := fun _ => measureReal_nonneg
  have hq_anti : Antitone q_real := by
    intro j₁ j₂ h12
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    have hms : sched j₁.succ ≤ sched j₂.succ := hmono (Fin.succ_le_succ_iff.2 h12)
    exact lt_of_le_of_lt hms hx
  -- Pointwise bound on mixPower(c) for every active constraint l and c ∈ I_{i_act l}
  have hact_pw : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      mixPower dd wt u_wf (π c) φ ≤ u_act l + s_act l * q_real (j_act l) := by
    intro l c hc
    set j := j_act l
    set m := sched j.succ
    have hm : m ≤ N := (hmono (Fin.le_last j.succ)).trans hle
    set dP := prefix' dd m hm
    set ψ := haltedPre τ φ m
    have hψ : TauCeti.IsStatisticalTest ψ := haltedPre_test hτm hφ m
    have hψtr : ∀ x, ψ (dP.tr x) = haltedTest τ φ m (dd.tr x) := fun x => by
      rw [prefix_tr dd hm x]; exact haltedPre_restr hτ hφa hm _
    have hframe : ∀ θ, dP.IsFrame (W j θ) := by
      intro θ z i i'
      have := hM1 j θ (pad N m z) i i'
      rw [← sum_castLE hm] at this
      exact this
    set a_j := ∫ x, ψ (dP.tr x) ∂P₀
    have ha_lo : q_real j ≤ a_j := by
      show P₀.real {x | m < τ (dd.tr x)} ≤ ∫ x, ψ (dP.tr x) ∂P₀
      simp_rw [hψtr]
      exact integral_haltedTest_ge (P₀ := P₀) (τ := fun x => τ (dd.tr x)) (φ := fun x => φ (dd.tr x))
        (measurableSet_le (hτm.comp dd.measurable_tr) measurable_const)
        (fun x => hφ.nonneg _) (fun x => hφ.le_one _) (hφ.measurable.comp dd.measurable_tr)
    have ha_hi : a_j ≤ α + q_real j := by
      show ∫ x, ψ (dP.tr x) ∂P₀ ≤ α + P₀.real {x | m < τ (dd.tr x)}
      simp_rw [hψtr]
      have h1 := integral_haltedTest_le (Fm := (inferInstance : MeasurableSpace (T → ℝ))) le_rfl
        (P₀ := P₀) (τ := fun x => τ (dd.tr x)) (φ := fun x => φ (dd.tr x)) (m := m)
        (measurableSet_le (hτm.comp dd.measurable_tr) measurable_const)
        (fun x => ⟨hφ.nonneg _, hφ.le_one _⟩) (hφ.measurable.comp dd.measurable_tr)
        ((hφ.measurable.comp dd.measurable_tr).indicator
          (measurableSet_le (hτm.comp dd.measurable_tr) measurable_const))
      have h2 : ∫ x, haltedTest τ φ m (dd.tr x) ∂P₀ =
          ∫ x, haltedTest (fun x => τ (dd.tr x)) (fun x => φ (dd.tr x)) m x ∂P₀ := rfl
      rw [h2]
      linarith
    have ha0 : 0 ≤ a_j := integral_nonneg fun x => hψ.nonneg _
    have ha1 : a_j ≤ 1 := by
      rw [show a_j = ∫ z, ψ z ∂(μn m) from size_eq hψ]
      calc ∫ z, ψ z ∂(μn m) ≤ ∫ _z, (1 : ℝ) ∂(μn m) :=
            integral_mono (hψ.integrable _) (integrable_const 1) hψ.le_one
        _ = 1 := by simp
    have hmono_pw : mixPower dd wt u_wf (π c) φ ≤ mixPower dP wt (W j) ((π c).map (A j)) ψ := by
      unfold mixPower
      refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
      rw [integral_map (hA j).aemeasurable
        ((measurable_power (hframe θ) hψ).aestronglyMeasurable)]
      refine integral_mono_of_nonneg (ae_of_all _ fun a => (power_mem hφ).1) ?_
        (ae_of_all _ fun a => ?_)
      · refine Integrable.of_bound (C := 1)
          ((measurable_power (hframe θ) hψ).comp (hA j)).aestronglyMeasurable
          (ae_of_all _ fun a => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ).1]
        exact (power_mem hψ).2
      · show ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u_wf θ) a) ≤
          ∫ x, ψ (dP.tr x) ∂GwQ7.dataLaw (GwQ7.signal (W j θ) (A j a))
        rw [← hsig j θ a]
        simp_rw [hψtr]
        refine integral_mono (hφ.integrable _ |>.comp_measurable dd.measurable_tr) ?_
          fun x => haltedTest_ge τ (fun z => hφ.le_one z) m (dd.tr x)
        exact Integrable.of_bound (C := 1)
          ((Measurable.ite (measurableSet_le hτm measurable_const) hφ.measurable
            measurable_const).comp dd.measurable_tr).aestronglyMeasurable
          (ae_of_all _ fun x => by
            unfold haltedTest
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg _)]; exact hφ.le_one _
            · simp)
    obtain ⟨H0, E, a₀, hH0, hE, ha₀_pos, ha₀_lt, happrox, hu_le, hs_le⟩ := hact l c hc
    have hP := theoremP_data_approx_exact hw hw1 (hcF j) (hF j) dP hframe ((π c).map (A j)) hψ happrox
    have htan := coupled_tangent_le hα (hq_nn j) ha_lo ha_hi ha0 ha1 hH0
      (Real.sqrt_nonneg (cF j * E)) ha₀_pos ha₀_lt
    have hlin : (1 - H0) + a_j * H0 = 1 - (1 - a_j) * H0 := by ring
    have hqs : (H0 + (1 / 2 - a₀) / Real.sqrt (a₀ * (1 - a₀)) * Real.sqrt (cF j * E)) * q_real j ≤
        s_act l * q_real j := mul_le_mul_of_nonneg_right hs_le (hq_nn j)
    linarith
  -- Trivial bounds `0 ≤ mixPower ≤ 1`
  have hpw0 : ∀ c, 0 ≤ mixPower dd wt u_wf (π c) φ := fun c =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (integral_nonneg fun a => (power_mem hφ).1)
  have hpw1 : ∀ c, mixPower dd wt u_wf (π c) φ ≤ 1 := fun c => by
    unfold mixPower
    calc ∑ θ, wt θ * ∫ a, (∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u_wf θ) a)) ∂(π c)
        ≤ ∑ θ, wt θ * 1 := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_integral_le_of_abs_le 1 fun a => by
            rw [abs_of_nonneg (power_mem hφ).1]; exact (power_mem hφ).2)) (hw θ)
      _ = 1 := by simp [hw1]
  -- Constant upper bound on each bin I_i
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  let B_bin : Fin M → ℝ := fun i =>
    (M : ℝ) * (∑ l ∈ univ.filter (fun l => i_act l = i),
        w_act l * (u_act l + s_act l * q_real (j_act l)) +
      ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l))
  have hbin : ∀ i : Fin M, ∀ c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
      mixPower dd wt u_wf (π c) φ ≤ B_bin i := by
    intro i c hc
    have h1 : (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) * mixPower dd wt u_wf (π c) φ ≤
        ∑ l ∈ univ.filter (fun l => i_act l = i),
          w_act l * (u_act l + s_act l * q_real (j_act l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have hi : i_act l = i := (mem_filter.1 hl).2
      rw [← hi] at hc
      exact mul_le_mul_of_nonneg_left (hact_pw l c hc) (hw_nn l)
    have h2 : ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) *
        mixPower dd wt u_wf (π c) φ ≤
        (1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l := by
      have hrem : 0 ≤ (1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l :=
        sub_nonneg.2 (hw_bin i)
      nlinarith [hpw1 c]
    have h3 : (1 : ℝ) / M * mixPower dd wt u_wf (π c) φ ≤
        ∑ l ∈ univ.filter (fun l => i_act l = i),
          w_act l * (u_act l + s_act l * q_real (j_act l)) +
        ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) := by linarith
    dsimp only [B_bin]
    have h4 := mul_le_mul_of_nonneg_left h3 hMpos.le
    have hcancel : (M : ℝ) * ((1 : ℝ) / M * mixPower dd wt u_wf (π c) φ) =
        mixPower dd wt u_wf (π c) φ := by field_simp [hMpos.ne']
    linarith
  have hlint := lintegral_Icc_le_bin_sum hM (fun c => mixPower dd wt u_wf (π c) φ) hpw0 B_bin hbin
  have hsum_nn : 0 ≤ ∑ i : Fin M, (1 : ℝ) / M * B_bin i := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
    have hmem : ((i : ℝ) / M) ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩
    exact (hpw0 _).trans (hbin i _ hmem)
  have hβ_le : β ≤ ∑ i : Fin M, (1 : ℝ) / M * B_bin i :=
    (ENNReal.ofReal_le_ofReal_iff hsum_nn).1 (hpow.trans hlint)
  -- Simplify ∑_i (1/M) * B_bin i = ∑_l w_l u_l + ∑_i rem_i + ∑_j S_j q_j
  let S : Fin K → ℝ := fun j => ∑ l ∈ univ.filter (fun l => j_act l = j), w_act l * s_act l
  have hpart_i : ∀ f : Fin L → ℝ,
      ∑ i : Fin M, ∑ l ∈ univ.filter (fun l => i_act l = i), f l = ∑ l : Fin L, f l := by
    intro f
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  have hpart_j : ∀ f : Fin L → ℝ,
      ∑ j : Fin K, ∑ l ∈ univ.filter (fun l => j_act l = j), f l = ∑ l : Fin L, f l := by
    intro f
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  have hsum_eq : ∑ i : Fin M, (1 : ℝ) / M * B_bin i =
      (∑ l : Fin L, w_act l * u_act l +
        ∑ i : Fin M, ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l)) +
      ∑ j : Fin K, S j * q_real j := by
    have hstep1 : ∀ i : Fin M, (1 : ℝ) / M * B_bin i =
        (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * u_act l) +
        (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * s_act l * q_real (j_act l)) +
        ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) := by
      intro i
      dsimp only [B_bin]
      have hcancel : (1 : ℝ) / M * ((M : ℝ) *
          (∑ l ∈ univ.filter (fun l => i_act l = i),
              w_act l * (u_act l + s_act l * q_real (j_act l)) +
            ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l))) =
          ∑ l ∈ univ.filter (fun l => i_act l = i),
              w_act l * (u_act l + s_act l * q_real (j_act l)) +
            ((1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l) := by
        field_simp [hMpos.ne']
      rw [hcancel]
      have hsplit : ∑ l ∈ univ.filter (fun l => i_act l = i),
          w_act l * (u_act l + s_act l * q_real (j_act l)) =
          (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * u_act l) +
          (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * s_act l * q_real (j_act l)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
    simp_rw [hstep1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpart_i, hpart_i]
    have hSq : ∑ l : Fin L, w_act l * s_act l * q_real (j_act l) =
        ∑ j : Fin K, S j * q_real j := by
      rw [← hpart_j (fun l => w_act l * s_act l * q_real (j_act l))]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(mem_filter.1 hl).2]
    rw [hSq]; ring
  have hS_pref : ∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), S j ≤ Λ * (sched r.succ : ℝ) := by
    intro r
    have hrew : ∑ j ∈ univ.filter (· ≤ r), S j =
        ∑ l ∈ univ.filter (fun l => j_act l ≤ r), w_act l * s_act l := by
      dsimp only [S]
      rw [← Finset.sum_fiberwise_of_maps_to (g := j_act)
        (s := univ.filter (fun l => j_act l ≤ r))
        (t := univ.filter (· ≤ r))
        (fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩)]
      refine Finset.sum_congr rfl fun j hj => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext l
      simp only [mem_filter, mem_univ, true_and]
      have hjr : j ≤ r := (mem_filter.1 hj).2
      exact ⟨fun h => ⟨h ▸ hjr, h⟩, fun h => h.2⟩
    rw [hrew]
    exact hS r
  have habel := abel_sum_bound sched hsched0 hmono q_real S hq_anti hq_nn hΛ_pos.le hS_pref
  have hgrid := expected_stopping_time_ge_grid (P₀ := P₀) (hτm.comp dd.measurable_tr)
    (fun x => hτN _) sched hsched0 hmono hle q_real (fun _ => le_rfl)
  change ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q_real j ≤
    ∫ x, (τ (dd.tr x) : ℝ) ∂P₀ at hgrid
  change (β - U) / Λ ≤ ∫ x, (τ (dd.tr x) : ℝ) ∂P₀
  rw [div_le_iff₀ hΛ_pos]
  nlinarith [mul_le_mul_of_nonneg_left hgrid hΛ_pos.le]

/-! ### 7. Main UNCONDITIONAL Theorem S2 (Disjoint-Shell Additive DAG Bound) -/

/-- Shell accept sub-test `ψ_{a, b}` on full transcripts:
`1_{τ ≤ m_b} (1 - φ)` when `a = 0`, and `1_{m_a < τ ≤ m_b} (1 - φ)` when `a = k + 1`. -/
def shellAcceptTest {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ)
    (a : ℕ) (b : Fin K) (z : Fin N → ℝ) : ℝ :=
  if a = 0 then
    if τ z ≤ sched b.succ then 1 - φ z else 0
  else
    if h : a ≤ K then
      if sched ⟨a, Nat.lt_succ_of_le h⟩ < τ z ∧ τ z ≤ sched b.succ then 1 - φ z else 0
    else 0

/-- Shell accept sub-test as a function of the first `m = sched b.succ` reads. -/
def shellAcceptPre {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ)
    (a : ℕ) (b : Fin K) (z : Fin (sched b.succ) → ℝ) : ℝ :=
  shellAcceptTest sched τ φ a b (pad N (sched b.succ) z)

/-- Cumulative accept sub-test at node `k : ℕ` (`0` at `k = 0`, `1_{τ ≤ sched k} (1 - φ)` for `1 ≤ k ≤ K`). -/
def cumAcceptTest {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ)
    (k : ℕ) (z : Fin N → ℝ) : ℝ :=
  if k = 0 then 0
  else if h : k ≤ K then
    if τ z ≤ sched ⟨k, Nat.lt_succ_of_le h⟩ then 1 - φ z else 0
  else 0

lemma cumAcceptTest_isStatisticalTest {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    {τ : (Fin N → ℝ) → ℕ} (hτm : Measurable τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (k : ℕ) :
    TauCeti.IsStatisticalTest (cumAcceptTest sched τ φ k) := by
  refine TauCeti.IsStatisticalTest.mk ?_ fun z => ?_
  · unfold cumAcceptTest
    split_ifs with h1 h2
    · exact measurable_const
    · exact Measurable.ite (measurableSet_le hτm measurable_const)
        (measurable_const.sub hφ.measurable) measurable_const
    · exact measurable_const
  · unfold cumAcceptTest
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.2 (hφ.le_one z), by linarith [hφ.nonneg z]⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩

lemma shellAcceptTest_isStatisticalTest {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    {τ : (Fin N → ℝ) → ℕ} (hτm : Measurable τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (a : ℕ) (b : Fin K) :
    TauCeti.IsStatisticalTest (shellAcceptTest sched τ φ a b) := by
  refine TauCeti.IsStatisticalTest.mk ?_ fun z => ?_
  · unfold shellAcceptTest
    split_ifs with h1 h2
    · exact Measurable.ite (measurableSet_le hτm measurable_const)
        (measurable_const.sub hφ.measurable) measurable_const
    · exact Measurable.ite
        ((measurableSet_lt measurable_const hτm).inter (measurableSet_le hτm measurable_const))
        (measurable_const.sub hφ.measurable) measurable_const
    · exact measurable_const
  · unfold shellAcceptTest
    split_ifs
    · exact ⟨sub_nonneg.2 (hφ.le_one z), by linarith [hφ.nonneg z]⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.2 (hφ.le_one z), by linarith [hφ.nonneg z]⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩

lemma shellAcceptPre_isStatisticalTest {N K : ℕ} (sched : Fin (K + 1) → ℕ)
    {τ : (Fin N → ℝ) → ℕ} (hτm : Measurable τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (a : ℕ) (b : Fin K) :
    TauCeti.IsStatisticalTest (shellAcceptPre sched τ φ a b) := by
  have ht := shellAcceptTest_isStatisticalTest sched hτm hφ a b
  exact ⟨ht.measurable.comp (measurable_pad N _), fun z => ht.mem_Icc _⟩

lemma shellAcceptPre_restr {N K : ℕ} (sched : Fin (K + 1) → ℕ) (hmono : Monotone sched)
    {τ : (Fin N → ℝ) → ℕ} (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφa : DecAdapted τ φ)
    {a : ℕ} {b : Fin K} (hab : a < (b : ℕ) + 1)
    (hm : sched b.succ ≤ N) (z : Fin N → ℝ) :
    shellAcceptPre sched τ φ a b (restr (sched b.succ) hm z) =
      shellAcceptTest sched τ φ a b z := by
  set m := sched b.succ
  set z' := pad N m (restr m hm z)
  have hag : ∀ j : Fin N, (j : ℕ) < m → z j = z' j :=
    fun j hj => (pad_restr_lt hm z j hj).symm
  have hag' : ∀ j : Fin N, (j : ℕ) < m → z' j = z j :=
    fun j hj => pad_restr_lt hm z j hj
  have hle_iff : τ z' ≤ m ↔ τ z ≤ m :=
    ⟨fun h => hτ m z' z hag' h, fun h => hτ m z z' hag h⟩
  unfold shellAcceptPre shellAcceptTest
  by_cases ha0 : a = 0
  · simp only [ha0, ite_true]
    change (if τ z' ≤ m then 1 - φ z' else 0) = if τ z ≤ m then 1 - φ z else 0
    by_cases h : τ z ≤ m
    · have h' : τ z' ≤ m := hle_iff.2 h
      simp only [h, h', ite_true, hφa m z z' hag h]
    · have h' : ¬ τ z' ≤ m := fun h' => h (hle_iff.1 h')
      simp only [h, h', ite_false]
  · have haK : a ≤ K := le_trans (Nat.lt_succ_iff.1 hab) b.isLt.le
    simp only [ha0, ite_false, haK, dite_true]
    set ma := sched ⟨a, Nat.lt_succ_of_le haK⟩
    have hma_le : ma ≤ m := hmono (show (⟨a, Nat.lt_succ_of_le haK⟩ : Fin (K + 1)) ≤ b.succ from
      Fin.mk_le_mk.2 hab.le)
    have hle_a_iff : τ z' ≤ ma ↔ τ z ≤ ma :=
      ⟨fun h => hτ ma z' z (fun j hj => hag' j (lt_of_lt_of_le hj hma_le)) h,
       fun h => hτ ma z z' (fun j hj => hag j (lt_of_lt_of_le hj hma_le)) h⟩
    have hlt_a_iff : ma < τ z' ↔ ma < τ z := by
      simp only [← not_le]; exact not_congr hle_a_iff
    change (if ma < τ z' ∧ τ z' ≤ m then 1 - φ z' else 0) =
      if ma < τ z ∧ τ z ≤ m then 1 - φ z else 0
    by_cases h : ma < τ z ∧ τ z ≤ m
    · have h' : ma < τ z' ∧ τ z' ≤ m := ⟨hlt_a_iff.2 h.1, hle_iff.2 h.2⟩
      simp only [h, h', ite_true, hφa m z z' hag h.2]
    · have h' : ¬ (ma < τ z' ∧ τ z' ≤ m) := fun ⟨h1, h2⟩ => h ⟨hlt_a_iff.1 h1, hle_iff.1 h2⟩
      simp only [h, h', ite_false]

lemma cumAcceptTest_add_shell {N K : ℕ} (sched : Fin (K + 1) → ℕ) (hmono : Monotone sched)
    (τ : (Fin N → ℝ) → ℕ) (φ : (Fin N → ℝ) → ℝ)
    {a : ℕ} {b : Fin K} (hab : a < (b : ℕ) + 1) (z : Fin N → ℝ) :
    cumAcceptTest sched τ φ a z + shellAcceptTest sched τ φ a b z =
      cumAcceptTest sched τ φ ((b : ℕ) + 1) z := by
  have hbK : (b : ℕ) + 1 ≤ K := b.isLt
  have hbne : (b : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
  unfold cumAcceptTest shellAcceptTest
  by_cases ha0 : a = 0
  · simp [ha0, hbne, hbK]; rfl
  · have haK : a ≤ K := le_trans (Nat.lt_succ_iff.1 hab) b.isLt.le
    have hma_le : sched ⟨a, Nat.lt_succ_of_le haK⟩ ≤ sched b.succ :=
      hmono (Fin.mk_le_mk.2 hab.le)
    simp only [ha0, ite_false, haK, dite_true, hbne, hbK]
    change (if τ z ≤ sched ⟨a, Nat.lt_succ_of_le haK⟩ then 1 - φ z else 0) +
        (if sched ⟨a, Nat.lt_succ_of_le haK⟩ < τ z ∧ τ z ≤ sched b.succ then 1 - φ z else 0) =
      if τ z ≤ sched b.succ then 1 - φ z else 0
    by_cases h1 : τ z ≤ sched ⟨a, Nat.lt_succ_of_le haK⟩
    · have h2 : τ z ≤ sched b.succ := le_trans h1 hma_le
      have h3 : ¬ (sched ⟨a, Nat.lt_succ_of_le haK⟩ < τ z ∧ τ z ≤ sched b.succ) := by omega
      simp [h1, h2, h3]
    · have h1' : sched ⟨a, Nat.lt_succ_of_le haK⟩ < τ z := by omega
      by_cases h2 : τ z ≤ sched b.succ
      · simp [h1, h1', h2]
      · simp [h1, h2]

/-- Additivity of `mixPower` for nonnegative statistical tests whose sum is a statistical test. -/
lemma mixPower_add
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    (dd : GwQ7.Design T C) (wt : Θ → ℝ) (u : Θ → T → Fin d → ℝ)
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    {ψ₁ ψ₂ ψ₁₂ : (Fin C → ℝ) → ℝ}
    (hψ₁ : TauCeti.IsStatisticalTest ψ₁) (hψ₂ : TauCeti.IsStatisticalTest ψ₂)
    (hψ₁₂ : TauCeti.IsStatisticalTest ψ₁₂)
    (hsum : ∀ z, ψ₁ z + ψ₂ z = ψ₁₂ z) :
    mixPower dd wt u π ψ₁ + mixPower dd wt u π ψ₂ = mixPower dd wt u π ψ₁₂ := by
  unfold mixPower
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_add]
  congr 1
  have hi₁ : Integrable (fun m => ∫ x, ψ₁ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) π :=
    Integrable.of_bound (C := 1) (measurable_power_any dd (u θ) hψ₁).aestronglyMeasurable
      (ae_of_all _ fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ₁).1]; exact (power_mem hψ₁).2)
  have hi₂ : Integrable (fun m => ∫ x, ψ₂ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) π :=
    Integrable.of_bound (C := 1) (measurable_power_any dd (u θ) hψ₂).aestronglyMeasurable
      (ae_of_all _ fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ₂).1]; exact (power_mem hψ₂).2)
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  dsimp only
  have h1 : Integrable (fun x => ψ₁ (dd.tr x)) (GwQ7.dataLaw (GwQ7.signal (u θ) m)) :=
    (hψ₁.integrable _).comp_measurable dd.measurable_tr
  have h2 : Integrable (fun x => ψ₂ (dd.tr x)) (GwQ7.dataLaw (GwQ7.signal (u θ) m)) :=
    (hψ₂.integrable _).comp_measurable dd.measurable_tr
  rw [← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun x => hsum (dd.tr x))

/-- Monotonicity of `mixPower` in the test argument. -/
lemma mixPower_mono
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {C d : ℕ}
    (dd : GwQ7.Design T C) {wt : Θ → ℝ} (hw : ∀ θ, 0 ≤ wt θ)
    (u : Θ → T → Fin d → ℝ) (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    {ψ₁ ψ₂ : (Fin C → ℝ) → ℝ}
    (hψ₁ : TauCeti.IsStatisticalTest ψ₁) (hψ₂ : TauCeti.IsStatisticalTest ψ₂)
    (hle : ∀ z, ψ₁ z ≤ ψ₂ z) :
    mixPower dd wt u π ψ₁ ≤ mixPower dd wt u π ψ₂ := by
  unfold mixPower
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
  have hi₁ : Integrable (fun m => ∫ x, ψ₁ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) π :=
    Integrable.of_bound (C := 1) (measurable_power_any dd (u θ) hψ₁).aestronglyMeasurable
      (ae_of_all _ fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ₁).1]; exact (power_mem hψ₁).2)
  have hi₂ : Integrable (fun m => ∫ x, ψ₂ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (u θ) m)) π :=
    Integrable.of_bound (C := 1) (measurable_power_any dd (u θ) hψ₂).aestronglyMeasurable
      (ae_of_all _ fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (power_mem hψ₂).1]; exact (power_mem hψ₂).2)
  refine integral_mono hi₁ hi₂ fun m => ?_
  exact integral_mono ((hψ₁.integrable _).comp_measurable dd.measurable_tr)
    ((hψ₂.integrable _).comp_measurable dd.measurable_tr) fun x => hle (dd.tr x)

/-- **Theorem S2 (Unconditional Disjoint-Shell Additive DAG Expected-Cost Bound).**
Zero new model assumptions beyond `Q11.theoremP_expected_cost`!
Incorporates all three referee refinements:
1. Pointwise-in-`c` interval packing (no measurability assumption on `c ↦ π c`).
2. Exact-mean Theorem P lower bound `p * H0 - √(p(1-p)) * √(cF E) ≤ E_{1,c}[ψ_{a,b}]`.
3. Explicit suffix slack `D_neg ≤ 0` matching the 160-bit `arb` certificates directly,
 plus optional trivial-zero branch `u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0`. -/
theorem theoremS2_expected_cost
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {N d : ℕ}
    (dd : GwQ7.Design T N)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    {α β : ℝ} (hα : 0 ≤ α)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u_wf : Θ → T → Fin d → ℝ) (π : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (π c)]
    (hpow : ENNReal.ofReal β ≤
      ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u_wf (π c) φ))
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (hle : sched (Fin.last K) ≤ N)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j))
    (hsig : ∀ j θ m, GwQ7.signal (u_wf θ) m = GwQ7.signal (W j θ) (A j m))
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    -- Sparse DAG dual certificate (verified in 160-bit arb by `verify_s2_cert.py`):
    {M L : ℕ} (hM : 0 < M)
    (a_act : Fin L → ℕ) (b_act : Fin L → Fin K) (i_act : Fin L → Fin M)
    (hab : ∀ l, a_act l < (b_act l : ℕ) + 1)
    (w_act u_act s_act : Fin L → ℝ)
    (hw_nn : ∀ l, 0 ≤ w_act l)
    -- Interval-packing cut condition:
    (hpack : ∀ i : Fin M, ∀ v : Fin K,
      ∑ l ∈ univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        w_act l ≤ (1 : ℝ) / M)
    -- Pointwise validity of each active shell lower bound on bin I_{i_l}:
    (hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((π c).map (A (b_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (cF (b_act l) * E)
         u_act l ≤ (v₁ * p₀ - v₀) * σ ∧ s_act l ≤ H0 - v₁ * σ))
    -- Prefix/suffix Abel dual multipliers with suffix slack D_neg ≤ 0:
    (ν : Fin K → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (U_miss D_neg Λ : ℝ) (hDneg : D_neg ≤ 0) (hΛ_pos : 0 < Λ)
    (hU : U_miss ≤ ∑ l : Fin L, w_act l * u_act l)
    (hSuf : ∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * s_act l -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * s_act l)
    (hPref : ∀ r : Fin K,
      ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (sched r.succ : ℝ)) :
    ((1 - α) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - β)) / Λ ≤
      ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := by
  set P₀ := GwQ7.dataLaw (0 : T → ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  -- 1. Survival sequence q_j and cumulative null accept sequence P_fn
  let q_real : Fin K → ℝ := fun j => P₀.real {x | sched j.succ < τ (dd.tr x)}
  let P_fn : ℕ → ℝ := fun k => ∫ x, cumAcceptTest sched τ φ k (dd.tr x) ∂P₀
  let P_seq : Fin K → ℝ := fun j => P_fn ((j : ℕ) + 1)
  have hq_nn : ∀ j, 0 ≤ q_real j := fun _ => measureReal_nonneg
  have hq_anti : Antitone q_real := by
    intro j₁ j₂ h12
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    exact lt_of_le_of_lt (hmono (Fin.succ_le_succ_iff.2 h12)) hx
  have hP0 : P_fn 0 = 0 := by simp [P_fn, cumAcceptTest]
  have hP_nn : ∀ j : Fin K, 0 ≤ P_seq j := fun j =>
    integral_nonneg fun x => (cumAcceptTest_isStatisticalTest sched hτm hφ _).nonneg _
  have hP_le1 : ∀ j : Fin K, P_seq j ≤ 1 := fun j => by
    have htest := cumAcceptTest_isStatisticalTest sched hτm hφ ((j : ℕ) + 1)
    calc P_seq j = ∫ x, cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x) ∂P₀ := rfl
      _ ≤ ∫ _x, (1 : ℝ) ∂P₀ :=
          integral_mono ((htest.integrable _).comp_measurable dd.measurable_tr)
            (integrable_const 1) (fun x => htest.le_one _)
      _ = 1 := by simp
  have hP_mono : Monotone P_seq := by
    intro j₁ j₂ h12
    have h1 := cumAcceptTest_isStatisticalTest sched hτm hφ ((j₁ : ℕ) + 1)
    have h2 := cumAcceptTest_isStatisticalTest sched hτm hφ ((j₂ : ℕ) + 1)
    refine integral_mono ((h1.integrable _).comp_measurable dd.measurable_tr)
      ((h2.integrable _).comp_measurable dd.measurable_tr) fun x => ?_
    unfold cumAcceptTest
    have hne1 : (j₁ : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
    have hne2 : (j₂ : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
    have hle1 : (j₁ : ℕ) + 1 ≤ K := j₁.isLt
    have hle2 : (j₂ : ℕ) + 1 ≤ K := j₂.isLt
    simp only [hne1, hne2, ite_false, hle1, hle2, dite_true]
    have hms : sched ⟨(j₁ : ℕ) + 1, Nat.lt_succ_of_le hle1⟩ ≤
        sched ⟨(j₂ : ℕ) + 1, Nat.lt_succ_of_le hle2⟩ :=
      hmono (Fin.mk_le_mk.2 (Nat.succ_le_succ h12))
    split_ifs with ha hb
    · exact le_rfl
    · omega
    · exact sub_nonneg.2 (hφ.le_one _)
    · exact le_rfl
  have hPq : ∀ j : Fin K, 1 - α ≤ P_seq j + q_real j := by
    intro j
    have hlt_meas : MeasurableSet {x | sched j.succ < τ (dd.tr x)} :=
      measurableSet_lt measurable_const (hτm.comp dd.measurable_tr)
    have htest := cumAcceptTest_isStatisticalTest sched hτm hφ ((j : ℕ) + 1)
    have hi1 : Integrable (fun x => cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x)) P₀ :=
      (htest.integrable _).comp_measurable dd.measurable_tr
    have hi2 : Integrable (Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ))) P₀ :=
      (integrable_const (1 : ℝ)).indicator hlt_meas
    have hi3 : Integrable (fun x => φ (dd.tr x)) P₀ :=
      (hφ.integrable _).comp_measurable dd.measurable_tr
    have h1 : (1 : ℝ) ≤ ∫ x, ((cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x) +
        Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x) + φ (dd.tr x)) ∂P₀ := by
      calc (1 : ℝ) = ∫ _x, (1 : ℝ) ∂P₀ := by simp
        _ ≤ _ := integral_mono (integrable_const 1) ((hi1.add hi2).add hi3) fun x => by
            dsimp only [Pi.add_apply]
            unfold cumAcceptTest
            have hne : (j : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
            have hle' : (j : ℕ) + 1 ≤ K := j.isLt
            simp only [hne, ite_false, hle', dite_true]
            change 1 ≤ (if τ (dd.tr x) ≤ sched j.succ then 1 - φ (dd.tr x) else 0) +
              Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x + φ (dd.tr x)
            by_cases h : τ (dd.tr x) ≤ sched j.succ
            · have hn : x ∉ {x | sched j.succ < τ (dd.tr x)} := not_lt.2 h
              simp only [h, ite_true, Set.indicator_of_notMem hn]
              linarith
            · have hlt : x ∈ {x | sched j.succ < τ (dd.tr x)} := not_le.1 h
              simp only [h, ite_false, Set.indicator_of_mem hlt]
              linarith [hφ.nonneg (dd.tr x)]
    have hadd1 : ∫ x, ((cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x) +
        Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x) + φ (dd.tr x)) ∂P₀ =
        (∫ x, (cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x) +
          Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x) ∂P₀) +
        ∫ x, φ (dd.tr x) ∂P₀ := integral_add (hi1.add hi2) hi3
    have hadd2 : ∫ x, (cumAcceptTest sched τ φ ((j : ℕ) + 1) (dd.tr x) +
          Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x) ∂P₀ =
        P_seq j + q_real j := by
      rw [integral_add hi1 hi2]
      have hind : ∫ x, Set.indicator {x | sched j.succ < τ (dd.tr x)} (fun _ => (1 : ℝ)) x ∂P₀ =
          q_real j := by
        simpa only [Pi.one_def] using integral_indicator_one (μ := P₀) hlt_meas
      rw [hind]
    linarith
  -- 2. Null probability of each shell equals P_fn (b+1) - P_fn a
  have hshell_null : ∀ l : Fin L,
      ∫ x, shellAcceptTest sched τ φ (a_act l) (b_act l) (dd.tr x) ∂P₀ =
        P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l) := by
    intro l
    have hca := cumAcceptTest_isStatisticalTest sched hτm hφ (a_act l)
    have hsh := shellAcceptTest_isStatisticalTest sched hτm hφ (a_act l) (b_act l)
    have hi1 : Integrable (fun x => cumAcceptTest sched τ φ (a_act l) (dd.tr x)) P₀ :=
      (hca.integrable _).comp_measurable dd.measurable_tr
    have hi2 : Integrable (fun x => shellAcceptTest sched τ φ (a_act l) (b_act l) (dd.tr x)) P₀ :=
      (hsh.integrable _).comp_measurable dd.measurable_tr
    have hadd : P_fn (a_act l) + ∫ x, shellAcceptTest sched τ φ (a_act l) (b_act l) (dd.tr x) ∂P₀ =
        P_fn ((b_act l : ℕ) + 1) := by
      show (∫ x, cumAcceptTest sched τ φ (a_act l) (dd.tr x) ∂P₀) +
          ∫ x, shellAcceptTest sched τ φ (a_act l) (b_act l) (dd.tr x) ∂P₀ =
        ∫ x, cumAcceptTest sched τ φ ((b_act l : ℕ) + 1) (dd.tr x) ∂P₀
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (ae_of_all _ fun x =>
        cumAcceptTest_add_shell sched hmono τ φ (hab l) (dd.tr x))
    linarith
  -- 3. Pointwise-in-c shell lower bound for every active edge l and c ∈ I_{i_act l}
  have hshell_alt : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l ≤
        mixPower dd wt u_wf (π c) (cumAcceptTest sched τ φ ((b_act l : ℕ) + 1)) -
        mixPower dd wt u_wf (π c) (cumAcceptTest sched τ φ (a_act l)) := by
    intro l c hc
    set a := a_act l
    set b := b_act l
    set m := sched b.succ
    have hm : m ≤ N := (hmono (Fin.le_last b.succ)).trans hle
    set dP := prefix' dd m hm
    set ψ := shellAcceptPre sched τ φ a b
    have hψ : TauCeti.IsStatisticalTest ψ := shellAcceptPre_isStatisticalTest sched hτm hφ a b
    have hsh : TauCeti.IsStatisticalTest (shellAcceptTest sched τ φ a b) :=
      shellAcceptTest_isStatisticalTest sched hτm hφ a b
    have hψtr : ∀ x, ψ (dP.tr x) = shellAcceptTest sched τ φ a b (dd.tr x) := fun x => by
      rw [prefix_tr dd hm x]; exact shellAcceptPre_restr sched hmono hτ hφa (hab l) hm _
    have hframe : ∀ θ, dP.IsFrame (W b θ) := by
      intro θ z i i'
      have := hM1 b θ (pad N m z) i i'
      rw [← sum_castLE hm] at this
      exact this
    have hmp_diff : mixPower dd wt u_wf (π c) (shellAcceptTest sched τ φ a b) =
        mixPower dd wt u_wf (π c) (cumAcceptTest sched τ φ ((b : ℕ) + 1)) -
        mixPower dd wt u_wf (π c) (cumAcceptTest sched τ φ a) := by
      have hadd := mixPower_add dd wt u_wf (π c)
        (cumAcceptTest_isStatisticalTest sched hτm hφ a) hsh
        (cumAcceptTest_isStatisticalTest sched hτm hφ ((b : ℕ) + 1))
        (fun z => cumAcceptTest_add_shell sched hmono τ φ (hab l) z)
      linarith
    rw [← hmp_diff]
    have hmp_eq : mixPower dd wt u_wf (π c) (shellAcceptTest sched τ φ a b) =
        mixPower dP wt (W b) ((π c).map (A b)) ψ := by
      unfold mixPower
      refine Finset.sum_congr rfl fun θ _ => ?_
      refine congrArg (wt θ * ·) ?_
      rw [integral_map (hA b).aemeasurable ((measurable_power (hframe θ) hψ).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun amp => ?_)
      dsimp only
      rw [hsig b θ amp]
      exact integral_congr_ae (ae_of_all _ fun x => (hψtr x).symm)
    rw [hmp_eq]
    set p_l := ∫ x, ψ (dP.tr x) ∂P₀
    have hp_eq : p_l = P_fn ((b : ℕ) + 1) - P_fn a := by
      dsimp only [p_l]; simp_rw [hψtr]; exact hshell_null l
    have hp0 : 0 ≤ p_l := integral_nonneg fun x => hψ.nonneg _
    have hp1 : p_l ≤ 1 := by
      rw [show p_l = ∫ z, ψ z ∂(μn m) from size_eq hψ]
      calc ∫ z, ψ z ∂(μn m) ≤ ∫ _z, (1 : ℝ) ∂(μn m) :=
            integral_mono (hψ.integrable _) (integrable_const 1) hψ.le_one
        _ = 1 := by simp
    rw [← hp_eq]
    rcases hact l c hc with ⟨hu0, hus0⟩ | ⟨H0, E, p₀, hH0, hE, hp₀_pos, hp₀_lt, happrox, hu_le, hs_le⟩
    · have hmp_nn : 0 ≤ mixPower dP wt (W b) ((π c).map (A b)) ψ :=
        Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (integral_nonneg fun _ => (power_mem hψ).1)
      have hlin : s_act l * p_l + u_act l = (1 - p_l) * u_act l + p_l * (u_act l + s_act l) := by ring
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp1) hu0,
                 mul_nonpos_of_nonneg_of_nonpos hp0 hus0]
    · have hP := theoremP_data_approx_ge hw hw1 (hcF b) (hF b) dP hframe ((π c).map (A b)) hψ happrox
      have hsq := sqrt_concavity_le hp0 hp1 hp₀_pos hp₀_lt
      set v₀ := Real.sqrt (p₀ * (1 - p₀))
      set v₁ := (1 / 2 - p₀) / v₀
      set σ := Real.sqrt (cF b * E)
      have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
      have hmul : Real.sqrt (p_l * (1 - p_l)) * σ ≤ (v₀ + v₁ * (p_l - p₀)) * σ :=
        mul_le_mul_of_nonneg_right hsq hσ_nn
      have hs_mul : s_act l * p_l ≤ (H0 - v₁ * σ) * p_l :=
        mul_le_mul_of_nonneg_right hs_le hp0
      linarith
  -- 4. Pointwise-in-c interval packing on each bin I_i (Referee item 4, fix #1)
  have hpw0 : ∀ c, 0 ≤ mixPower dd wt u_wf (π c) φ := fun c =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (integral_nonneg fun _ => (power_mem hφ).1)
  let B_bin : Fin M → ℝ := fun i =>
    1 - (M : ℝ) * ∑ l ∈ univ.filter (fun l => i_act l = i),
      w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l)
  have hbin : ∀ i : Fin M, ∀ c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
      mixPower dd wt u_wf (π c) φ ≤ B_bin i := by
    intro i c hc
    let M_c : ℕ → ℝ := fun k => mixPower dd wt u_wf (π c) (cumAcceptTest sched τ φ k)
    have hMc0 : M_c 0 = 0 := by
      dsimp only [M_c, mixPower, cumAcceptTest]
      simp
    have hMc_mono : ∀ v : Fin K, M_c (v : ℕ) ≤ M_c ((v : ℕ) + 1) := by
      intro v
      refine mixPower_mono dd hw u_wf (π c)
        (cumAcceptTest_isStatisticalTest sched hτm hφ (v : ℕ))
        (cumAcceptTest_isStatisticalTest sched hτm hφ ((v : ℕ) + 1)) fun z => ?_
      unfold cumAcceptTest
      have hv1_ne : (v : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
      have hv1_le : (v : ℕ) + 1 ≤ K := v.isLt
      simp only [hv1_ne, ite_false, hv1_le, dite_true]
      by_cases hv0 : (v : ℕ) = 0
      · simp only [hv0, ite_true]
        split_ifs
        · exact sub_nonneg.2 (hφ.le_one z)
        · exact le_rfl
      · have hvK : (v : ℕ) ≤ K := v.isLt.le
        simp only [hv0, ite_false, hvK, dite_true]
        have hms : sched ⟨(v : ℕ), Nat.lt_succ_of_le hvK⟩ ≤
            sched ⟨(v : ℕ) + 1, Nat.lt_succ_of_le hv1_le⟩ :=
          hmono (Fin.mk_le_mk.2 (Nat.le_succ _))
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · exact sub_nonneg.2 (hφ.le_one z)
        · exact le_rfl
    have hMc_top : M_c K ≤ 1 - mixPower dd wt u_wf (π c) φ := by
      have hone_test : TauCeti.IsStatisticalTest (fun _ : Fin N → ℝ => (1 : ℝ)) :=
        ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
      have hmp1 : mixPower dd wt u_wf (π c) (fun _ => 1) = 1 := by
        unfold mixPower; simp [hw1]
      have hsum_test : TauCeti.IsStatisticalTest
          (fun z => φ z + cumAcceptTest sched τ φ K z) := by
        refine ⟨hφ.measurable.add (cumAcceptTest_isStatisticalTest sched hτm hφ K).measurable,
          fun z => ⟨add_nonneg (hφ.nonneg z)
            ((cumAcceptTest_isStatisticalTest sched hτm hφ K).nonneg z), ?_⟩⟩
        show φ z + cumAcceptTest sched τ φ K z ≤ 1
        unfold cumAcceptTest
        split_ifs <;> linarith [hφ.le_one z]
      have hadd := mixPower_add dd wt u_wf (π c) hφ
        (cumAcceptTest_isStatisticalTest sched hτm hφ K) hsum_test (fun _ => rfl)
      have hle1 := mixPower_mono dd hw u_wf (π c) hsum_test hone_test fun z => hsum_test.le_one z
      linarith
    have hpack_i : ∀ v : Fin K,
        ∑ l ∈ (univ.filter (fun l => i_act l = i)).filter
          (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)), w_act l ≤ (1 : ℝ) / M := by
      intro v
      have hfeq : (univ.filter (fun l => i_act l = i)).filter
            (fun l => a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)) =
          univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)) := by
        ext l; simp [and_assoc]
      rw [hfeq]; exact hpack i v
    have htel := interval_packing_telescope_real M_c hMc0 hMc_mono
      (univ.filter (fun l => i_act l = i)) a_act b_act w_act hab hpack_i
    have hsum_le : ∑ l ∈ univ.filter (fun l => i_act l = i),
        w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l) ≤
        ∑ l ∈ univ.filter (fun l => i_act l = i),
          w_act l * (M_c ((b_act l : ℕ) + 1) - M_c (a_act l)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hi : i_act l = i := (mem_filter.1 hl).2
      rw [← hi] at hc
      exact mul_le_mul_of_nonneg_left (hshell_alt l c hc) (hw_nn l)
    have h1 : ∑ l ∈ univ.filter (fun l => i_act l = i),
        w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l) ≤
        (1 : ℝ) / M * (1 - mixPower dd wt u_wf (π c) φ) :=
      hsum_le.trans (htel.trans (mul_le_mul_of_nonneg_left hMc_top (by positivity)))
    have h2 := mul_le_mul_of_nonneg_left h1 hMpos.le
    have hcancel : (M : ℝ) * ((1 : ℝ) / M * (1 - mixPower dd wt u_wf (π c) φ)) =
        1 - mixPower dd wt u_wf (π c) φ := by field_simp [hMpos.ne']
    dsimp only [B_bin]
    linarith
  -- 5. Integrate piecewise-constant B_bin via lintegral_Icc_le_bin_sum
  have hlint := lintegral_Icc_le_bin_sum hM (fun c => mixPower dd wt u_wf (π c) φ) hpw0 B_bin hbin
  have hsum_nn : 0 ≤ ∑ i : Fin M, (1 : ℝ) / M * B_bin i := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
    have hmem : ((i : ℝ) / M) ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hMpos.le⟩
    exact (hpw0 _).trans (hbin i _ hmem)
  have hβ_le : β ≤ ∑ i : Fin M, (1 : ℝ) / M * B_bin i :=
    (ENNReal.ofReal_le_ofReal_iff hsum_nn).1 (hpow.trans hlint)
  -- Simplify ∑_i (1/M) * B_bin i = 1 - ∑_l w_l u_l - ∑_j C_j P_j
  let C_vec : Fin K → ℝ := fun j =>
    (∑ l ∈ univ.filter (fun l => b_act l = j), w_act l * s_act l) -
    (∑ l ∈ univ.filter (fun l => a_act l = (j : ℕ) + 1), w_act l * s_act l)
  have hCP : ∑ l : Fin L, w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) =
      ∑ j : Fin K, C_vec j * P_seq j := by
    have hsplit : ∑ l : Fin L, w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) =
        (∑ l : Fin L, w_act l * s_act l * P_fn ((b_act l : ℕ) + 1)) -
        (∑ l : Fin L, w_act l * s_act l * P_fn (a_act l)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hb_sum : ∑ l : Fin L, w_act l * s_act l * P_fn ((b_act l : ℕ) + 1) =
        ∑ j : Fin K, (∑ l ∈ univ.filter (fun l => b_act l = j), w_act l * s_act l) * P_seq j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := b_act) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(mem_filter.1 hl).2]
    have ha_sum : ∑ l : Fin L, w_act l * s_act l * P_fn (a_act l) =
        ∑ j : Fin K, (∑ l ∈ univ.filter (fun l => a_act l = (j : ℕ) + 1), w_act l * s_act l) *
          P_seq j := by
      have hnz : ∑ l : Fin L, w_act l * s_act l * P_fn (a_act l) =
          ∑ l ∈ univ.filter (fun l => 0 < a_act l), w_act l * s_act l * P_fn (a_act l) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : 0 < a_act l
        · simp [h]
        · have ha0 : a_act l = 0 := by omega
          simp [h, ha0, hP0]
      rw [hnz]
      have hmaps : ∀ l ∈ univ.filter (fun l => 0 < a_act l),
          (⟨a_act l - 1, by
            have := hab l; have := (b_act l).isLt; omega⟩ : Fin K) ∈ (univ : Finset (Fin K)) :=
        fun _ _ => mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun l => 0 < a_act l)) (t := univ)
        (g := fun l => if h : 0 < a_act l then ⟨a_act l - 1, by
          have := hab l; have := (b_act l).isLt; omega⟩ else b_act l) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfeq : (univ.filter (fun l => 0 < a_act l)).filter
            (fun l => (if h : 0 < a_act l then (⟨a_act l - 1, by
              have := hab l; have := (b_act l).isLt; omega⟩ : Fin K) else b_act l) = j) =
          univ.filter (fun l => a_act l = (j : ℕ) + 1) := by
        ext l
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hpos, heq⟩
          simp only [hpos, dite_true] at heq
          have hval : a_act l - 1 = (j : ℕ) := congrArg Fin.val heq
          omega
        · intro heq
          have hpos : 0 < a_act l := by omega
          refine ⟨hpos, ?_⟩
          simp only [hpos, dite_true]
          exact Fin.ext (by simp [heq])
      rw [hfeq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(mem_filter.1 hl).2]
    rw [hsplit, hb_sum, ha_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [C_vec]; ring
  have hsum_B : ∑ i : Fin M, (1 : ℝ) / M * B_bin i =
      1 - (∑ l : Fin L, w_act l * u_act l) - ∑ j : Fin K, C_vec j * P_seq j := by
    have hstep : ∀ i : Fin M, (1 : ℝ) / M * B_bin i =
        (1 : ℝ) / M -
        (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * u_act l) -
        (∑ l ∈ univ.filter (fun l => i_act l = i),
          w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l))) := by
      intro i
      dsimp only [B_bin]
      have h1 : (1 : ℝ) / M * (1 - (M : ℝ) * ∑ l ∈ univ.filter (fun l => i_act l = i),
            w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l)) =
          (1 : ℝ) / M - ∑ l ∈ univ.filter (fun l => i_act l = i),
            w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l) := by
        field_simp [hMpos.ne']
      rw [h1]
      have h2 : ∑ l ∈ univ.filter (fun l => i_act l = i),
            w_act l * (s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) + u_act l) =
          (∑ l ∈ univ.filter (fun l => i_act l = i),
            w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l))) +
          (∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * u_act l) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      linarith
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hconst : ∑ _i : Fin M, (1 : ℝ) / M = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
    have hfu : ∑ i : Fin M, ∑ l ∈ univ.filter (fun l => i_act l = i), w_act l * u_act l =
        ∑ l : Fin L, w_act l * u_act l :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    have hfs : ∑ i : Fin M, ∑ l ∈ univ.filter (fun l => i_act l = i),
        w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) =
        ∑ l : Fin L, w_act l * s_act l * (P_fn ((b_act l : ℕ) + 1) - P_fn (a_act l)) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    rw [hconst, hfu, hfs, hCP]
  -- 6. Apply suffix Abel summation to C_vec and ν, then P_j + q_j ≥ 1 - α, then prefix Abel
  have hSuf_C : ∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤ ∑ j ∈ univ.filter (r ≤ ·), C_vec j := by
    intro r
    have hrew : ∑ j ∈ univ.filter (r ≤ ·), C_vec j =
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * s_act l -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * s_act l := by
      dsimp only [C_vec]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_fiberwise_of_maps_to (g := b_act)
          (s := univ.filter (fun l => r ≤ b_act l)) (t := univ.filter (r ≤ ·))
          (fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩)]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext l; simp only [mem_filter, mem_univ, true_and]
        have hrj : r ≤ j := (mem_filter.1 hj).2
        exact ⟨fun h => ⟨h ▸ hrj, h⟩, fun h => h.2⟩
      · rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun l => if h : (r : ℕ) + 1 ≤ a_act l then
            (⟨a_act l - 1, by have := hab l; have := (b_act l).isLt; omega⟩ : Fin K) else r)
          (s := univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l))
          (t := univ.filter (r ≤ ·))
          (fun l hl => by
            have hle' : (r : ℕ) + 1 ≤ a_act l := (mem_filter.1 hl).2
            rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
            simp only [hle', dite_true]; change (r : ℕ) ≤ a_act l - 1; omega)]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext l; simp only [mem_filter, mem_univ, true_and]
        have hrj : (r : ℕ) ≤ (j : ℕ) := (mem_filter.1 hj).2
        constructor
        · intro heq
          have hle' : (r : ℕ) + 1 ≤ a_act l := by omega
          refine ⟨hle', ?_⟩
          simp only [hle', dite_true]
          exact Fin.ext (by simp [heq])
        · rintro ⟨hle', heq⟩
          simp only [hle', dite_true] at heq
          have hval : a_act l - 1 = (j : ℕ) := congrArg Fin.val heq
          omega
    rw [hrew]
    exact hSuf r
  have hsuf := suffix_abel_nondecreasing_real ν C_vec P_seq hP_nn hP_le1 hP_mono hDneg hSuf_C
  have hν_Pq : (1 - α) * ∑ j : Fin K, ν j ≤
      (∑ j : Fin K, ν j * P_seq j) + ∑ j : Fin K, ν j * q_real j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hPq j) (hν_nn j)
    linarith
  have habel := abel_sum_bound sched hsched0 hmono q_real ν hq_anti hq_nn hΛ_pos.le hPref
  have hgrid := expected_stopping_time_ge_grid (P₀ := P₀) (hτm.comp dd.measurable_tr)
    (fun x => hτN _) sched hsched0 hmono hle q_real (fun _ => le_rfl)
  change ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q_real j ≤
    ∫ x, (τ (dd.tr x) : ℝ) ∂P₀ at hgrid
  change ((1 - α) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - β)) / Λ ≤
    ∫ x, (τ (dd.tr x) : ℝ) ∂P₀
  rw [div_le_iff₀ hΛ_pos]
  nlinarith [mul_le_mul_of_nonneg_left hgrid hΛ_pos.le]

end GWCeiling.Q11

/-! ### 8. Q12 Depth Monotonicity & Region Corollary for Theorem S2 -/

namespace GWCeiling.Q12

open GWCeiling.Q10 GWCeiling.Q11

/-- Depth monotonicity of the Theorem S2 certificate (`D ≤ D'`): identical to `cert_mono_depth`
via Mehler garbling `approx_garble`. -/
theorem certS2_mono_depth {d K M L : ℕ}
    (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ)) (hA : ∀ j, Measurable (A j))
    (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (cF : Fin K → ℝ)
    (b_act : Fin L → Fin K) (i_act : Fin L → Fin M)
    (u_act s_act : Fin L → ℝ)
    {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    (hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A (b_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (cF (b_act l) * E)
         u_act l ≤ (v₁ * p₀ - v₀) * σ ∧ s_act l ≤ H0 - v₁ * σ)) :
    ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D' c).map (A (b_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (cF (b_act l) * E)
         u_act l ≤ (v₁ * p₀ - v₀) * σ ∧ s_act l ≤ H0 - v₁ * σ) := by
  intro l c hc
  have hD' : 0 < D' := hD.trans_le hDD
  have hs : (D / D') ^ 2 ≤ 1 := by
    have h0 : 0 ≤ D / D' := (div_pos hD hD').le
    have h1 : D / D' ≤ 1 := (div_le_one hD').2 hDD
    nlinarith
  rcases hact l c hc with htriv | ⟨H0, E, p₀, hH0, hE, hp0, hp1, hAc, hb⟩
  · exact Or.inl htriv
  · have : IsProbabilityMeasure ((depthPrior ν D c).map (A (b_act l))) := inferInstance
    refine Or.inr ⟨H0, E, p₀, hH0, hE, hp0, hp1, ?_, hb⟩
    rw [depthPrior_map ν (hA (b_act l)) (hAlin (b_act l)) hD c]
    exact approx_garble _ hs hAc

/-- Region form of Theorem S2: a single Theorem S2 certificate at `(Cmax, D)` excludes
population power `≥ β` for every adaptive algorithm at every `(C', D')` with `C' ≤ Cmax`, `D ≤ D'`. -/
theorem powerS2_lt_of_cert_region
    {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T] {N d : ℕ}
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u_wf : Θ → T → Fin d → ℝ) (ν_p : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν_p c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u_wf θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α)
    {M L : ℕ} (hM : 0 < M)
    (a_act : Fin L → ℕ) (b_act : Fin L → Fin K) (i_act : Fin L → Fin M)
    (hab : ∀ l, a_act l < (b_act l : ℕ) + 1)
    (w_act u_act s_act : Fin L → ℝ) (hw_nn : ∀ l, 0 ≤ w_act l)
    (hpack : ∀ i : Fin M, ∀ v : Fin K,
      ∑ l ∈ univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        w_act l ≤ (1 : ℝ) / M)
    {D : ℝ} (hD : 0 < D)
    (hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν_p D c).map (A (b_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (cF (b_act l) * E)
         u_act l ≤ (v₁ * p₀ - v₀) * σ ∧ s_act l ≤ H0 - v₁ * σ))
    (ν : Fin K → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (U_miss D_neg Λ : ℝ) (hDneg : D_neg ≤ 0) (hΛ_pos : 0 < Λ)
    (hU : U_miss ≤ ∑ l : Fin L, w_act l * u_act l)
    (hSuf : ∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * s_act l -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * s_act l)
    (hPref : ∀ r : Fin K,
      ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (sched r.succ : ℝ))
    {Cmax : ℝ} (hL : Cmax < ((1 - α) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - β)) / Λ)
    {C' D' : ℝ} (hCC : C' ≤ Cmax) (hDD : D ≤ D')
    (dd : GwQ7.Design T N) (hle : sched (Fin.last K) ≤ N)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < sched j.succ),
      W j θ (dd.pos k z) i * W j θ (dd.pos k z) i' = if i = i' then 1 else 0)
    (τ : (Fin N → ℝ) → ℕ) (hτm : Measurable τ) (hτN : ∀ z, τ z ≤ N) (hτ : StopAdapted τ)
    {φ : (Fin N → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) (hφa : DecAdapted τ φ)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (hcost : ∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ C') :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (mixPower dd wt u_wf (depthPrior ν_p D' c) φ) <
      ENNReal.ofReal β := by
  by_contra hcon
  push Not at hcon
  have hact' := certS2_mono_depth ν_p A hA hAlin cF b_act i_act u_act s_act hD hDD hact
  have hS2 := theoremS2_expected_cost dd τ hτm hτN hτ hφ hφa hα hlevel wt hw hw1 u_wf
    (depthPrior ν_p D') hcon sched hsched0 hmono hle W A hA hsig hM1 cF hcF hF hM
    a_act b_act i_act hab w_act u_act s_act hw_nn hpack hact' ν hν_nn U_miss D_neg Λ
    hDneg hΛ_pos hU hSuf hPref
  linarith

end GWCeiling.Q12

/-! ### 9. Q13 RAM Operations Corollary for Theorem S2 (`E₀[ops] ≥ 1.5 * E₀[τ]`) -/

namespace GWCeiling.Q13

open GWCeiling.Q10 GWCeiling.Q11 GWCeiling.Q12 Prog

/-- **Theorem S2 in elementary RAM operations.** Direct drop-in upgrade of `Q13.ops_power_lt`
from Theorem P to Theorem S2 via `Q13.lazy_reduction` (arity `a = 2` gives `Cops ≤ 1.5 * Cmax`). -/
theorem opsS2_power_lt
    {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {Θ : Type*} [Fintype Θ] {d : ℕ}
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u_wf : Θ → T → Fin d → ℝ) (ν_p : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν_p c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u_wf θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α)
    {M L : ℕ} (hM : 0 < M)
    (a_act : Fin L → ℕ) (b_act : Fin L → Fin K) (i_act : Fin L → Fin M)
    (hab : ∀ l, a_act l < (b_act l : ℕ) + 1)
    (w_act u_act s_act : Fin L → ℝ) (hw_nn : ∀ l, 0 ≤ w_act l)
    (hpack : ∀ i : Fin M, ∀ v : Fin K,
      ∑ l ∈ univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        w_act l ≤ (1 : ℝ) / M)
    {D : ℝ} (hD : 0 < D)
    (hact : ∀ l : Fin L, ∀ c ∈ Set.Icc ((i_act l : ℝ) / M) (((i_act l : ℕ) + 1 : ℝ) / M),
      (u_act l ≤ 0 ∧ u_act l + s_act l ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν_p D c).map (A (b_act l))) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (cF (b_act l) * E)
         u_act l ≤ (v₁ * p₀ - v₀) * σ ∧ s_act l ≤ H0 - v₁ * σ))
    (ν : Fin K → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (U_miss D_neg Λ : ℝ) (hDneg : D_neg ≤ 0) (hΛ_pos : 0 < Λ)
    (hU : U_miss ≤ ∑ l : Fin L, w_act l * u_act l)
    (hSuf : ∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * s_act l -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * s_act l)
    (hPref : ∀ r : Fin K,
      ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (sched r.succ : ℝ))
    {Cmax : ℝ} (hL : Cmax < ((1 - α) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - β)) / Λ)
    {D' : ℝ} (hDD : D ≤ D')
    {a : ℕ} (p : Prog T) (hWF : WF a p) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((lazyDesign p hp).pos k z) i * W j θ ((lazyDesign p hp).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    {Cops : ℝ} (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cops)
    (hbudget : (a : ℝ) * Cops ≤ (a + 1) * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p wt u_wf (depthPrior ν_p D' c)) <
      ENNReal.ofReal β := by
  obtain ⟨hτ, hφa, hτm, hτN, hx⟩ := lazy_reduction a p hWF hp
  have hφ : TauCeti.IsStatisticalTest (lazyDec p) :=
    ⟨hout.1.comp (measurable_xfill hp _), fun z => hout.2 _⟩
  have hlevel' : ∫ x, lazyDec p ((lazyDesign p hp).tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simp only [fun x => (hx x).1]; exact hlevel
  have hcost' : ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax := by
    have hpt : ∀ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤ (a / (a + 1) : ℝ) * cost p x := by
      intro x
      have h := (hx x).2.2
      have h' : ((a + 1 : ℕ) : ℝ) * (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤
          (a : ℝ) * (cost p x : ℝ) := by exact_mod_cast h
      push_cast at h'
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)
        ≤ ∫ x, (a / (a + 1) : ℝ) * cost p x ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
            (hcostI.const_mul _) (ae_of_all _ hpt)
      _ = (a / (a + 1) : ℝ) * ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := integral_const_mul _ _
      _ ≤ (a / (a + 1) : ℝ) * Cops := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ ≤ Cmax := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  have hmain := powerS2_lt_of_cert_region wt hw hw1 u_wf ν_p sched hsched0 hmono W A hA hAlin hsig
    cF hcF hF hα hM a_act b_act i_act hab w_act u_act s_act hw_nn hpack hD hact
    ν hν_nn U_miss D_neg Λ hDneg hΛ_pos hU hSuf hPref hL (C' := Cmax) le_rfl hDD
    (lazyDesign p hp) hle hM1 (lazyStop p) hτm hτN hτ hφ hφa hlevel' hcost'
  simpa only [mixPower_lazy] using hmain

end GWCeiling.Q13

/-! ### 10. Conditional Fixed-Set / Predetermined-Order Chirp Bound Helpers (`GWCeiling.D1`) -/

namespace GWCeiling.D1

/-- Elementary 1D Gaussian majorant used in Theorems F2 & F3: `(1 - |u|)₊ ≤ exp (-2 u²)`. -/
lemma triangle_le_gauss2 (u : ℝ) : max (0 : ℝ) (1 - |u|) ≤ Real.exp (-2 * u ^ 2) := by
  refine max_le (Real.exp_pos _).le ?_
  set t := |u|
  have ht0 : 0 ≤ t := abs_nonneg u
  have hsq : u ^ 2 = t ^ 2 := (sq_abs u).symm
  rw [hsq]
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (2 * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (-Real.exp (2 * x ^ 2) * (2 * x - 1) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      rw [zero_sub] at hsub
      exact hsub
    have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      convert hp using 1; ring
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (2 * y ^ 2)) (Real.exp (2 * x ^ 2) * (4 * x)) x :=
      h2.exp
    convert h1.mul h3 using 1; ring
  have hanti : Antitone f := antitone_of_deriv_nonpos
    (fun x => (hderiv x).differentiableAt) fun x => by
      rw [(hderiv x).deriv]
      nlinarith [Real.exp_pos (2 * x ^ 2), sq_nonneg (2 * x - 1)]
  have hft : f t ≤ f 0 := hanti ht0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hft
  have hexp_pos : 0 < Real.exp (-2 * t ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hft hexp_pos.le
  have hcancel : f t * Real.exp (-2 * t ^ 2) = 1 - t := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add]
    have : 2 * t ^ 2 + -2 * t ^ 2 = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  linarith

/-- Exact Laguerre variance bound with universal overlap moments `(μ₁, μ₂, μ₃)`
(extending Theorem F's `Var₀(g_S) ≤ Var₀(h) * μ₁` to order `m = 3`).
Note: includes the natural nonnegativity hypothesis `hμ_nn : ∀ m, 0 ≤ μ m` (singular-value
moments are nonnegative), ensuring summability of `c (m+1) * μ (m+1)`. -/
theorem laguerre_var_le_mu3
    {c₁ c₂ V_h μ₁ μ₂ μ₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hrem : 0 ≤ V_h - c₁ - c₂)
    (hμ32 : μ₃ ≤ μ₂) (hμ21 : μ₂ ≤ μ₁)
    (c : ℕ → ℝ) (μ : ℕ → ℝ)
    (hc_nn : ∀ m, 0 ≤ c m) (hμ_nn : ∀ m, 0 ≤ μ m) (hμ_mono : Antitone μ)
    (hμ1 : μ 1 ≤ μ₁) (hμ2 : μ 2 ≤ μ₂) (hμ3 : μ 3 ≤ μ₃)
    (hsum_c : HasSum (fun m => c (m + 1)) V_h)
    (hc1_eq : c 1 = c₁) (hc2_eq : c 2 = c₂) :
    ∑' m, c (m + 1) * μ (m + 1) ≤ c₁ * μ₁ + c₂ * μ₂ + (V_h - c₁ - c₂) * μ₃ := by
  have hs_c : Summable (fun m => c (m + 1)) := hsum_c.summable
  have hs_prod : Summable (fun m => c (m + 1) * μ (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hc_nn _) (hμ_nn _))
      (fun m => mul_le_mul_of_nonneg_left (hμ_mono (Nat.succ_le_succ (Nat.zero_le m))) (hc_nn _))
      (hs_c.mul_right (μ 1))
  have hsplit_prod : ∑' m, c (m + 1) * μ (m + 1) =
      c 1 * μ 1 + c 2 * μ 2 + ∑' m, c (m + 3) * μ (m + 3) := by
    rw [hs_prod.tsum_eq_zero_add]
    have hs1 : Summable (fun m => c (m + 2) * μ (m + 2)) :=
      (summable_nat_add_iff 1).2 hs_prod
    rw [hs1.tsum_eq_zero_add]
    ring
  have hs_c2 : Summable (fun m => c (m + 3)) := (summable_nat_add_iff 2).2 hs_c
  have hsplit_c : ∑' m, c (m + 3) = V_h - c₁ - c₂ := by
    have h1 : V_h = ∑' m, c (m + 1) := hsum_c.tsum_eq.symm
    rw [hs_c.tsum_eq_zero_add] at h1
    have hs1 : Summable (fun m => c (m + 2)) := (summable_nat_add_iff 1).2 hs_c
    rw [hs1.tsum_eq_zero_add] at h1
    linarith [hc1_eq, hc2_eq]
  have hs_prod2 : Summable (fun m => c (m + 3) * μ (m + 3)) :=
    (summable_nat_add_iff 2).2 hs_prod
  have htail : ∑' m, c (m + 3) * μ (m + 3) ≤ (V_h - c₁ - c₂) * μ₃ := by
    calc ∑' m, c (m + 3) * μ (m + 3)
        ≤ ∑' m, c (m + 3) * μ₃ :=
          hs_prod2.tsum_le_tsum
            (fun m => mul_le_mul_of_nonneg_left
              ((hμ_mono (show 3 ≤ m + 3 by omega)).trans hμ3) (hc_nn _))
            (hs_c2.mul_right μ₃)
      _ = (∑' m, c (m + 3)) * μ₃ := tsum_mul_right
      _ = (V_h - c₁ - c₂) * μ₃ := by rw [hsplit_c]
  have ht1 : c 1 * μ 1 ≤ c₁ * μ₁ := by rw [hc1_eq]; exact mul_le_mul_of_nonneg_left hμ1 hc₁
  have ht2 : c 2 * μ 2 ≤ c₂ * μ₂ := by rw [hc2_eq]; exact mul_le_mul_of_nonneg_left hμ2 hc₂
  linarith

end GWCeiling.D1
