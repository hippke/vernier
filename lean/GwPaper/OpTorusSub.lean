-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpTorusSub: the circular phases `φ + 2ψ`, `φ − 2ψ` are uniform and independent

For `G` continuous and `2π`-periodic in both arguments:
`∫_ψ ∫_φ G(φ + 2ψ, φ − 2ψ) = ∫_α ∫_β G(α, β)` over `[0, 2π]²`.

## Proof plan
1. For fixed `ψ`, `φ ↦ G(φ + 2ψ, φ − 2ψ)` is `2π`-periodic; shift `φ ↦ φ − 2ψ`
   (`Function.Periodic.intervalIntegral_add_eq`, `intervalIntegral.integral_comp_sub_right`):
   inner integral `= ∫_φ G(φ, φ − 4ψ)` (periodicity in the second argument: `φ − 2ψ − 2ψ`).
2. Swap the order (`intervalIntegral_integral_swap` / `MeasureTheory.integral_integral_swap` for a continuous integrand on a
   compact rectangle: `ContinuousOn.integrableOn_compact`).
3. For fixed `φ`: `∫₀^{2π} G(φ, φ − 4ψ) dψ = (1/4) ∫₀^{8π} G(φ, φ − x) dx` (`intervalIntegral.integral_comp_mul_left`)
   `= ∫₀^{2π} G(φ, φ − x) dx` (four periods: `Function.Periodic.intervalIntegral_add_eq_add` /
   `Function.Periodic.intervalIntegral_add_zsmul_eq`, or `intervalIntegral.integral_add_adjacent_intervals` three times)
   `= ∫₀^{2π} G(φ, β) dβ` (`intervalIntegral.integral_comp_sub_left` and periodicity).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_torus_sub (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G))
    (h1 : ∀ a b, G (a + 2 * π) b = G a b) (h2 : ∀ a b, G a (b + 2 * π) = G a b) :
    ∫ ψ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), G (φ + 2 * ψ) (φ - 2 * ψ) =
      ∫ α in (0 : ℝ)..(2 * π), ∫ β in (0 : ℝ)..(2 * π), G α β := by
  have hper2 : ∀ a, Function.Periodic (fun b => G a b) (2 * π) := fun a b => h2 a b
  have hper1 : ∀ b, Function.Periodic (fun a => G a b) (2 * π) := fun b a => h1 a b
  have hcont2 : ∀ a, Continuous (fun b => G a b) := fun a =>
    hG.comp (continuous_const.prodMk continuous_id)
  -- Step 1
  have step1 : ∀ ψ : ℝ, ∫ φ in (0 : ℝ)..(2 * π), G (φ + 2 * ψ) (φ - 2 * ψ) =
      ∫ φ in (0 : ℝ)..(2 * π), G φ (φ - 4 * ψ) := by
    intro ψ
    have hF : Function.Periodic (fun φ => G (φ + 2 * ψ) (φ - 2 * ψ)) (2 * π) := by
      intro φ
      have e1 : φ + 2 * π + 2 * ψ = (φ + 2 * ψ) + 2 * π := by ring
      have e2 : φ + 2 * π - 2 * ψ = (φ - 2 * ψ) + 2 * π := by ring
      simp only [e1, e2, h1, h2]
    have := hF.intervalIntegral_add_eq 0 (-(2 * ψ))
    have h3 : ∫ φ in (0 : ℝ)..(2 * π), G (φ - 2 * ψ + 2 * ψ) (φ - 2 * ψ - 2 * ψ)
        = ∫ x in (0 - 2 * ψ)..(2 * π - 2 * ψ), G (x + 2 * ψ) (x - 2 * ψ) :=
      intervalIntegral.integral_comp_sub_right (fun x => G (x + 2 * ψ) (x - 2 * ψ)) (2 * ψ)
    have h4 : ∫ φ in (0 : ℝ)..(2 * π), G φ (φ - 4 * ψ)
        = ∫ φ in (0 : ℝ)..(2 * π), G (φ - 2 * ψ + 2 * ψ) (φ - 2 * ψ - 2 * ψ) := by
      apply intervalIntegral.integral_congr
      intro φ _
      simp only
      have e1 : φ - 2 * ψ + 2 * ψ = φ := by ring
      have e2 : φ - 2 * ψ - 2 * ψ = φ - 4 * ψ := by ring
      rw [e1, e2]
    rw [h4, h3]
    simp only [zero_add] at this
    have e0 : (0 : ℝ) - 2 * ψ = -(2 * ψ) := by ring
    have e3 : 2 * π - 2 * ψ = -(2 * ψ) + 2 * π := by ring
    rw [e0, e3]
    exact this
  simp_rw [step1]
  -- Step 2: swap
  have hcont : Continuous (fun p : ℝ × ℝ => G p.2 (p.2 - 4 * p.1)) := by
    exact hG.comp (continuous_snd.prodMk (continuous_snd.sub (continuous_const.mul continuous_fst)))
  have hint : IntegrableOn (Function.uncurry (fun ψ φ : ℝ => G φ (φ - 4 * ψ)))
      (Set.uIoc (0 : ℝ) (2 * π) ×ˢ Set.uIoc (0 : ℝ) (2 * π)) := by
    have hcu : ContinuousOn (Function.uncurry (fun ψ φ : ℝ => G φ (φ - 4 * ψ)))
        (Set.uIcc (0 : ℝ) (2 * π) ×ˢ Set.uIcc (0 : ℝ) (2 * π)) := hcont.continuousOn
    have := hcu.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
      (isCompact_uIcc.prod isCompact_uIcc)
    exact this.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hint]
  apply intervalIntegral.integral_congr
  intro φ _
  simp only
  -- Step 3
  have hf : Function.Periodic (fun x => G φ (φ - x)) (2 * π) := by
    intro x
    have e : φ - (x + 2 * π) = (φ - x) - 2 * π := by ring
    simp only [e]
    exact (hper2 φ).sub_eq (φ - x)
  have hfc : Continuous (fun x => G φ (φ - x)) := (hcont2 φ).comp (continuous_const.sub continuous_id)
  have hint' : ∀ t₁ t₂ : ℝ, IntervalIntegrable (fun x => G φ (φ - x)) MeasureSpace.volume t₁ t₂ :=
    fun t₁ t₂ => hfc.intervalIntegrable t₁ t₂
  have h4 := hf.intervalIntegral_add_zsmul_eq 4 0 hint'
  simp only [zero_add] at h4
  have hscale : ∫ ψ in (0 : ℝ)..(2 * π), G φ (φ - 4 * ψ) =
      (4 : ℝ)⁻¹ • ∫ x in (4 * 0 : ℝ)..(4 * (2 * π)), G φ (φ - x) :=
    intervalIntegral.integral_comp_mul_left (fun x => G φ (φ - x)) (by norm_num : (4 : ℝ) ≠ 0)
  have h4' : ∫ x in (0 : ℝ)..(4 * (2 * π)), G φ (φ - x) = 4 * ∫ x in (0 : ℝ)..(2 * π), G φ (φ - x) := by
    have e : ((4 : ℤ) • (2 * π) : ℝ) = 4 * (2 * π) := by simp
    rw [e] at h4
    rw [h4]; simp
  rw [hscale, mul_zero, h4']
  simp only [smul_eq_mul]
  have h5 : ∫ x in (0 : ℝ)..(2 * π), G φ (φ - x) = ∫ x in (φ - 2 * π)..(φ - 0), G φ x :=
    intervalIntegral.integral_comp_sub_left (fun x => G φ x) φ
  rw [show (4 : ℝ)⁻¹ * (4 * ∫ x in (0 : ℝ)..(2 * π), G φ (φ - x)) = ∫ x in (0 : ℝ)..(2 * π), G φ (φ - x) by
    field_simp, h5]
  have h6 := (hper2 φ).intervalIntegral_add_eq (φ - 2 * π) 0
  simp only [sub_add_cancel, zero_add] at h6
  rw [sub_zero, h6]

end GwPaper.Op
