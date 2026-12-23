-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgFootprint
import GwExponent.Algebra.YgGrowth
import GwExponent.Theorems

/-!
# Yg assembly: the robust headline for the GW family without footprint hypothesis

Statements:
* `yg_gwSignal_measurable`: `λ ↦ gwSignal U t B D κ λ` is measurable (continuous: `U` is linear on a finite-dimensional
  space).
* `yg_headline_pkg` (byte-identical to `yg_exponent_twelve_robust_gw` in `YgMain.lean`).
Source:, plan item 5; `exponent_twelve_robust` (`Theorems.lean:502`), checked binder by binder.

Proof (headline). `η, D₁` from `exponent_twelve_robust m hα hαπ hε`; `C, a` from `yg_footprint_gw_pkg L Mμ hL hM`;
`D₂ ≥ 2` from `yg_growth C hC a b κmax η hη`; `D₀ = max D₁ D₂`. For `D ≥ D₀`, apply the robust theorem with
`Λ = ℝ × ℝ × ℝ`, `s = gwSignal U t B D κ` (measurable), and the footprint hypothesis
`∫ |Tm(s,…,s)|^{12/l} dμ ≤ ofReal(C (1+log T)^a κ⁶ D^{-12}) ofReal(mfrob2^{6/l}) ≤ ofReal(D^{-12+η}) ofReal(mfrob2^{6/l})`
(`yg_footprint_gw_pkg`, then `yg_growth` with `2 ≤ T` from `yeRegime`, `mul_le_mul' · le_rfl`, `ENNReal.ofReal_le_ofReal`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The GW signal is measurable in the source parameters. -/
theorem yg_gwSignal_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ) (B D κ : ℝ) :
    Measurable (gwSignal U t B D κ) := by
  have hU : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hc : Continuous (fun lam : ℝ × ℝ × ℝ => ygChirp t B D κ lam) := by
    refine continuous_pi fun j => ?_
    unfold ygChirp dot3
    fun_prop
  exact (hU.comp hc).measurable

/-- Package version of `yg_exponent_twelve_robust_gw` (identical statement). -/
theorem yg_headline_pkg (m : ℕ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε)
    (b L Mμ κmax : ℝ) (hL : 1 ≤ L) (hM : 0 ≤ Mμ) :
    ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (T B κ : ℝ), yeRegime L T B t → T ≤ D ^ b → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal Mμ • volume.restrict (yeBox L) →
      ∀ (P : Prog m) (K τ : ℝ), 1 ≤ K → K ≤ D ^ η → D ^ (-η) ≤ τ → τ ≤ 1 →
        (∀ M, γ d {x | ¬ Regular P x M K} ≤ ENNReal.ofReal ((π - α) / 4)) →
        γ d {x | ∃ i, (run0 P x i).out = some true} ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ x, μ {q | RobustAlarm P (x + gwSignal U t B D κ q) τ} ∂(γ d) →
        ENNReal.ofReal (D ^ (12 - ε)) ≤ expWork (d := d) P := by
  obtain ⟨η, hη, D₁, hrob⟩ := exponent_twelve_robust m hα hαπ hε
  obtain ⟨C, hC, a, hfoot⟩ := yg_footprint_gw_pkg L Mμ hL hM
  obtain ⟨D₂, hD₂, hgrow⟩ := yg_growth C hC a b κmax η hη
  refine ⟨η, hη, max D₁ D₂, fun D hD n d U hU t T B κ hreg hTD hκ hκm μ _ hμ P K τ hK1 hKD hτ1 hτ2
    hirr hα' hpow => ?_⟩
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD2 : D₂ ≤ D := le_trans (le_max_right _ _) hD
  have hD0 : 0 < D := by linarith
  refine hrob D hD1 d P (ℝ × ℝ × ℝ) μ (gwSignal U t B D κ) (yg_gwSignal_measurable U t B D κ) K τ hK1 hKD
    hτ1 hτ2 (fun l hl1 hl5 Tm => ?_) hirr hα' hpow
  refine (hfoot n d U hU t T B D κ hreg hD0 hκ μ hμ l hl1 hl5 Tm).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hgrow D hD2 T hreg.2.1 hTD κ hκ hκm)) le_rfl

end GwExponent.Algebra
