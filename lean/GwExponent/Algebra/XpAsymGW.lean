-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpAsym
import GwExponent.Algebra.XpGW
import GwExponent.Theorems

/-!
# Part Xp: asymptotic form for the GW family (package `XpAsymGW`)

Source: as `XpAsym`, instance `gwSignal` with the hypotheses of `exponent_twelve_gw_footprint` (Theorems.lean) and
one regime hypothesis: the total signal energy `‖gwSignal‖² = n κ/(D²B)` is at most `(log D)^b` (detection-threshold
SNR² is polylogarithmic; the bound degrades as `H^8`, see report).

Plan: apply `xp_exponent_twelve (max b 0) (8 κmax⁶ CT)` (outside the `∀ D`), take `D₀' := max D₀ (exp 1)`; for
`D ≥ D₀'` instantiate with `Λ := ℝ × ℝ × ℝ`, `s := gwSignal U t B D κ` (`xp_gw_measurable`),
`H := max 1 (n κ/(D²B))` (`1 ≤ H`; `H ≤ (log D)^{max b 0}` since `log D ≥ 1`: `Real.rpow_le_rpow_of_exponent_le`,
`Real.one_le_rpow`), `‖s l‖² = n κ/(D²B) ≤ H` (`xp_gw_normSq`), flat envelope `e q := |J q| κ/(D²B)`
(`xp_gw_segEnergy`, `xp_gw_sum_card`; `∑ e ≤ n κ/(D²B) ≤ H`), moments from `exponent_twelve_gw_footprint`
(`0 < D`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xp_exponent_twelve_gw (b κmax CT : ℝ) (hCT : 0 ≤ CT) {α π : ℝ} (hα : 0 ≤ α)
    (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (B κ : ℝ), 0 < B → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
      (∀ Kc : Matrix (Fin n) (Fin n) ℂ,
        ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
          ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
      n * (κ / (D ^ 2 * B)) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdapted U (bank j)) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cε, hc, hmain⟩ := xp_exponent_twelve (max b 0) (8 * κmax ^ 6 * CT) hα hαπ hε
  refine ⟨max D₀ (Real.exp 1), cε, hc, fun D hDD n d U hU t B κ hB hκ hκm μ hμ htr hreg R hR1
    ι bank S hpass hgw hdim hsum hπ => ?_⟩
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hDD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
  have hlog1 : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]; exact hDe
  have hc0 : 0 ≤ κ / (D ^ 2 * B) := div_nonneg hκ (mul_nonneg (sq_nonneg D) hB.le)
  -- the energy bound H := max 1 (n κ/(D²B))
  have hH1 : (1 : ℝ) ≤ max 1 ((n : ℝ) * (κ / (D ^ 2 * B))) := le_max_left _ _
  have hHb : max 1 ((n : ℝ) * (κ / (D ^ 2 * B))) ≤ Real.log D ^ (max b 0) := by
    apply max_le
    · exact Real.one_le_rpow hlog1 (le_max_right _ _)
    · exact hreg.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
  have hnorm : ∀ lam : ℝ × ℝ × ℝ,
      ‖gwSignal U t B D κ lam‖ ^ 2 ≤ max 1 ((n : ℝ) * (κ / (D ^ 2 * B))) := by
    intro lam
    rw [xp_gw_normSq U hU t hB hDpos hκ lam]
    exact le_max_right _ _
  have hmom : ∀ g : Gate d, ∫⁻ lam, ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6) ∂μ ≤
      ENNReal.ofReal (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) :=
    fun g => exponent_twelve_gw_footprint U hU t hB hDpos hκ hκm hCT μ htr g
  have henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q lam, ‖((bank j).V q).starProjection (gwSignal U t B D κ lam)‖ ^ 2 ≤ e q) ∧
        ∑ q, e q ≤ max 1 ((n : ℝ) * (κ / (D ^ 2 * B))) := by
    intro j hj
    obtain ⟨J, hJd, hJv⟩ := hgw j hj
    refine ⟨fun q => ((J q).card : ℝ) * (κ / (D ^ 2 * B)), fun q lam =>
      xp_gw_segEnergy U hU t hB hDpos hκ ((bank j).V q) (J q) (hJv q) lam, ?_⟩
    show ∑ q, ((J q).card : ℝ) * (κ / (D ^ 2 * B)) ≤ max 1 ((n : ℝ) * (κ / (D ^ 2 * B)))
    rw [← Finset.sum_mul]
    calc (∑ q, ((J q).card : ℝ)) * (κ / (D ^ 2 * B))
        ≤ (n : ℝ) * (κ / (D ^ 2 * B)) :=
          mul_le_mul_of_nonneg_right (xp_gw_sum_card J hJd) hc0
      _ ≤ max 1 ((n : ℝ) * (κ / (D ^ 2 * B))) := le_max_right _ _
  exact hmain D (le_trans (le_max_left _ _) hDD) d ι bank S hpass (ℝ × ℝ × ℝ) μ
    (gwSignal U t B D κ) (xp_gw_measurable U t B D κ)
    (max 1 ((n : ℝ) * (κ / (D ^ 2 * B)))) R hH1 hHb hR1 hnorm hdim henv hmom hsum hπ

end GwExponent.Algebra
