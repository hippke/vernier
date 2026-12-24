-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcHoughEnv
import GwExponent.Algebra.XpAsymGW

/-!
# Part Lc: exponent 12 for segment-power searches with overlapping segments, GW family (package `LcHoughAsym`)

Statement (`lc_exponent_twelve_gw_mult`): `xp_exponent_twelve_gw` (XpAsymGW.lean) with `XpGwAdapted` replaced by
`XpGwAdaptedMult U _ m` (every sample in at most `m` segment pieces, `1 ≤ m`) and the regime hypothesis replaced by
`m · n κ/(D²B) ≤ (log D)^b`. The constants `D₀, cε` do not depend on `m`.

Proof plan: copy the proof of `xp_exponent_twelve_gw` with `H := max 1 (m · (n κ/(D²B)))`:
`‖gwSignal‖² = n κ/(D²B) ≤ m n κ/(D²B) ≤ H` (`xp_gw_normSq`, `1 ≤ m`); `H ≤ (log D)^{max b 0}` as there; flat envelope
`e q := #(J q) κ/(D²B)` with caps `xp_gw_segEnergy U hU t hB hD hκ (V q) (J q) (hJs q)` and
`∑_q e q = (∑_q #(J q)) κ/(D²B) ≤ m n κ/(D²B) ≤ H` (`Finset.sum_mul`, `lc_sum_card_mult`); moments from
`exponent_twelve_gw_footprint`; apply `xp_exponent_twelve (max b 0) (8 κmax⁶ CT)`.
-/

open MeasureTheory GwExponent GwExponent.Algebra
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_exponent_twelve_gw_mult (b κmax CT : ℝ) (hCT : 0 ≤ CT) {α π : ℝ} (hα : 0 ≤ α)
    (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (B κ : ℝ), 0 < B → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
      (∀ Kc : Matrix (Fin n) (Fin n) ℂ,
        ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
          ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
      ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * (n * (κ / (D ^ 2 * B))) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdaptedMult U (bank j) m) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cε, hc, hmain⟩ := GwExponent.Algebra.xp_exponent_twelve (max b 0) (8 * κmax ^ 6 * CT) hα hαπ hε
  refine ⟨max D₀ (Real.exp 1), cε, hc, fun D hDD n d U hU t B κ hB hκ hκm μ hμ htr m hm hreg R hR1
    ι bank S hpass hgw hdim hsum hπ => ?_⟩
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hDD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
  have hlog1 : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]; exact hDe
  have hc0 : 0 ≤ κ / (D ^ 2 * B) := div_nonneg hκ (mul_nonneg (sq_nonneg D) hB.le)
  have hnc0 : (0 : ℝ) ≤ (n : ℝ) * (κ / (D ^ 2 * B)) := mul_nonneg (Nat.cast_nonneg n) hc0
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- the energy bound H := max 1 (m · n κ/(D²B))
  have hH1 : (1 : ℝ) ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) := le_max_left _ _
  have hHb : max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) ≤ Real.log D ^ (max b 0) := by
    apply max_le
    · exact Real.one_le_rpow hlog1 (le_max_right _ _)
    · exact hreg.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
  have hnorm : ∀ lam : ℝ × ℝ × ℝ,
      ‖GwExponent.gwSignal U t B D κ lam‖ ^ 2 ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) := by
    intro lam
    rw [GwExponent.Algebra.xp_gw_normSq U hU t hB hDpos hκ lam]
    calc (n : ℝ) * (κ / (D ^ 2 * B))
        ≤ (m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B))) := le_mul_of_one_le_left hnc0 hm1
      _ ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) := le_max_right _ _
  have hmom : ∀ g : GwExponent.Gate d,
      ∫⁻ lam, ENNReal.ofReal (GwExponent.response g (GwExponent.gwSignal U t B D κ lam) ^ 6) ∂μ ≤
        ENNReal.ofReal (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) :=
    fun g => GwExponent.exponent_twelve_gw_footprint U hU t hB hDpos hκ hκm hCT μ htr g
  have henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q lam, ‖((bank j).V q).starProjection (GwExponent.gwSignal U t B D κ lam)‖ ^ 2 ≤ e q) ∧
        ∑ q, e q ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) := by
    intro j hj
    obtain ⟨J, hJd, hJv⟩ := hgw j hj
    refine ⟨fun q => ((J q).card : ℝ) * (κ / (D ^ 2 * B)), fun q lam =>
      GwExponent.Algebra.xp_gw_segEnergy U hU t hB hDpos hκ ((bank j).V q) (J q) (hJv q) lam, ?_⟩
    show ∑ q, ((J q).card : ℝ) * (κ / (D ^ 2 * B)) ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B))))
    rw [← Finset.sum_mul]
    calc (∑ q, ((J q).card : ℝ)) * (κ / (D ^ 2 * B))
        ≤ ((m : ℝ) * (n : ℝ)) * (κ / (D ^ 2 * B)) :=
          mul_le_mul_of_nonneg_right (lc_sum_card_mult J hJd) hc0
      _ = (m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B))) := by ring
      _ ≤ max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B)))) := le_max_right _ _
  exact hmain D (le_trans (le_max_left _ _) hDD) d ι bank S hpass (ℝ × ℝ × ℝ) μ
    (GwExponent.gwSignal U t B D κ) (GwExponent.Algebra.xp_gw_measurable U t B D κ)
    (max 1 ((m : ℝ) * ((n : ℝ) * (κ / (D ^ 2 * B))))) R hH1 hHb hR1 hnorm hdim henv hmom hsum hπ

end GwPaper.Lc
