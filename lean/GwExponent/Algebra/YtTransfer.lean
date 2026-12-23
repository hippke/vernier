-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.SixthMoment
import GwExponent.Algebra.YtErr
import GwExponent.Algebra.YtKerL2
import GwExponent.Algebra.YtMeasure

/-!
# Part Yt, package `YtTransfer`: the continuous-to-sampled transfer (the `htransfer` hypothesis as a theorem)

Source: THEOREM.md sect. 2 (sampling paragraph), EXTENSION.md sect. D (`k = 2`).

Statement. `yt_transfer`: for lattice sample times `t j = t₀ + m j / B` (`m` injective) with `|t j| ≤ T/2`,
`T ≥ 0`, `B ≥ 1`, `B ≥ 4 L (1+T)²`, and every measure `μ ≤ M · Lebesgue|[-L,L]³`, every complex matrix `Kc`:
`∫⁻ |discResponse t B Kc λ|⁶ dμ ≤ ytCT M L · (∑ⱼₖ ‖Kc j k‖²)³`.
This is exactly the hypothesis `htransfer` of `gw_footprint` / `exponent_twelve_gw_footprint` with
`CT = ytCT M L = 32 M (32π² + 8 L³ E₀⁶)`.

Plan. `F := ytFrob Kc` (the right side is `ofReal (F ^ 3)` by `rfl`/unfold), `c := ofReal (ytE0 * √F)`,
`R := pairResponse (ytKernel B (ytTimes t₀ B m) Kc)`; `hB : 0 < B`.
1. `yt_lintegral_le_box μ hμ _`: reduce to `ofReal M * ∫⁻ λ in box, ‖disc‖ₑ ^ 6`.
2. On the box (`lintegral_mono_ae` with `(ae_restrict_iff' (measurableSet_ytBox L)).2
   (Filter.Eventually.of_forall ...)`): `‖disc λ‖ₑ ≤ ‖R λ‖ₑ + c` from `yt_pointwise` (`← ofReal_norm`,
   `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_add`), then `pow_le_pow_left₀` and `yt_pow6_le`.
3. `lintegral_const_mul` (or `lintegral_const_mul'`), `lintegral_add_right _ measurable_const`,
   `setLIntegral_const`, `volume_ytBox hL`:
   `∫⁻_box 32 (‖R‖ₑ⁶ + c⁶) = 32 (∫⁻_box ‖R‖ₑ⁶ + c⁶ · ofReal (8 L³))`.
4. `setLIntegral_le_lintegral`, `pairResponse_sixth _ (ytKernel_integrable hB _ _) (ytKernel_memLp hB _ _)`,
   and `ytKernel_l2 hB t₀ m hm Kc` with `pow_le_pow_left₀` (in `ℝ≥0∞`, `gcongr`) give
   `∫⁻_box ‖R‖ₑ⁶ ≤ ofReal (32π²) · ofReal F ^ 3`.
5. `yt_arith hM hL (ytFrob_nonneg Kc)`; monotonicity of `ofReal M * 32 * (· + const)` (`gcongr`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem yt_transfer {n : ℕ} {L M T B t₀ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hB1 : 1 ≤ B) (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (m : Fin n → ℤ) (hm : Function.Injective m)
    (ht : ∀ j, |ytTimes t₀ B m j| ≤ T / 2) (μ : Measure (ℝ × ℝ × ℝ))
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∫⁻ lam, ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ^ 6 ∂μ ≤
      ENNReal.ofReal (ytCT M L) * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3) := by
  have hB : 0 < B := by linarith
  set F := ytFrob Kc with hF
  set R := pairResponse (ytKernel B (ytTimes t₀ B m) Kc) with hR
  set c : ℝ≥0∞ := ENNReal.ofReal (ytE0 * Real.sqrt F) with hc
  -- pointwise bound on the box, in `ℝ≥0∞`
  have hpt : ∀ lam ∈ ytBox L, ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ^ 6 ≤
      32 * (‖R lam‖ₑ ^ 6 + c ^ 6) := by
    intro lam hlam
    have h := yt_pointwise hL hT hB1 hB4 m hm ht Kc hlam
    have h1 : ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ≤ ‖R lam‖ₑ + c := by
      rw [← ofReal_norm, ← ofReal_norm, hc,
        ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg ytE0_nonneg (Real.sqrt_nonneg _))]
      exact ENNReal.ofReal_le_ofReal h
    exact (pow_le_pow_left₀ (by positivity) h1 6).trans (yt_pow6_le _ _)
  have hI : ∫⁻ lam in ytBox L, ‖R lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (32 * Real.pi ^ 2) * ENNReal.ofReal F ^ 3 := by
    calc ∫⁻ lam in ytBox L, ‖R lam‖ₑ ^ 6 ≤ ∫⁻ lam, ‖R lam‖ₑ ^ 6 := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (32 * Real.pi ^ 2) * (∫⁻ q, ‖ytKernel B (ytTimes t₀ B m) Kc q‖ₑ ^ 2) ^ 3 :=
          pairResponse_sixth _ (ytKernel_integrable hB _ _) (ytKernel_memLp hB _ _)
      _ ≤ ENNReal.ofReal (32 * Real.pi ^ 2) * ENNReal.ofReal F ^ 3 := by
          gcongr
          exact ytKernel_l2 hB t₀ m hm Kc
  calc ∫⁻ lam, ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ^ 6 ∂μ
      ≤ ENNReal.ofReal M * ∫⁻ lam in ytBox L, ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ^ 6 :=
        yt_lintegral_le_box μ hμ _
    _ ≤ ENNReal.ofReal M * ∫⁻ lam in ytBox L, 32 * (‖R lam‖ₑ ^ 6 + c ^ 6) := by
        exact mul_le_mul_right (setLIntegral_mono' (measurableSet_ytBox L) hpt) _
    _ = ENNReal.ofReal M * (32 * ((∫⁻ lam in ytBox L, ‖R lam‖ₑ ^ 6) + c ^ 6 * ENNReal.ofReal (8 * L ^ 3))) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const,
          setLIntegral_const, volume_ytBox hL]
    _ ≤ _ := yt_arith hM hL (ytFrob_nonneg Kc) _ hI

end GwExponent.Algebra
