-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmSemiEntries
import GwPaper.PmFaulhaber

/-!
# PmCentred: the f̈-resolution span `ℓL² ≲ 2τ²/f`

Source: paper Sect. 3.1: "below the f̈-resolution span (ℓL² ≲ 2τ²/f) incoherent sums grow only as D⁴".
Precise version: with the phase referred to the span midpoint (Vernier's convention, `planner_shapes._stage_metric_3x3`),
the f̈ diagonal entry of the semicoherent metric of `N` segments of length `T` is
`G₂₂ = π²T⁶(63N⁴ - 140N² + 92)/60480 ≤ π² T² L⁴ / 960` (`L = NT`, every `N ≥ 1`; `→ π²T²L⁴/960` as `N → ∞`). Hence, if
`T L² ≤ (√960/(5π)) τ²/f` (`√960/(5π) = 1.9725`, see `PmThreshNum`), the whole f̈ range `[0, 5f/τ²]` of the box at frequency
`f` has metric length `√G₂₂ · 5f/τ² ≤ 1` (at most one unit-mismatch width), for every `N ≥ 1`.
Remark (report): the threshold constant depends on the reference time and on whether the metric is projected; with the
projected (reference-time free) f̈ metric the constant is `√2160/(5π) = 2.96`; the paper's "≈ 2" is the centred diagonal value.

Proof plan:
* `Gsemi_centred_22`: `PmSemiEntries.Gsemi_seg` with `t0 = NT/2`, entry `(2,2)` of `PmSegEntries.metricOn_two_seg` with
  `a - t0 = kT - NT/2 = T(k - N/2)`; expand in powers of `k` (`ring_nf`), sum with `PmFaulhaber.sum_range_pow0..4`,
  `field_simp; ring`.
* `Gsemi_centred_22_le`: `63N⁴ - 140N² + 92 ≤ 63N⁴` since `92 ≤ 140 N²` (`N ≥ 1`); `63 · 960 = 60480`; `div_le_div_of_nonneg_right`, `nlinarith`.
* `tendsto_Gsemi_centred_22`: as in `PmResol` (`(63 - 140/N² + 92/N⁴)/60480 · π²`).
* `fddot_unresolved`: `√G₂₂ ≤ π T L²/√960` (`Real.sqrt_le_sqrt` + `Real.sqrt_div'`, `Real.sqrt_mul_self`/`Real.sqrt_sq`), then
  multiply by `5f/τ²` and use the hypothesis: `π T L²/√960 · 5f/τ² ≤ π/√960 · 5f/τ² · √960/(5π) · τ²/f = 1`
  (`mul_le_mul_of_nonneg_left`, `field_simp`).

Helper lemmas: `private` or prefix `pmCentred_`.
-/

open Real Filter Topology

noncomputable section

namespace GwPaper.Pm

private lemma pmCentred_sum (n : ℕ) (c0 c1 c2 c3 c4 : ℝ) :
    ∑ k ∈ Finset.range n, (c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2 + c3 * (k : ℝ) ^ 3 + c4 * (k : ℝ) ^ 4) =
      c0 * n + c1 * ((n : ℝ) * (n - 1) / 2) + c2 * ((n : ℝ) * (n - 1) * (2 * n - 1) / 6)
        + c3 * (((n : ℝ) * (n - 1) / 2) ^ 2)
        + c4 * ((n : ℝ) * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_pow1, sum_range_pow2, sum_range_pow3,
    sum_range_pow4]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem Gsemi_centred_22 (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 (N * T / 2) (N * T) N 2 2 = π ^ 2 * T ^ 6 * (63 * N ^ 4 - 140 * N ^ 2 + 92) / 60480 := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact ne_of_gt this
  rw [Gsemi_seg 2 (N * T / 2) T N hN]
  have hs : ∀ k : ℕ, metricOn 2 (N * T / 2) (k * T) (k * T + T) 2 2 =
      π ^ 2 * T ^ 6 * (21 * (N : ℝ) ^ 4 - 84 * N ^ 3 + 140 * N ^ 2 - 112 * N + 36) / 4032
      + (-(π ^ 2 * T ^ 6 * ((N : ℝ) - 1) * (3 * N ^ 2 - 6 * N + 4) / 72)) * (k : ℝ)
      + (π ^ 2 * T ^ 6 * (9 * (N : ℝ) ^ 2 - 18 * N + 10) / 72) * (k : ℝ) ^ 2
      + (-(π ^ 2 * T ^ 6 * ((N : ℝ) - 1) / 6)) * (k : ℝ) ^ 3
      + (π ^ 2 * T ^ 6 / 12) * (k : ℝ) ^ 4 := by
    intro k
    rw [metricOn_two_seg _ _ _ hT]
    simp
    ring
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun k _ => hs k), pmCentred_sum]
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hN']
  field_simp
  ring

theorem Gsemi_centred_22_le (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 (N * T / 2) (N * T) N 2 2 ≤ π ^ 2 * T ^ 2 * (N * T) ^ 4 / 960 := by
  rw [Gsemi_centred_22 T hT N hN]
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (0 : ℝ) ≤ π ^ 2 * T ^ 6 := by positivity
  have h3 : (92 : ℝ) ≤ 140 * (N : ℝ) ^ 2 := by nlinarith
  have : π ^ 2 * T ^ 2 * (N * T) ^ 4 / 960 = π ^ 2 * T ^ 6 * (63 * (N : ℝ) ^ 4) / 60480 := by ring
  rw [this]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ h2
  linarith

theorem tendsto_Gsemi_centred_22 (T : ℝ) (hT : 0 < T) :
    Tendsto (fun N : ℕ => Gsemi 2 (N * T / 2) (N * T) N 2 2 / (T ^ 2 * (N * T) ^ 4)) atTop (𝓝 (π ^ 2 / 960)) := by
  have hu : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => π ^ 2 * (63 - 140 * ((N : ℝ) ^ 2)⁻¹ + 92 * (((N : ℝ) ^ 2)⁻¹) ^ 2) / 60480)
      atTop (𝓝 (π ^ 2 * (63 - 140 * 0 + 92 * 0 ^ 2) / 60480)) := by
    refine Tendsto.div_const (Tendsto.const_mul _ ?_) _
    exact ((tendsto_const_nhds.sub (hu.const_mul 140)).add ((hu.pow 2).const_mul 92))
  have hval : π ^ 2 * (63 - 140 * (0 : ℝ) + 92 * 0 ^ 2) / 60480 = π ^ 2 / 960 := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact ne_of_gt this
  rw [Gsemi_centred_22 T hT N hN]
  field_simp

theorem fddot_unresolved (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) (f τ : ℝ) (hf : 0 < f) (hτ : 0 < τ)
    (h : T * (N * T) ^ 2 ≤ √960 / (5 * π) * τ ^ 2 / f) :
    √(Gsemi 2 (N * T / 2) (N * T) N 2 2) * (5 * f / τ ^ 2) ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (0 : ℝ) < √960 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √960 ^ 2 = 960 := Real.sq_sqrt (by norm_num)
  have h1 : √(Gsemi 2 (N * T / 2) (N * T) N 2 2) ≤ π * (T * (N * T) ^ 2) / √960 := by
    have : π ^ 2 * T ^ 2 * (N * T) ^ 4 / 960 = (π * (T * (N * T) ^ 2) / √960) ^ 2 := by
      rw [div_pow, mul_pow, hsq]; ring
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← this]
    exact Gsemi_centred_22_le T hT N hN
  have h5 : (0 : ℝ) < 5 * f / τ ^ 2 := by positivity
  calc √(Gsemi 2 (N * T / 2) (N * T) N 2 2) * (5 * f / τ ^ 2)
      ≤ π * (T * (N * T) ^ 2) / √960 * (5 * f / τ ^ 2) := mul_le_mul_of_nonneg_right h1 h5.le
    _ ≤ π * (√960 / (5 * π) * τ ^ 2 / f) / √960 * (5 * f / τ ^ 2) := by
        gcongr
    _ = 1 := by
        field_simp

end GwPaper.Pm
