-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# The `lmax2` block statistic dominates every projection

The COH_SEGCOMB statistic `combine.stat = "lmax2"` (src/combine/coh_segcomb.c) is the largest eigenvalue of the
2 × 2 Hermitian matrix `W = Σ_b w_b w_bᴴ` of the whitened block amplitudes, in closed form
`lmax2 a d b = (a + d)/2 + √(((a - d)/2)² + ‖b‖²)` with `a = W₁₁`, `d = W₂₂`, `b = W₁₂`.

* `rayleigh2_le_lmax2`: for every unit `u ∈ ℂ²`, `uᴴ W u ≤ lmax2` (the Rayleigh bound, proved here from the
  closed form by Cauchy–Schwarz);
* `sum_proj_eq_rayleigh2`: `Σ_b |uᴴ w_b|² = uᴴ W u` (so the projection is a sum of `n` complex Gaussians);
* `miss_le_of_le`, `lmax2_miss_le`: a pointwise larger statistic misses less, so the miss bound of the projection
  (`ncx2_{2n}(κ λ)`, a hypothesis computed in arb by the certifier) is a miss bound of the `lmax2` stage and enters
  `design_guarantee` (`hmiss`) unchanged. The H0 tail of `lmax2` (complex Wishart `CW_2`, Khatri's closed form) is a
  hypothesis (`hq`) from arb, like every other stage tail.
-/

open MeasureTheory Complex
open scoped ComplexConjugate

namespace GwReach

/-- Largest eigenvalue of the Hermitian matrix `[[a, b], [conj b, d]]` in closed form. -/
noncomputable def lmax2 (a d : ℝ) (b : ℂ) : ℝ :=
  (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + ‖b‖ ^ 2)

/-- The Rayleigh quotient `uᴴ W u` of `[[a, b], [conj b, d]]` at `u = (u₁, u₂)`. -/
noncomputable def rayleigh2 (a d : ℝ) (b u₁ u₂ : ℂ) : ℝ :=
  a * ‖u₁‖ ^ 2 + d * ‖u₂‖ ^ 2 + 2 * (conj u₁ * b * u₂).re

/-- **The projection bound**: `uᴴ W u ≤ λ_max(W)` for every unit vector `u`. -/
theorem rayleigh2_le_lmax2 (a d : ℝ) (b u₁ u₂ : ℂ) (hu : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = 1) :
    rayleigh2 a d b u₁ u₂ ≤ lmax2 a d b := by
  have hc : (conj u₁ * b * u₂).re ≤ ‖u₁‖ * ‖b‖ * ‖u₂‖ := by
    calc (conj u₁ * b * u₂).re ≤ ‖conj u₁ * b * u₂‖ := Complex.re_le_norm _
      _ = ‖u₁‖ * ‖b‖ * ‖u₂‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
  have hr1 : 0 ≤ ‖u₁‖ := norm_nonneg _
  have hr2 : 0 ≤ ‖u₂‖ := norm_nonneg _
  have hst : (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 + (2 * ‖u₁‖ * ‖u₂‖) ^ 2 = 1 := by
    have h : (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 + (2 * ‖u₁‖ * ‖u₂‖) ^ 2 = (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) ^ 2 := by ring
    rw [h, hu, one_pow]
  have key : (a - d) / 2 * (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) + ‖b‖ * (2 * ‖u₁‖ * ‖u₂‖) ≤
      Real.sqrt (((a - d) / 2) ^ 2 + ‖b‖ ^ 2) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg ((a - d) / 2 * (2 * ‖u₁‖ * ‖u₂‖) - ‖b‖ * (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2))]
  have h1 : a * ‖u₁‖ ^ 2 + d * ‖u₂‖ ^ 2 = (a + d) / 2 + (a - d) / 2 * (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) := by
    linear_combination ((a + d) / 2) * hu
  unfold rayleigh2 lmax2
  nlinarith [hc, key, h1]

/-- `Σ_b |uᴴ w_b|² = uᴴ W u` with `W₁₁ = Σ |w₁|²`, `W₂₂ = Σ |w₂|²`, `W₁₂ = Σ w₁ conj w₂`. -/
theorem sum_proj_eq_rayleigh2 {ι : Type*} (s : Finset ι) (w₁ w₂ : ι → ℂ) (u₁ u₂ : ℂ) :
    ∑ i ∈ s, ‖conj u₁ * w₁ i + conj u₂ * w₂ i‖ ^ 2 =
      rayleigh2 (∑ i ∈ s, ‖w₁ i‖ ^ 2) (∑ i ∈ s, ‖w₂ i‖ ^ 2) (∑ i ∈ s, w₁ i * conj (w₂ i)) u₁ u₂ := by
  have term : ∀ i, ‖conj u₁ * w₁ i + conj u₂ * w₂ i‖ ^ 2 =
      ‖w₁ i‖ ^ 2 * ‖u₁‖ ^ 2 + ‖w₂ i‖ ^ 2 * ‖u₂‖ ^ 2 + 2 * (conj u₁ * (w₁ i * conj (w₂ i)) * u₂).re := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul, norm_mul,
      Complex.norm_conj, Complex.norm_conj, map_mul, Complex.conj_conj]
    ring_nf
  unfold rayleigh2
  rw [Finset.sum_congr rfl fun i _ => term i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1 <;> rw [Finset.sum_mul]
  · rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]

/-- A pointwise larger statistic misses less. -/
theorem miss_le_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S T : Ω → ℝ} (h : ∀ ω, T ω ≤ S ω)
    (x : ℝ) : μ {ω | S ω < x} ≤ μ {ω | T ω < x} :=
  measure_mono fun ω hω => lt_of_le_of_lt (h ω) hω

/-- **Miss transfer for an `lmax2` stage**: if the stage statistic is `lmax2` of `W(ω)` and the projection on a fixed
unit `u` misses with probability `≤ m` (the certifier's `ncx2_{2n}(κ λ)` bound), the stage misses with probability
`≤ m`. This is the form of the `hmiss` hypothesis of `design_guarantee` for such a stage. -/
theorem lmax2_miss_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a d : Ω → ℝ) (b : Ω → ℂ) (u₁ u₂ : ℂ)
    (hu : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = 1) (x : ℝ) (m : ENNReal)
    (hproj : μ {ω | rayleigh2 (a ω) (d ω) (b ω) u₁ u₂ < x} ≤ m) :
    μ {ω | lmax2 (a ω) (d ω) (b ω) < x} ≤ m :=
  (miss_le_of_le μ (fun ω => rayleigh2_le_lmax2 (a ω) (d ω) (b ω) u₁ u₂ hu) x).trans hproj

end GwReach
