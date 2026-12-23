-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqAsymp
import GwExponent.Theorems

/-!
# Part Xq: the GW cubic-chirp instance (package `XqGW`)

Source: brief Xq item 2 (a). The GW family `gwSignal U t B D κ` satisfies the PSD-gate footprint hypothesis at
order 6 with `C₀ = 8 κmax⁶ CT` (`exponent_twelve_gw_footprint`, needs only the sampled pair-transform bound
`htransfer` of the existing instance). Since Thm CC (ii) only feeds PSD kernels (`uᵢuᵢᵀ`, `A_s⁺`, `A_s²`) to the
moment hypothesis, no extension of `gw_footprint` to indefinite kernels is needed (`gw_footprint` itself does NOT
hold for indefinite `A` in its stated form: its proof uses `ν(iz) ≥ 0`, i.e. PSD).
Energy: `‖gwSignal U t B D κ λ‖² = n κ / (D² B)` (`hU`, `|e^{iθ}| = 1`).

* `xq_gw_energy`, `xq_gw_measurable`: energy identity and measurability in `λ`.
* `xq_twelve_gw`: `xq_twelve` for the GW family; hypotheses: those of `exponent_twelve_gw_footprint` plus the
  search hypotheses of `xq_twelve` with `n κmax / (D² B) ≤ H`.

Proof plan.
* `xq_gw_energy`: `hU`, `norm_mul`, `Complex.norm_exp_ofReal_mul_I`-type (`‖exp (2π i r)‖ = 1`:
  `Complex.norm_exp`, real part `0`), `Complex.norm_real`, `Real.sq_sqrt`, `Finset.sum_const`, `Finset.card_fin`;
  `(√κ/(D√B))² = κ/(D² B)` (`div_pow`, `mul_pow`, `Real.sq_sqrt`).
* `xq_gw_measurable`: `Continuous.measurable`; `U` is continuous (`LinearMap.continuous_of_finiteDimensional`),
  the coordinate map is continuous (`continuous_pi`, `Complex.continuous_exp`, `dot3`, `cubicp`: polynomial, `fun_prop`).
* `xq_twelve_gw`: obtain `D₀, cδ` from `xq_twelve 6 c (8 * κmax ^ 6 * CT)`; for `D ≥ max D₀ 1` apply it with
  `Λs = ℝ × ℝ × ℝ`, `s = gwSignal U tt B D κ`, `hfoot` from `exponent_twelve_gw_footprint` (needs `D > 0`), energy
  from `xq_gw_energy` and `κ ≤ κmax` (`div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_left`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

theorem xq_gw_energy {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (tt : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ : 0 ≤ κ) (lam : ℝ × ℝ × ℝ) :
    ‖gwSignal U tt B D κ lam‖ ^ 2 = n * κ / (D ^ 2 * B) := by
  have hnorm : ∀ j : Fin n, ‖((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (tt j)) : ℂ))‖ =
      Real.sqrt κ / (D * Real.sqrt B) := by
    intro j
    have h1 : (2 * Real.pi * Complex.I * (dot3 lam (cubicp (tt j)) : ℂ)) =
        ((2 * Real.pi * dot3 lam (cubicp (tt j)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  unfold gwSignal
  rw [hU]
  simp_rw [hnorm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, mul_pow,
    Real.sq_sqrt hκ, Real.sq_sqrt hB.le, mul_div_assoc]

theorem xq_gw_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (tt : Fin n → ℝ) (B D κ : ℝ) :
    Measurable (fun lam => gwSignal U tt B D κ lam) := by
  have hU : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hc : Continuous (fun lam : ℝ × ℝ × ℝ => (fun j : Fin n =>
      ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (tt j)) : ℂ)))) := by
    refine continuous_pi fun j => ?_
    unfold dot3
    fun_prop
  exact (hU.comp hc).measurable

theorem xq_twelve_gw (c κmax CT : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (tt : Fin n → ℝ) (B κ : ℝ), 0 < B → 0 ≤ κ → κ ≤ κmax → 0 ≤ CT →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        (∀ Kc : Matrix (Fin n) (Fin n) ℂ,
          ∫⁻ lam, ‖discResponse tt B Kc lam‖ₑ ^ 6 ∂μ ≤
            ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch d ι) (t : ι → ℝ) (H Λ : ℝ),
        (n : ℝ) * κmax / (D ^ 2 * B) ≤ H → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U tt B D κ lam)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cδ, hcδ, hmain⟩ := xq_twelve 6 c (8 * κmax ^ 6 * CT) hε hα0 hα hπ hδ
  refine ⟨max D₀ 1, cδ, hcδ, fun D hD n d U hU tt B κ hB hκ hκm hCT μ _ htr ι _ _ S t H Λ
    hHn hεH hHL hεΛ hΛL ht hΛ hαh hA0 hpow => ?_⟩
  have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hD)
  have hD0 : D₀ ≤ D := le_trans (le_max_left _ _) hD
  refine hmain D hD0 d ι S (ℝ × ℝ × ℝ) μ (gwSignal U tt B D κ) t H Λ
    (xq_gw_measurable U tt B D κ) (fun g => ?_) (fun lam => ?_) hεH hHL hεΛ hΛL ht hΛ hαh hA0 hpow
  · exact exponent_twelve_gw_footprint U hU tt hB hDpos hκ hκm hCT μ htr g
  · rw [xq_gw_energy U hU tt hB hDpos hκ lam]
    refine le_trans ?_ hHn
    have hden : 0 < D ^ 2 * B := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hκm (Nat.cast_nonneg n)) hden.le

end GwExponent.Algebra
