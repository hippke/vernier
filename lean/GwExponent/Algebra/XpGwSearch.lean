-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSegSearch
import GwExponent.Algebra.XpGW
import GwExponent.Theorems

/-!
# Part Xp: the GW instance of the search theorem, explicit (package `XpGwSearch`)

Source: `TREESHARED.md` Thm TS-thr; physical signal family `gwSignal` with the pair-transform sixth-moment hypothesis
`htransfer` of `exponent_twelve_gw_footprint` (Theorems.lean) — no other hypothesis on the signal.

`xp_search_gw`: a search over semi-coherent segment-power tests whose segment subspaces are built from disjoint sample
segments (`XpGwAdapted`), with segment dimensions `≤ R`, facing the GW family (energy `n κ/(D²B) ≤ H`), satisfies
  `(1 - α)₊ (π - e^{3ε/2} α)₊ ≤ (R H · 8 κmax⁶ CT D^{-12} · (H L/ε²)^7 + e^{3ε/2 - L}) · E₀[cost]`.

Plan: `xp_search_segments` with `m = 6`, `F = 8 κmax⁶ CT D^{-12}` (`F ≥ 0`: `κmax ≥ κ ≥ 0`, `hCT`, `Real.rpow_nonneg`),
`hmom` = `exponent_twelve_gw_footprint U hU t hB hD hκ hκm hCT μ htransfer`, `hs` = `xp_gw_measurable`,
`hen` from `xp_gw_normSq` and `hHn`; `henv`: for `j ∈ failSet` take `J` from `hgw j`, `e q := |J q| κ/(D²B)`,
caps by `xp_gw_segEnergy` (with `hJ q`), `∑_q e q ≤ n κ/(D²B) ≤ H` by `xp_gw_sum_card` (`Finset.sum_mul`,
`mul_le_mul_of_nonneg_right`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xp_search_gw {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ κmax CT : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hκm : κ ≤ κmax) (hCT : 0 ≤ CT) (μ : Measure (ℝ × ℝ × ℝ))
    [IsProbabilityMeasure μ]
    (htransfer : ∀ Kc : Matrix (Fin n) (Fin n) ℂ,
      ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
        ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3))
    {ι : Type*} (S : XpSearch d ι) (bank : ι → XpSegTest d)
    (hpass : ∀ j, S.pass j = (bank j).passSet) (hgw : ∀ j ∈ S.failSet, XpGwAdapted U (bank j))
    {ε L H R α π : ℝ} (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H)
    (hHn : n * (κ / (D ^ 2 * B)) ≤ H) (hR : 0 ≤ R)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) ε H L 6 +
          Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  have hκmax : 0 ≤ κmax := le_trans hκ hκm
  have hF : 0 ≤ 8 * κmax ^ 6 * CT * D ^ (-12 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hκmax 6)) hCT)
      (Real.rpow_nonneg hD.le _)
  have hc0 : 0 ≤ κ / (D ^ 2 * B) := div_nonneg hκ (mul_nonneg (sq_nonneg D) hB.le)
  have hen : ∀ l, ‖gwSignal U t B D κ l‖ ^ 2 ≤ H := fun l => by
    rw [xp_gw_normSq U hU t hB hD hκ l]
    exact hHn
  have henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (gwSignal U t B D κ l)‖ ^ 2 ≤ e q) ∧
        ∑ q, e q ≤ H := by
    intro j hj
    obtain ⟨J, hdisj, hJ⟩ := hgw j hj
    refine ⟨fun q => ((J q).card : ℝ) * (κ / (D ^ 2 * B)), fun q l => ?_, ?_⟩
    · exact xp_gw_segEnergy U hU t hB hD hκ ((bank j).V q) (J q) (hJ q) l
    · rw [← Finset.sum_mul]
      calc (∑ q, ((J q).card : ℝ)) * (κ / (D ^ 2 * B)) ≤ n * (κ / (D ^ 2 * B)) :=
            mul_le_mul_of_nonneg_right (xp_gw_sum_card J hdisj) hc0
        _ ≤ H := hHn
  exact xp_search_segments S bank hpass μ (gwSignal U t B D κ) (xp_gw_measurable U t B D κ) 6
    hε hεL hH hR hF hen hdim henv
    (fun g => exponent_twelve_gw_footprint U hU t hB hD hκ hκm hCT μ htransfer g) hα0 hα hπ

end GwExponent.Algebra
