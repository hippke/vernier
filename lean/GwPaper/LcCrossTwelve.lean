-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcCross
import GwPaper.LcTwoDet
import GwExponent.Algebra.ZaMain

/-!
# Part Lc: exponent 12 for cross-correlation searches of two co-located detectors (package `LcCrossTwelve`)

Statement (`lc_twelve_cross`): with the constants of `za_twelve_symmetric` (ZaMain.lean), for every isometric
single-detector embedding `U` and amplitude split `a² + b² = 1` there is a two-detector embedding `U₂` (detector 1 =
first `d` coordinates `= a · U z`, detector 2 = last `d` coordinates `= b · U z`; `lc_twoDet_exists`) such that every
symmetric-gate search over `Sp (d + d)` whose gates are cross-correlation tests of the two detector blocks with signed
weights (`lc_cross_gate` shows these are `XqGate`s), under the hypotheses of `za_twelve_symmetric`, needs expected cost
`≥ cδ D^(12-δ)`. (The cross-correlation hypothesis `hcc` only identifies the case of the paper; the bound holds for
every symmetric search.)

Proof plan. `obtain ⟨D₀, cδ, hcδ, h⟩ := za_twelve_symmetric c κmax L M hε hα0 hα hπ hδ`; for given
`D, n, d, U, hU, a, b, hab` take `U₂` from `lc_twoDet_exists U hU a b hab`; the remaining goal is
`h D hD n (d + d) U₂ hU₂ T B κ hB1 hB4 hn hκ hκm μ hμ ι S t H Λ …` (ignore `hcc`).
-/

open MeasureTheory GwExponent GwExponent.Algebra
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_twelve_cross (c κmax L M : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      ∃ U₂ : (Fin n → ℂ) →ₗ[ℝ] Sp (d + d),
        (∀ z (i : Fin d), U₂ z (Fin.castAdd d i) = a * U z i ∧ U₂ z (Fin.natAdd d i) = b * U z i) ∧
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch (d + d) ι) (t : ι → ℝ) (H Λ : ℝ),
        (∀ i, ∃ (W : Fin (d + d) → Fin (d + d) → ℝ) (η : ℝ), ∀ x, (S.bank i).Pass 0 x ↔
          η ≤ lcCrossStat (Finset.univ.image (Fin.castAdd d)) (Finset.univ.image (Fin.natAdd d)) W x) →
        (n : ℝ) * κmax / (D ^ 2 * B) ≤ H → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ (d + d) (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ lam, γ (d + d) {x | S.alarm (x + gwSignal U₂ (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ (d + d)) := by
  obtain ⟨D₀, cδ, hcδ, h⟩ := za_twelve_symmetric c κmax L M hε hα0 hα hπ hδ
  refine ⟨D₀, cδ, hcδ, ?_⟩
  intro D hD n d U hU a b hab
  obtain ⟨U₂, hU₂, hsplit⟩ := lc_twoDet_exists U hU a b hab
  refine ⟨U₂, hsplit, ?_⟩
  intro T B κ hB1 hB4 hn hκ hκm μ _ hμ ι _ _ S t H Λ _ hH1 hH2 hH3 hΛ1 hΛ2 ht hunc hsum hγ hπ'
  exact h D hD n (d + d) U₂ hU₂ T B κ hB1 hB4 hn hκ hκm μ hμ ι S t H Λ hH1 hH2 hH3 hΛ1 hΛ2 ht hunc
    hsum hγ hπ'

end GwPaper.Lc
