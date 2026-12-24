-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcHoughAsym
import GwExponent.Algebra.ZaMain

/-!
# Part Lc: exponent 12 for segment-power searches with overlapping segments, unconditional on uniform samples
(package `LcHoughUniform`)

Statement (`lc_twelve_segment_powers_mult`): `za_twelve_segment_powers` (ZaMain.lean) with `XpGwAdapted` replaced by
`XpGwAdaptedMult U _ m` and the regime `m · n κ/(D²B) ≤ (log D)^b`: covers Hough number counts on FrequencyHough
peakmaps (local maxima, `m = 3`; `LcHoughRegion`) and every test that is a measurable function of the powers of
orthogonal frequency pieces of the time segments.

Proof plan: copy the proof of `za_twelve_segment_powers`: `by_cases hML : 0 ≤ M ∧ 0 ≤ L`; in the positive case apply
`lc_exponent_twelve_gw_mult b κmax (ytCT M L) (ytCT_nonneg hML.1 hML.2) hα hαπ hε`, instantiate `t := ytUniform n B`
(`0 < B` from `1 ≤ B`) and the transfer `za_transfer_uniform hB1 hB4 hn μ hμ`; in the negative case
`absurd (za_law_nonneg μ hμ) hML` (any constants, e.g. `D₀ = 0`, `cε = 1`).
-/

open MeasureTheory GwExponent GwExponent.Algebra
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_twelve_segment_powers_mult (b κmax L M : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * (n * (κ / (D ^ 2 * B))) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdaptedMult U (bank j) m) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  by_cases hML : 0 ≤ M ∧ 0 ≤ L
  · obtain ⟨D₀, cε, hcε, h⟩ :=
      lc_exponent_twelve_gw_mult b κmax (ytCT M L) (ytCT_nonneg hML.1 hML.2) hα hαπ hε
    refine ⟨D₀, cε, hcε, ?_⟩
    intro D hD n d U hU T B κ hB1 hB4 hn hκ hκm μ _ hμ m hm hreg R hR1 ι bank S hpass hgw hdim hsum hπ
    exact h D hD n d U hU (ytUniform n B) B κ (by linarith) hκ hκm μ
      (za_transfer_uniform hB1 hB4 hn μ hμ) m hm hreg R hR1 ι bank S hpass hgw hdim hsum hπ
  · refine ⟨0, 1, one_pos, ?_⟩
    intro D _ n d U _ T B κ _ _ _ _ _ μ _ hμ
    exact absurd (za_law_nonneg μ hμ) hML

end GwPaper.Lc
