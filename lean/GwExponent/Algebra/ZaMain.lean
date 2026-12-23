-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ZaDefs
import GwExponent.Algebra.YuMain
import GwExponent.Algebra.XqMain
import GwExponent.Algebra.XpMain
import GwExponent.Algebra.YgMain

/-!
# Part Za: joined headlines for the GW family on centred uniform sample times (no transfer hypothesis) Each headline applies one source theorem and
supplies the continuous-to-sampled transfer `za_transfer_uniform` (part Yt) or the regime `za_yeRegime_uniform`
(group Ye) for the sample times `ytUniform n B` (`t j = (j - (n-1)/2)/B`, `j < n`).

* `za_exponent_exact` (`yu_exponent_exact`): upper bound `C₂ D¹² (log D)⁶` by an explicit exhaustive search of the
  class `yuClass · 13 1 D`, and lower bound `cε D^(12-ε)` for every search of that class, both unconditional.
* `za_twelve_symmetric` (`xq_main_twelve_gw`): searches of threshold tests of arbitrary real symmetric quadratic forms.
* `za_twelve_segment_powers` (`xp_main_exponent_twelve_gw`): searches of tests that are functions of segment powers.
* `za_twelve_robust_uniform` (`yg_exponent_twelve_robust_gw`): numerically robust programs.

Source law throughout: `μ ≤ M · Leb|[-L, L]³` (`ytBox L = yeBox L`), with transfer constant `CT = ytCT M L`; the
conditions `0 ≤ M`, `0 ≤ L` follow from it (`za_law_nonneg`) and are not assumed.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- **The exponent 12 is exact (unconditional).** For centred uniform samples with guard `1 ≤ B`,
`4 L (1 + T)² ≤ B`, `B T ≤ 2 n ≤ 2 (B T + 1)` and span `T ∈ [C₁ D² log D, 2 C₁ D² log D]`, an explicit exhaustive
search of the class reaches null alarm `≤ α`, power `≥ π` and cost `≤ C₂ D¹² (log D)⁶`, while every search of the
class with null alarm `≤ α` and averaged power `≥ π` under a source law `μ` supported in `[lo, hi]` with density
`≤ M` on `[-L, L]³` has expected cost `≥ cε D^(12-ε)`. -/
theorem za_exponent_exact (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) (L M : ℝ) {κmin κmax α π ε : ℝ}
    (hκ : 0 < κmin) (hκm : κmin ≤ κmax) (hα : 0 < α) (hαπ : α < π) (hπ : π < 1) (hε : 0 < ε) :
    ∃ C₁ C₂ cε D₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D → ∀ T : ℝ,
      C₁ * D ^ 2 * Real.log D ≤ T → T ≤ 2 * C₁ * D ^ 2 * Real.log D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → B * T ≤ 2 * n →
      κmin ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ], μ (Set.Icc lo hi)ᶜ = 0 →
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
        -- upper bound: an exhaustive search of the class attains the target at cost `Õ(D¹²)`
        (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : Search d ι),
          yuClass S 13 1 D ∧
          γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α ∧
          (∀ lam ∈ Set.Icc lo hi,
            ENNReal.ofReal π ≤ γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)}) ∧
          ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ ∧
          ∀ x, (S.cost x : ℝ) ≤ C₂ * D ^ 12 * Real.log D ^ 6) ∧
        -- lower bound: every search of the class needs expected work `≥ cε D^(12-ε)`
        (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Search d ι), yuClass S 13 1 D →
          γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α →
          ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ →
          ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d)) := by
  by_cases hML : 0 ≤ M ∧ 0 ≤ L
  · obtain ⟨C₁, C₂, cε, D₀, hC1, hC2, hcε, h⟩ :=
      yu_exponent_exact lo hi hlh hκ hκm (ytCT_nonneg hML.1 hML.2) hα hαπ hπ hε
    refine ⟨C₁, C₂, cε, D₀, hC1, hC2, hcε, ?_⟩
    intro D hD T hT1 hT2 n d U hU B κ hB1 hB4 hn hnB hκl hκu μ _ hsupp hμ
    have hB0 : 0 < B := by linarith
    obtain ⟨hup, hlow⟩ := h D hD T hT1 hT2 n d U hU (ytUniform n B) B κ hB0
      (ytUniform_bound hB0 hn) hnB hκl hκu μ hsupp
    exact ⟨hup, hlow (za_transfer_uniform hB1 hB4 hn μ hμ)⟩
  · refine ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, ?_⟩
    intro D _ T _ _ n d U _ B κ _ _ _ _ _ _ μ _ _ hμ
    exact absurd (za_law_nonneg μ hμ) hML

/-- **Exponent 12 for searches of arbitrary symmetric quadratic threshold tests**, unconditional on centred uniform
samples: under the guard `1 ≤ B`, `4 L (1 + T)² ≤ B`, `n ≤ B T + 1` and a source law with density `≤ M` on
`[-L, L]³`, every such search with the search hypotheses of `xq_main_twelve_gw` has expected cost `≥ cδ D^(12-δ)`. -/
theorem za_twelve_symmetric (c κmax L M : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch d ι) (t : ι → ℝ) (H Λ : ℝ),
        (n : ℝ) * κmax / (D ^ 2 * B) ≤ H → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cδ, hcδ, h⟩ := xq_main_twelve_gw c κmax (ytCT M L) hε hα0 hα hπ hδ
  refine ⟨D₀, cδ, hcδ, ?_⟩
  intro D hD n d U hU T B κ hB1 hB4 hn hκ hκm μ _ hμ
  obtain ⟨hM, hL⟩ := za_law_nonneg μ hμ
  exact h D hD n d U hU (ytUniform n B) B κ (by linarith) hκ hκm (ytCT_nonneg hM hL) μ
    (za_transfer_uniform hB1 hB4 hn μ hμ)

/-- **Exponent 12 for searches whose tests are functions of segment powers**, unconditional on centred uniform
samples: under the guard `1 ≤ B`, `4 L (1 + T)² ≤ B`, `n ≤ B T + 1` and a source law with density `≤ M` on
`[-L, L]³`, every such search with the search hypotheses of `xp_main_exponent_twelve_gw` (segment dimensions `≤ R`)
has expected cost `≥ cε D^(12-ε) / R`. -/
theorem za_twelve_segment_powers (b κmax L M : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      n * (κ / (D ^ 2 * B)) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdapted U (bank j)) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  by_cases hML : 0 ≤ M ∧ 0 ≤ L
  · obtain ⟨D₀, cε, hcε, h⟩ :=
      xp_main_exponent_twelve_gw b κmax (ytCT M L) (ytCT_nonneg hML.1 hML.2) hα hαπ hε
    refine ⟨D₀, cε, hcε, ?_⟩
    intro D hD n d U hU T B κ hB1 hB4 hn hκ hκm μ _ hμ
    exact h D hD n d U hU (ytUniform n B) B κ (by linarith) hκ hκm μ
      (za_transfer_uniform hB1 hB4 hn μ hμ)
  · refine ⟨0, 1, one_pos, ?_⟩
    intro D _ n d U _ T B κ _ _ _ _ _ μ _ hμ
    exact absurd (za_law_nonneg μ hμ) hML

/-- **Exponent 12 for numerically robust programs**, unconditional on centred uniform samples: for `1 ≤ L`, span
`2 ≤ T ≤ D^b`, guard `8 L (1 + T)² ≤ B`, `n ≤ 2 B T + 1` samples and a source law with density `≤ Mμ` on
`[-L, L]³`, every robust program with the hypotheses of `yg_exponent_twelve_robust_gw` needs expected work
`≥ D^(12-ε)`. -/
theorem za_twelve_robust_uniform (m : ℕ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε)
    (b L Mμ κmax : ℝ) (hL : 1 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 2 ≤ T → 8 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ 2 * B * T + 1 → T ≤ D ^ b →
        0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal Mμ • volume.restrict (yeBox L) →
      ∀ (P : Prog m) (K τ : ℝ), 1 ≤ K → K ≤ D ^ η → D ^ (-η) ≤ τ → τ ≤ 1 →
        (∀ M, γ d {x | ¬ Regular P x M K} ≤ ENNReal.ofReal ((π - α) / 4)) →
        γ d {x | ∃ i, (run0 P x i).out = some true} ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ x, μ {q | RobustAlarm P (x + gwSignal U (ytUniform n B) B D κ q) τ} ∂(γ d) →
        ENNReal.ofReal (D ^ (12 - ε)) ≤ expWork (d := d) P := by
  by_cases hM : 0 ≤ Mμ
  · obtain ⟨η, hη, D₀, h⟩ := yg_exponent_twelve_robust_gw m hα hαπ hε b L Mμ κmax hL hM
    refine ⟨η, hη, D₀, ?_⟩
    intro D hD n d U hU T B κ hT hB hn hTD
    exact h D hD n d U hU (ytUniform n B) T B κ (za_yeRegime_uniform hL hT hB hn) hTD
  · refine ⟨1, one_pos, 0, ?_⟩
    intro D _ n d U _ T B κ _ _ _ _ _ _ μ _ hμ
    exact absurd (za_law_nonneg (L := L) μ hμ).1 hM

end GwExponent.Algebra
