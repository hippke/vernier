-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Theorems
import GwExponent.Algebra.YtTransfer
import GwExponent.Algebra.YtUniform
import GwExponent.Algebra.YtMeas

/-!
# Part Yt: headline theorems (continuous-to-sampled transfer; unconditional exponent 12 for the GW family)

Source: THEOREM.md sect. 1-2, EXTENSION.md sect. D (`k = 2`); Lean predecessors `gw_footprint`,
`exponent_twelve_gw_footprint` (hypothesis `htransfer`) and `exponent_twelve` (hypothesis: gate footprint).

Setting. Sample times on the lattice `t j = t₀ + m j / B` (`m : Fin n → ℤ` injective: uniform sampling at rate
`B`, gaps allowed) inside the centred interval `|t j| ≤ T/2`; guard `1 ≤ B`, `4 L (1 + T)² ≤ B` (the
instantaneous frequencies `λ·p'(t)` of the box `[-L, L]³` stay below `B/4`); source law `μ ≤ M · Lebesgue`
on `[-L, L]³` (density at most `M` on the box, zero outside). `CT = ytCT M L = 32 M (32π² + 8 L³ E₀⁶)` with
`E₀ = ytE0` an absolute constant (moments of the fixed band-limited Schwartz profile `ytW`).

Headline theorems.
* `yt_transfer_lattice`: the `htransfer` hypothesis of `gw_footprint` holds with `CT = ytCT M L`.
* `yt_transfer_uniform`: the same for centred uniform times `ytUniform n B` with `n ≤ B T + 1`.
* `yt_gw_footprint`: the gate footprint `∫ ν⁶ dμ ≤ 8 κmax⁶ ytCT M L · D^{-12}` of the sampled GW family,
  without transfer hypothesis.
* `yt_exponent_twelve_gw`: `exponent_twelve` for `s = gwSignal U (ytTimes t₀ B m) B D κ` with no footprint
  hypothesis: only the sampling guard, the box/density bound of `μ` and `0 ≤ κ ≤ κmax` remain.
* `yt_exponent_twelve_gw_uniform`: the same for centred uniform sampling.
The constants `D₀, cε` depend only on `(a, c, κmax, M, L, α, π, ε)`, not on `n, d, T, B, t₀`.
Regime check: `T = C D² log D`, `B = max 1 (4 L) · (1 + T)²` (the upper-bound regime of part Yu) satisfies
all hypotheses.

Plans (glue).
* `yt_transfer_lattice`: `yt_transfer`.
* `yt_transfer_uniform`: `rw [ytUniform_eq n hB.ne']`, then `yt_transfer` with `m = (j : ℤ)`,
  `yt_fin_cast_injective n`, and `ht` from `ytUniform_bound` (rewritten by `congrFun (ytUniform_eq n _) j`).
* `yt_gw_footprint`: `exponent_twelve_gw_footprint U hU _ hB hD hκ hκm (ytCT_nonneg hM hL) μ
  (fun Kc => yt_transfer ... Kc) g` (`hB : 0 < B` from `hB1`).
* `yt_exponent_twelve_gw`: `obtain ⟨D₀, cε, hcε, h⟩ := exponent_twelve a c (8 * κmax ^ 6 * ytCT M L) hα hαπ hε`;
  use `max D₀ 1`, `cε`; for `D ≥ max D₀ 1` apply `h D (le_of_max_le_left hD) d ι S (ℝ × ℝ × ℝ) μ
  (gwSignal U _ B D κ) (gwSignal_measurable ..) hcard hact halarm (fun i => yt_gw_footprint ... (S.bank i))
  hsize hpow` with `0 < D` from `le_of_max_le_right hD`.
* `yt_exponent_twelve_gw_uniform`: as above with `yt_transfer_uniform` (or rewrite `ytUniform_eq` and call
  `yt_exponent_twelve_gw`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- **Continuous-to-sampled transfer** (lattice sample times): the hypothesis `htransfer` of
`gw_footprint` holds with `CT = ytCT M L`. -/
theorem yt_transfer_lattice {n : ℕ} {L M T B t₀ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hB1 : 1 ≤ B) (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (m : Fin n → ℤ) (hm : Function.Injective m)
    (ht : ∀ j, |ytTimes t₀ B m j| ≤ T / 2) (μ : Measure (ℝ × ℝ × ℝ))
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∫⁻ lam, ‖discResponse (ytTimes t₀ B m) B Kc lam‖ₑ ^ 6 ∂μ ≤
      ENNReal.ofReal (ytCT M L) * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3) := by
  exact yt_transfer hL hM hT hB1 hB4 m hm ht μ hμ Kc

/-- **Continuous-to-sampled transfer** (centred uniform samples at rate `B`, `n ≤ B T + 1`). -/
theorem yt_transfer_uniform {n : ℕ} {L M T B : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hB1 : 1 ≤ B) (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hn : (n : ℝ) ≤ B * T + 1)
    (μ : Measure (ℝ × ℝ × ℝ)) (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L))
    (Kc : Matrix (Fin n) (Fin n) ℂ) :
    ∫⁻ lam, ‖discResponse (ytUniform n B) B Kc lam‖ₑ ^ 6 ∂μ ≤
      ENNReal.ofReal (ytCT M L) * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3) := by
  have hB0 : 0 < B := by linarith
  have hB' : B ≠ 0 := hB0.ne'
  have ht : ∀ j, |ytTimes (-(((n : ℝ) - 1) / (2 * B))) B (fun j : Fin n => ((j : ℕ) : ℤ)) j| ≤ T / 2 := by
    intro j
    rw [← congrFun (ytUniform_eq n hB') j]
    exact ytUniform_bound hB0 hn j
  rw [ytUniform_eq n hB']
  exact yt_transfer hL hM hT hB1 hB4 (fun j : Fin n => ((j : ℕ) : ℤ)) (yt_fin_cast_injective n) ht μ hμ Kc

/-- **Gate footprint of the sampled GW family**, with no transfer hypothesis. -/
theorem yt_gw_footprint {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) {L M T B t₀ D κ κmax : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (hB1 : 1 ≤ B) (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (m : Fin n → ℤ)
    (hm : Function.Injective m) (ht : ∀ j, |ytTimes t₀ B m j| ≤ T / 2) (hD : 0 < D) (hκ : 0 ≤ κ)
    (hκm : κ ≤ κmax) (μ : Measure (ℝ × ℝ × ℝ))
    (hμ : μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L)) (g : Gate d) :
    ∫⁻ lam, ENNReal.ofReal (response g (gwSignal U (ytTimes t₀ B m) B D κ lam) ^ 6) ∂μ ≤
      ENNReal.ofReal (8 * κmax ^ 6 * ytCT M L * D ^ (-12 : ℝ)) := by
  exact exponent_twelve_gw_footprint U hU (ytTimes t₀ B m) (by linarith) hD hκ hκm
      (ytCT_nonneg hM hL) μ (fun Kc => yt_transfer hL hM hT hB1 hB4 m hm ht μ hμ Kc) g

/-- **Exponent 12 for the sampled GW family** (lattice sample times), with no footprint hypothesis. -/
theorem yt_exponent_twelve_gw (a c κmax M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) {α π : ℝ}
    (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t₀ T B κ : ℝ) (m : Fin n → ℤ), Function.Injective m → 0 ≤ T → 1 ≤ B →
        4 * L * (1 + T) ^ 2 ≤ B → (∀ j, |ytTimes t₀ B m j| ≤ T / 2) → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Search d ι),
        (Fintype.card ι : ℝ) ≤ D ^ a →
        (∀ i, ((S.act i).clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ (S.act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        ((S.alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ S.alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ l, γ d {x | S.alarm (x + gwSignal U (ytTimes t₀ B m) B D κ l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cε, hcε, h⟩ := exponent_twelve a c (8 * κmax ^ 6 * ytCT M L) hα hαπ hε
  refine ⟨max D₀ 1, cε, hcε, ?_⟩
  intro D hD n d U hU t₀ T B κ m hm hT hB hBL ht hκ hκm μ _ hμ ι _ _ S hcard hact halarm hγ hpi
  have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_trans (le_max_right D₀ 1) hD)
  exact h D (le_trans (le_max_left D₀ 1) hD) d ι S (ℝ × ℝ × ℝ) μ
    (gwSignal U (ytTimes t₀ B m) B D κ) (gwSignal_measurable U _ B D κ) hcard hact halarm
    (fun i => yt_gw_footprint U hU hL hM hT hB hBL m hm ht hD0 hκ hκm μ hμ (S.bank i))
    hγ hpi

/-- **Exponent 12 for the sampled GW family** (centred uniform samples, `n ≤ B T + 1`). -/
theorem yt_exponent_twelve_gw_uniform (a c κmax M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) {α π : ℝ}
    (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 0 ≤ T → 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 →
        0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Search d ι),
        (Fintype.card ι : ℝ) ≤ D ^ a →
        (∀ i, ((S.act i).clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ (S.act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        ((S.alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ S.alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ l, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, cε, hcε, h⟩ := yt_exponent_twelve_gw a c κmax M L hM hL hα hαπ hε
  refine ⟨D₀, cε, hcε, ?_⟩
  intro D hD n d U hU T B κ hT hB hBL hn hκ hκm μ _ hμ ι _ _ S hcard hact halarm hγ hpi
  have hB0 : 0 < B := by linarith
  have hB' : B ≠ 0 := hB0.ne'
  have ht : ∀ j, |ytTimes (-(((n : ℝ) - 1) / (2 * B))) B (fun j : Fin n => ((j : ℕ) : ℤ)) j| ≤ T / 2 := by
    intro j
    rw [← congrFun (ytUniform_eq n hB') j]
    exact ytUniform_bound hB0 hn j
  rw [ytUniform_eq n hB'] at hpi
  exact h D hD n d U hU (-(((n : ℝ) - 1) / (2 * B))) T B κ
    (fun j : Fin n => ((j : ℕ) : ℤ)) (yt_fin_cast_injective n) hT hB hBL ht hκ hκm μ hμ ι S hcard hact
    halarm hγ hpi

end GwExponent.Algebra
