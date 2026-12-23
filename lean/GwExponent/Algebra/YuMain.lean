-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuExplicit
import GwExponent.Algebra.YuRegimeSnr
import GwExponent.Algebra.YuRegimeCost
import GwExponent.Algebra.YuMeas
import GwExponent.Algebra.YuAverage
import GwExponent.Algebra.YuUniform
import GwExponent.Theorems

/-!
# Part Yu headlines: exhaustive search attains `D¹²` up to logarithms; the exponent 12 is exact

Paper (Appendix C, "The exponent"): "An exhaustive search with span `T ∝ Δ² log Δ` and sampling bandwidth `∝ T²`
attains `Õ(Δ¹²)`, so the exponent is exact." Source: `THEOREM.md` sect. 8, model
sect. 1;.

Headlines of part Yu:
* `yu_upper_generic` (`YuGeneric.lean`): generic. Any finite bank of normalised PSD gates covering a signal family
  (each signal has a gate with response `≥ yuReq α π N`, `N ≥` number of gates) gives, with thresholds `yuThr α N`,
  an exhaustive search (constant-true activations, one-gate alarm witnesses) with null alarm probability `≤ α`,
  detection probability `≥ π` on every covered signal, cost = number of gates on every input.
* `yu_upper_gw_explicit` (`YuExplicit.lean`): GW instance with explicit constants (grid of `≤ yuKbox · T⁶` matched
  filters, signal-to-noise condition `yuReq α π (yuKbox T⁶) ≤ κmin T/(8√2 D²)`).
* `yu_upper_gw` (this file): for every large `D` and every span `T ∈ [C₁ D² log D, 2 C₁ D² log D]`, for every isometry
  `U`, all sample times in the centred interval of length `T` with at least `BT/2` samples (any rate `B > 0`), there is
  a search in the class of `exponent_twelve` with `a = 13`, `c = 1`, null alarm probability `≤ α`, detection
  probability `≥ π` for every amplitude `κ ≥ κmin` and every source parameter of the box, and cost
  `≤ C₂ D¹² (log D)⁶` on every input.
* `yu_exponent_exact` (this file): for the same family and the same class (`a = 13`, `c = 1`), both bounds at once:
  (upper) a search with null `≤ α`, pointwise and averaged power `≥ π` and cost `≤ C₂ D¹² (log D)⁶`; (lower) under
  the sampled sixth-moment bound `htransfer` with constant `CT` (the hypothesis of `exponent_twelve_gw_footprint`,
  removed by part Yt), every search of the class with null `≤ α` and averaged power `≥ π` has expected cost
  `≥ cε D^(12-ε)`.

Proof plan.
* `yu_upper_gw`: `yu_regime_snr lo hi hlh hκ hα hπ0 hπ` gives `C₁, D₁`; `K = yuKbox lo hi ≥ 1` (`yu_kbox_ge_one`);
  `yu_regime_cost (K := K) (C₁ := C₁)` gives `D₂`. Take `C₂ = K (2C₁)⁶ > 0` and `D₀ = max D₁ D₂`. For `D ≥ D₀` and `T`
  in the window: `1 ≤ T` and the SNR condition from `yu_regime_snr`; `yu_upper_gw_explicit` (with `D > 0` from
  `D ≥ 3`) gives `ι, S` and the conjuncts. Class: `Fintype.card ι ≤ K T⁶ ≤ D^13` (`yu_regime_cost`, `T ≥ 0`);
  activation clauses `{∅}` (`Finset.card_singleton`, `1 ≤ D^13` by `Real.one_le_rpow`), width `card ∅ = 0 ≤ log D ^ (1:ℝ)`
  (`Real.rpow_one`, `log D ≥ 0`); alarm clause count `= card ι ≤ D^13`, width `1 ≤ log D` (`D ≥ 3 > e`:
  `Real.exp_one_lt_d9`, `Real.le_log_iff_exp_le`). Cost: `S.cost x = card ι ≤ K T⁶ ≤ C₂ D¹² (log D)⁶`.
* `yu_exponent_exact`: `yu_upper_gw lo hi hlh hκ hα (by linarith) hπ` gives `C₁, C₂, D₀u`;
  `exponent_twelve 13 1 (8 * κmax ^ 6 * CT) hα.le hαπ hε` gives `D₀l, cε`. Take `D₀ = max (max D₀u D₀l) 3`.
  Upper part: the search of `yu_upper_gw` at amplitude `κ ≥ κmin`; averaged power by `yu_average_power μ (Set.Icc lo hi)`.
  Lower part: unpack `yuClass` into the three class hypotheses of `exponent_twelve`; signal family
  `s = gwSignal U t B D κ` on `Λ = ℝ × ℝ × ℝ`, measurable by `yu_gwSignal_measurable`; footprint for each gate by
  `exponent_twelve_gw_footprint U hU t hB (D > 0) (κ ≥ 0) (κ ≤ κmax) hCT μ htransfer (S.bank i)`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem yu_upper_gw (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) {κmin α π : ℝ} (hκ : 0 < κmin) (hα : 0 < α)
    (hπ0 : 0 ≤ π) (hπ : π < 1) :
    ∃ C₁ C₂ D₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ T : ℝ, C₁ * D ^ 2 * Real.log D ≤ T →
      T ≤ 2 * C₁ * D ^ 2 * Real.log D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (B : ℝ), 0 < B → (∀ j, |t j| ≤ T / 2) → B * T ≤ 2 * n →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : Search d ι),
        yuClass S 13 1 D ∧
        γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α ∧
        (∀ κ, κmin ≤ κ → ∀ lam ∈ Set.Icc lo hi,
          ENNReal.ofReal π ≤ γ d {x | S.alarm (x + gwSignal U t B D κ lam)}) ∧
        ∀ x, (S.cost x : ℝ) ≤ C₂ * D ^ 12 * Real.log D ^ 6 := by
  obtain ⟨C₁, D₁, hC1, hD1, hsnr⟩ := yu_regime_snr lo hi hlh hκ hα hπ0 hπ
  have hK1 : 1 ≤ yuKbox lo hi := yu_kbox_ge_one lo hi hlh
  obtain ⟨D₂, hD2, hcost⟩ := yu_regime_cost (K := yuKbox lo hi) (C₁ := C₁) (by linarith) (by linarith)
  refine ⟨C₁, yuKbox lo hi * (2 * C₁) ^ 6, max D₁ D₂, by linarith, by positivity, ?_⟩
  intro D hD T hT1 hT2 n d U hU t B hB ht hnB
  have hD1' : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD2' : D₂ ≤ D := le_trans (le_max_right _ _) hD
  have hD3 : 3 ≤ D := by linarith
  obtain ⟨hT1', hreq⟩ := hsnr D hD1' T hT1 hT2
  obtain ⟨hc1, hc2⟩ := hcost D hD2' T (by linarith) hT2
  obtain ⟨ι, hF, hE, S, hcard, hact, hwid, hclauses, -, hcostS, hnull, hpow⟩ :=
    yu_upper_gw_explicit U hU t lo hi hlh hT1' hB (by linarith) ht hnB hα hπ0 hπ hreq
  have hlog : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hD1r : 1 ≤ D ^ (13 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨ι, hF, hE, S, ⟨?_, fun i => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hnull, hpow, ?_⟩
  · exact hcard.trans hc2
  · rw [hact i, Finset.card_singleton]; simpa using hD1r
  · intro cl hcl
    rw [hact i, Finset.mem_singleton] at hcl
    subst hcl
    simp only [Finset.card_empty, Nat.cast_zero]
    rw [Real.rpow_one]; linarith
  · rw [hclauses]; exact hcard.trans hc2
  · intro cl hcl
    rw [hwid cl hcl, Real.rpow_one]; simpa using hlog
  · intro x
    rw [hcostS x]
    exact hcard.trans hc1


theorem yu_exponent_exact (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi) {κmin κmax CT α π ε : ℝ}
    (hκ : 0 < κmin) (hκm : κmin ≤ κmax) (hCT : 0 ≤ CT) (hα : 0 < α) (hαπ : α < π) (hπ : π < 1)
    (hε : 0 < ε) :
    ∃ C₁ C₂ cε D₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D → ∀ T : ℝ,
      C₁ * D ^ 2 * Real.log D ≤ T → T ≤ 2 * C₁ * D ^ 2 * Real.log D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (B κ : ℝ), 0 < B → (∀ j, |t j| ≤ T / 2) → B * T ≤ 2 * n →
      κmin ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ], μ (Set.Icc lo hi)ᶜ = 0 →
        -- upper bound: an exhaustive search of the class attains the target at cost `Õ(D¹²)`
        (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : Search d ι),
          yuClass S 13 1 D ∧
          γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α ∧
          (∀ lam ∈ Set.Icc lo hi, ENNReal.ofReal π ≤ γ d {x | S.alarm (x + gwSignal U t B D κ lam)}) ∧
          ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ ∧
          ∀ x, (S.cost x : ℝ) ≤ C₂ * D ^ 12 * Real.log D ^ 6) ∧
        -- lower bound: every search of the class needs expected work `≥ cε D^(12-ε)`
        ((∀ Kc : Matrix (Fin n) (Fin n) ℂ,
            ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
              ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3)) →
          ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Search d ι), yuClass S 13 1 D →
            γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α →
            ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U t B D κ lam)} ∂μ →
            ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d)) := by
  obtain ⟨C₁, C₂, D₀u, hC1, hC2, hup⟩ := yu_upper_gw lo hi hlh hκ hα (by linarith) hπ
  obtain ⟨D₀l, cε, hcε, hlow⟩ := exponent_twelve 13 1 (8 * κmax ^ 6 * CT) hα.le hαπ hε
  refine ⟨C₁, C₂, cε, max (max D₀u D₀l) 3, hC1, hC2, hcε, ?_⟩
  intro D hD T hT1 hT2 n d U hU t B κ hB ht hnB hκl hκu μ _ hμ
  have hDu : D₀u ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDl : D₀l ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD3 : 3 ≤ D := le_trans (le_max_right _ _) hD
  refine ⟨?_, ?_⟩
  · obtain ⟨ι, hF, hE, S, hS, hnull, hpow, hcost⟩ := hup D hDu T hT1 hT2 n d U hU t B hB ht hnB
    refine ⟨ι, hF, hE, S, hS, hnull, fun lam hlam => hpow κ hκl lam hlam, ?_, hcost⟩
    exact yu_average_power μ (Set.Icc lo hi) hμ _ (fun lam hlam => hpow κ hκl lam hlam)
  · intro htransfer ι hF hE S hS hnull hpow
    obtain ⟨h1, h2, h3⟩ := hS
    refine hlow D hDl d ι S (ℝ × ℝ × ℝ) μ (gwSignal U t B D κ)
      (yu_gwSignal_measurable U t B D κ) h1 h2 h3 ?_ hnull hpow
    intro i
    exact exponent_twelve_gw_footprint U hU t hB (by linarith) (by linarith) hκu hCT μ htransfer
      (S.bank i)


end GwExponent.Algebra
