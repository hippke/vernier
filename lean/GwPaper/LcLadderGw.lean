-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderSearch
import GwPaper.LcClauseCount
import GwPaper.LcWork
import GwExponent.Algebra.YtMain

/-!
# Part Lc: the exponent 12 for ladder searches on the sampled GW family, unconditional (package `LcLadderGw`)

Statement (`lc_ladder_twelve_gw`): as `lc_ladder_twelve`, with the footprint hypothesis discharged for the GW chirp
family on centred uniform samples (`yt_exponent_twelve_gw_uniform`, YtMain.lean): span `T ≥ 0`, guard `1 ≤ B`,
`4 Lb (1 + T)² ≤ B`, `n ≤ B T + 1`, amplitude `0 ≤ κ ≤ κmax`, source law with density `≤ M` on `[-Lb, Lb]³`.
No hypothesis on the signal family is left; the ladder hypotheses are the cap rule, `P`, `w`, the blocks, and the
size / clause / width bounds.

Proof plan. As `lc_ladder_twelve`, with `yt_exponent_twelve_gw_uniform a c κmax M Lb hM hL hα hαπ hε` in place of
`exponent_twelve`: obtain `⟨D₀, c₀, hc₀, h⟩`, `cε := c₀/2`; for the given data take `T` from `L.lc_ladder_search hR`
and apply `h D hD n d U hU T' B κ hT hB hBL hn hκ hκm μ hμ (LcIdx K V) T` (here `T'` is the span; rename the search),
with the same card / clause / width checks (`lc_card_idx`, `lc_act_count`, `lc_act_width`, `lc_alarm_count`,
`lc_alarm_width`) and the same alarm-set and power rewrites; finish with `lc_cost_le_work` and the division by 2.
-/

open MeasureTheory GwExponent GwExponent.Algebra
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_ladder_twelve_gw (a c κmax M Lb : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ Lb) {α π : ℝ} (hα : 0 ≤ α)
    (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 0 ≤ T → 1 ≤ B → 4 * Lb * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 →
        0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox Lb) →
      ∀ (K : ℕ) (V : Type) [Fintype V] [DecidableEq V] (L : Ladder d K V) (blk : ℕ → V → Finset V)
        (P w : ℕ), L.CapRule → L.ParentsLE P → L.CapLE w → (∀ k v, v ∈ blk k v) →
        ((2 * (K + 1) * Fintype.card V : ℕ) : ℝ) ≤ D ^ a →
        ((lcClauseBound K w (Fintype.card V) P : ℕ) : ℝ) ≤ D ^ a →
        (((w + 1) * (K + 1) : ℕ) : ℝ) ≤ Real.log D ^ c →
        γ d L.lcAlarmEvSet ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ l, γ d {x | L.alarm (x + gwSignal U (ytUniform n B) B D κ l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, c₀, hc₀, h⟩ := yt_exponent_twelve_gw_uniform a c κmax M Lb hM hL hα hαπ hε
  refine ⟨D₀, c₀ / 2, half_pos hc₀, fun D hD n d U hU T' B κ hT hB hBL hn hκ hκm μ _ hμ K V _ _ L blk P w
    hR hP hw hblk hcard hcl hwid hnull hpow => ?_⟩
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := L.lc_ladder_search hR
  have hcardI : (Fintype.card (LcIdx K V) : ℝ) ≤ D ^ a := by
    rw [Ladder.lc_card_idx (K := K) (V := V)]
    refine le_trans (le_of_eq ?_) hcard
    push_cast
    ring
  have hact : ∀ i, ((T.act i).clauses.card : ℝ) ≤ D ^ a ∧
      ∀ cl ∈ (T.act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c := by
    intro i
    rw [h2]
    refine ⟨le_trans ?_ hcl, fun cl hcl' => le_trans ?_ hwid⟩
    · exact_mod_cast L.lc_act_count hP w i
    · exact_mod_cast L.lc_act_width w i cl hcl'
  have halarm : ((T.alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
      ∀ cl ∈ T.alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c) := by
    rw [h3]
    refine ⟨le_trans ?_ hcl, fun cl hcl' => le_trans ?_ hwid⟩
    · exact_mod_cast L.lc_alarm_count hP hw
    · exact_mod_cast L.lc_alarm_width hw cl hcl'
  have hnull' : γ d (T.alarmEv.set T.bank 0) ≤ ENNReal.ofReal α := by
    have : T.alarmEv.set T.bank 0 = L.lcAlarmEvSet := by
      rw [h3, h1]; rfl
    rw [this]; exact hnull
  have hpow' : ENNReal.ofReal π ≤
      ∫⁻ l, γ d {x | T.alarm (x + gwSignal U (ytUniform n B) B D κ l)} ∂μ := by
    have : ∀ l, {x | T.alarm (x + gwSignal U (ytUniform n B) B D κ l)} =
        {x | L.alarm (x + gwSignal U (ytUniform n B) B D κ l)} := fun l =>
      Set.ext fun x => h4 _
    simpa only [this] using hpow
  have key := h D hD n d U hU T' B κ hT hB hBL hn hκ hκm μ hμ (LcIdx K V) T hcardI hact halarm hnull' hpow'
  have hcost : ∫⁻ x, (T.cost x : ℝ≥0∞) ∂(γ d) ≤ 2 * ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun x => ?_
    rw [h5]
    have := L.lc_cost_le_work blk hblk x
    exact_mod_cast this
  have h2' : ENNReal.ofReal (c₀ * D ^ (12 - ε)) ≤ 2 * ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) :=
    key.trans hcost
  set X := c₀ / 2 * D ^ (12 - ε) with hX
  set I := ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d)
  have hc : c₀ * D ^ (12 - ε) = X + X := by rw [hX]; ring
  by_cases hX0 : 0 ≤ X
  · rw [hc, ENNReal.ofReal_add hX0 hX0, ← two_mul] at h2'
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2'
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hX0).le]
    exact zero_le

end GwPaper.Lc
