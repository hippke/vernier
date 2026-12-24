-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderSearch
import GwPaper.LcClauseCount
import GwPaper.LcWork
import GwExponent.Theorems

/-!
# Part Lc: the exponent 12 for ladder searches, with shared work (package `LcLadderTwelve`)

Statement (`lc_ladder_twelve`): fix `a, c, C₀`, `0 ≤ α < π`, `ε > 0`. There are `D₀` and `cε > 0` such that for every
`D ≥ D₀` and every ladder `L` (any data dimension, stages `K`, templates `V`, blocks `blk`) with
* the cap rule `L.CapRule`, at most `P` parents per template, caps `≤ w`, `v ∈ blk k v`;
* `2 (K+1) #V ≤ D^a` gates, `lcClauseBound K w #V P ≤ D^a` clauses, width `(w+1)(K+1) ≤ (log D)^c`;
* every stage and early-alarm gate of stages `k ≤ K` has footprint `∫ ν⁶ dμ ≤ C₀ D^-12` against the signal family `s`;
* null probability of the alarm event `≤ α` (bounded by `lc_alarmEv_le`) and averaged power `≥ π`;
the expected shared work is at least `cε D^(12-ε)`.

Proof plan. Take `⟨D₀, c₀, hc₀, h⟩ := exponent_twelve a c C₀ hα hαπ hε` and `cε := c₀ / 2`. Given the data, obtain
`T` from `L.lc_ladder_search hR`. Check the hypotheses of `h D hD d (LcIdx K V) T Λ μ s hs`:
* `Fintype.card (LcIdx K V) ≤ D^a`: `lc_card_idx` and the cast (`Nat.cast_mul`, `mul_comm`).
* activation clauses: `T.act = L.lcAct`; counts by `lc_act_count hP w` (cast, `≤ lcClauseBound ≤ D^a`), widths by
  `lc_act_width w` and `hwidth` (cast monotone: `Nat.cast_le`).
* alarm clauses: `T.alarmEv = L.lcAlarmEv`; `lc_alarm_count hP hw`, `lc_alarm_width hw`.
* footprint for every `i = (k, v, b)`: `T.bank i = L.lcBank i`; unfold `Ladder.lcBank`; for `b = false` or
  `egate = none` it is `L.gate k v` (`Option.getD_none`), else `g` with `L.egate k v = some g`; `k = (i.1 : ℕ) ≤ K`.
* null alarm: `T.alarmEv.set T.bank 0 = L.lcAlarmEvSet` (`PosEvent.set`, `Ladder.lcAlarmEvSet`; `rfl` after rewriting).
* power: `{x | T.alarm (x + s l)} = {x | L.alarm (x + s l)}` (`Set.ext`, alarm equivalence).
Then `ofReal (c₀ D^(12-ε)) ≤ ∫⁻ T.cost = ∫⁻ #(L.lcEvalGates x) ≤ ∫⁻ 2 · L.lcWork blk x` (`lintegral_mono`,
`lc_cost_le_work`, `Nat.cast_le`, `Nat.cast_mul`) `= 2 ∫⁻ L.lcWork` (`lintegral_const_mul'`/`lintegral_const_mul`
with a measurable-free version: use `lintegral_const_mul'` with `2 ≠ ⊤`); divide by `2`:
`ofReal (c₀/2 · D^(12-ε)) = ofReal (c₀ D^(12-ε)) / 2` (`ENNReal.ofReal_div_of_pos`, `ENNReal.div_le_of_le_mul`).
-/

open MeasureTheory GwExponent
open scoped ENNReal

namespace GwPaper.Lc

theorem lc_ladder_twelve (a c C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d K : ℕ) (V : Type) [Fintype V] [DecidableEq V] (L : Ladder d K V) (blk : ℕ → V → Finset V)
        (P w : ℕ), L.CapRule → L.ParentsLE P → L.CapLE w → (∀ k v, v ∈ blk k v) →
        ((2 * (K + 1) * Fintype.card V : ℕ) : ℝ) ≤ D ^ a →
        ((lcClauseBound K w (Fintype.card V) P : ℕ) : ℝ) ≤ D ^ a →
        (((w + 1) * (K + 1) : ℕ) : ℝ) ≤ Real.log D ^ c →
        ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        (∀ k ≤ K, ∀ v, ∫⁻ l, ENNReal.ofReal (response (L.gate k v) (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        (∀ k ≤ K, ∀ v g, L.egate k v = some g → ∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        γ d L.lcAlarmEvSet ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | L.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨D₀, c₀, hc₀, h⟩ := exponent_twelve a c C₀ hα hαπ hε
  refine ⟨D₀, c₀ / 2, half_pos hc₀, fun D hD d K V _ _ L blk P w hR hP hw hblk hcard hcl hwid
    Λ _ μ _ s hs hf he hnull hpow => ?_⟩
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
  have hfoot : ∀ i, ∫⁻ l, ENNReal.ofReal (response (T.bank i) (s l) ^ 6) ∂μ ≤
      ENNReal.ofReal (C₀ * D ^ (-12 : ℝ)) := by
    intro i
    obtain ⟨k, v, b⟩ := i
    have hk : (k : ℕ) ≤ K := Nat.lt_succ_iff.1 k.is_lt
    rw [h1]
    unfold Ladder.lcBank
    dsimp only
    split_ifs with hb
    · rcases hg : L.egate (k : ℕ) v with _ | g
      · simpa [hg] using hf (k : ℕ) hk v
      · simpa [hg] using he (k : ℕ) hk v g hg
    · exact hf (k : ℕ) hk v
  have hnull' : γ d (T.alarmEv.set T.bank 0) ≤ ENNReal.ofReal α := by
    have : T.alarmEv.set T.bank 0 = L.lcAlarmEvSet := by
      rw [h3, h1]; rfl
    rw [this]; exact hnull
  have hpow' : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | T.alarm (x + s l)} ∂μ := by
    have : ∀ l, {x | T.alarm (x + s l)} = {x | L.alarm (x + s l)} := fun l =>
      Set.ext fun x => h4 _
    simpa only [this] using hpow
  have key := h D hD d (LcIdx K V) T Λ μ s hs hcardI hact halarm hfoot hnull' hpow'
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
