-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadOGap
import GwExponent.Algebra.RereadChirpZero

/-!
# The switch-number bound for the Boolean chirp (package `RereadChirpSwitch`)

Source: PIPE2.md Thm 2.1 (in the acceptance-gap form of the Lean streaming theorem, not the KL form): for every
partition into blocks of at most `ℓ` coordinates and every oblivious program (in particular every multi-stage,
multi-order streaming pipeline), the number of block changes `K` of the address sequence controls the gap:
`(K + 2) S ≥ c n/h⁶` as long as `ℓ h⁴/n` is small.

Notation: `n = m³`, `c₂ = min (Δ²/128) (1/2)`, `w = c₂/h²`, `rereadC Δ = 7 Δ² c₂²/19200` (`RereadDefs`).

Statements.
* `chirp_switch_core`: if the gap under `zeroMean m h w C` (window and `C` switched off) is `≥ 3Δ/4`, then
  `rereadC Δ · n / h⁶ ≤ (switches blk O.reads + 2) · log₂ |St|`, for blocks of at most `ℓ` coordinates with
  `ℓ h⁴ ≤ (Δ²/1600) n`, `h²/n ≤ Δ²/128`, `1 ≤ h`, `0 < Δ ≤ 1`.
* `chirp_switch_bound`: the same from a gap `≥ Δ` under the chirp means (`C = ∅`).

Proof plan.
* `chirp_switch_core`: `β² = h²/n ≤ Δ²/128 ≤ 1/4`, `w = c₂/h² ∈ (0, 1/2]` (`c₂ ≤ 1/2`, `h ≥ 1`). Apply `obl_gap_card`
  with `μ = zeroMean m h w C`, `hμ = abs_zeroMean_le`, `Λ = 300 β²/w²` (`zeroMean_lambda`), `B = β²`
  (`sq_zeroMean_le`), `ℓ`, `ℓ β² ≤ ℓ h⁴/n ≤ Δ²/1600 ≤ 1` (`h² ≤ h⁴`), `|ι| = 2n` (`Fintype.card_prod`,
  `Fintype.card_fin`). With `L = log |St| ≥ 0`, `P = switches + 2`:
  `9Δ²/16 ≤ (oGap)² ≤ 1200 (β²/w²) P L + 200 ℓ β⁴ n` and `200 ℓ β⁴ n = 200 ℓ h⁴/n ≤ Δ²/8`, so
  `1200 (h⁶/(c₂² n)) P L ≥ 7Δ²/16` (`β²/w² = h⁶/(c₂² n)`, `field_simp`), i.e. `P L ≥ 7 Δ² c₂² n/(19200 h⁶)`.
  Square the gap: `pow_le_pow_left₀` from `0 ≤ 3Δ/4 ≤ oGap`. Finally `L ≤ log₂ |St|` (`Real.logb`, `Real.log 2 ≤ 1`),
  as at the end of `Streaming.streaming_bound`. `div_le_iff₀`, `nlinarith`.
* `chirp_switch_bound`: `chirp_zero_close` with `C = ∅`, `f = O.acc` (values in `{0,1}`): the cost is
  `√(4 c₂ + 2β²)` (since `n w β² = c₂`, `2(2 n w + 1) β² = 4 c₂ + 2 β²`) `≤ √(Δ²/32 + Δ²/64) ≤ Δ/4`
  (`Real.sqrt_le_sqrt`, `Real.sqrt_sq`); the null part of `oGap` is unchanged, so the gap under `zeroMean ... ∅` is
  `≥ 3Δ/4`; apply `chirp_switch_core`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Basic bounds on the window `w = min (Δ²/128) (1/2) / h²`: it is positive and at most `1/2`. -/
private lemma switch_window_pos {Δ : ℝ} (hΔ : 0 < Δ) {h : ℝ} (hh : 1 ≤ h) :
    0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2 ∧ min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2 ≤ 1 / 2 := by
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hc1 : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hh2 : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  refine ⟨div_pos hc0 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The `1/4` bound on `h²/m³` from the bound `h²/m³ ≤ Δ²/128` and `Δ ≤ 1`. -/
private lemma switch_beta_le {Δ : ℝ} (hΔ1 : Δ ≤ 1) (hΔ : 0 < Δ) {x : ℝ} (hx : x ≤ Δ ^ 2 / 128) :
    x ≤ 1 / 4 := by
  have : Δ ^ 2 ≤ 1 := by nlinarith
  linarith

/-- The block-size hypothesis turns into `ℓ · h²/m³ ≤ 1` (uses `h ≥ 1`). -/
private lemma switch_ell_beta {Δ : ℝ} (hΔ1 : Δ ≤ 1) (hΔ : 0 < Δ) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (ℓ : ℕ) (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) :
    (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ 1 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  have hh2' : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  have hh2 : h ^ 2 ≤ h ^ 4 := by
    have e : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    rw [e]; nlinarith
  have h1 : (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 1600 := by
    rw [div_le_iff₀ hn]; exact hℓh
  have h2 : h ^ 2 / (m : ℝ) ^ 3 ≤ h ^ 4 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right hh2 hn.le
  have h3 : (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ (ℓ : ℝ) * (h ^ 4 / (m : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h4 : (ℓ : ℝ) * (h ^ 4 / (m : ℝ) ^ 3) = (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 := by ring
  linarith


theorem chirp_switch_core {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (C : Finset (CIdx m)) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (O : OMachine (CIdx m) St)
    (hgap : 3 * Δ / 4 ≤ oGap (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2) C) O) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hn0 : (m : ℝ) ^ 3 ≠ 0 := hn.ne'
  have hh0 : (0 : ℝ) < h := by linarith
  have hh2 : (1 : ℝ) ≤ h ^ 2 := by nlinarith
  obtain ⟨hw, hw1⟩ := switch_window_pos hΔ hh
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hcle : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≤ Δ ^ 2 / 128 := min_le_left _ _
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := switch_beta_le hΔ1 hΔ hβ
  have : Nonempty (Label m) :=
    ⟨(⟨0, by omega⟩, ⟨0, pow_pos (by omega) 2⟩, ⟨0, pow_pos (by omega) 3⟩)⟩
  have hB0 : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have hΛ0 : 0 ≤ 300 * (h ^ 2 / (m : ℝ) ^ 3) / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ^ 2 := by
    positivity
  have hG := obl_gap_card O blk (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) C)
    (fun θ j => abs_zeroMean_le m h _ C θ j hβ4) hΛ0
    (fun a => zeroMean_lambda m hm h hw hw1 C a) hB0
    (fun θ j => sq_zeroMean_le m h _ C θ j) ℓ hℓ (switch_ell_beta hΔ1 hΔ m hm h hh ℓ hℓh)
  have hcard : ((Fintype.card (CIdx m) : ℕ) : ℝ) = 2 * (m : ℝ) ^ 3 := by
    simp only [CIdx, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at hG
  have hgap2 : (3 * Δ / 4) ^ 2 ≤ oGap (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) C) O ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  -- the logarithm conversion
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log (Fintype.card St) := Real.log_natCast_nonneg _
  have hlogb : Real.log (Fintype.card St) ≤ Real.logb 2 (Fintype.card St) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    exact mul_le_of_le_one_right hL0 hlog2
  have hPL : ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) ≤
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) :=
    mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg _)
  -- the Λ term times the positive factor `c² n`
  have hT : 4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ^ 2) *
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) *
        (min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3) =
      1200 * h ^ 6 * (((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St)) := by
    field_simp
    ring
  have hE : 100 * (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ^ 2 * (2 * (m : ℝ) ^ 3) ≤ Δ ^ 2 / 8 := by
    have hEq : 100 * (ℓ : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ^ 2 * (2 * (m : ℝ) ^ 3) =
        200 * ((ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3) := by
      field_simp
      ring
    rw [hEq]
    have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
    have hh4 : (ℓ : ℝ) * h ^ 4 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 1600 := by
      rw [div_le_iff₀ hn]; exact hℓh
    linarith
  have e : (3 * Δ / 4) ^ 2 = (9 : ℝ) * Δ ^ 2 / 16 := by ring
  rw [e] at hgap2
  have hA : (7 : ℝ) * Δ ^ 2 / 16 ≤ 4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ^ 2) *
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.log (Fintype.card St) := by
    linarith [hG, hE, hgap2]
  have hcpos : (0 : ℝ) ≤ min (Δ ^ 2 / 128) (1 / 2 : ℝ) ^ 2 * (m : ℝ) ^ 3 := by positivity
  have hB := mul_le_mul_of_nonneg_right hA hcpos
  rw [hT] at hB
  have h6 : (0 : ℝ) ≤ h ^ 6 := by positivity
  have hfin := mul_le_mul_of_nonneg_right hPL h6
  unfold rereadC
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hB, hfin]

theorem chirp_switch_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (O : OMachine (CIdx m) St) (hgap : Δ ≤ oGap (chirpMean m h) O) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  obtain ⟨hw, hw1⟩ := switch_window_pos hΔ hh
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := switch_beta_le hΔ1 hΔ hβ
  have hf : ∀ x : CIdx m → Bool, 0 ≤ O.acc x ∧ O.acc x ≤ 1 := by
    intro x
    unfold OMachine.acc
    split_ifs <;> norm_num
  have hclose := chirp_zero_close m hm h hβ4 hw (∅ : Finset (CIdx m)) O.acc hf
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hc0 : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hcle : min (Δ ^ 2 / 128) (1 / 2 : ℝ) ≤ Δ ^ 2 / 128 := min_le_left _ _
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  have hX : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
      (h ^ 2 / (m : ℝ) ^ 3) = 4 * min (Δ ^ 2 / 128) (1 / 2 : ℝ) + 2 * (h ^ 2 / (m : ℝ) ^ 3) := by
    have hh0 : h ≠ 0 := (by linarith : (0 : ℝ) < h).ne'
    have hn0 : (m : ℝ) ^ 3 ≠ 0 := hn.ne'
    rw [Finset.card_empty]
    field_simp
    ring
  have hsqrt : Real.sqrt ((((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
      (h ^ 2 / (m : ℝ) ^ 3)) ≤ Δ / 4 := by
    have key : (((∅ : Finset (CIdx m)).card : ℝ) + 2 * (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2)) + 1)) *
        (h ^ 2 / (m : ℝ) ^ 3) ≤ (Δ / 4) ^ 2 := by
      rw [hX]
      have e : (Δ / 4) ^ 2 = Δ ^ 2 / 16 := by ring
      rw [e]
      linarith
    calc Real.sqrt _ ≤ Real.sqrt ((Δ / 4) ^ 2) := Real.sqrt_le_sqrt key
      _ = Δ / 4 := Real.sqrt_sq (by positivity)
  have habs := (abs_le.mp (hclose.trans hsqrt)).2
  have hgap' : 3 * Δ / 4 ≤ oGap (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2 : ℝ) / h ^ 2) ∅) O := by
    unfold oGap at hgap ⊢
    linarith
  exact chirp_switch_core hΔ hΔ1 m hm h hh hβ ∅ blk ℓ hℓ hℓh O hgap'

end GwExponent.Algebra
