-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadEpochSw
import GwExponent.Algebra.RereadCond
import GwExponent.Algebra.RereadChirpSwitch

/-!
# REREAD Thm 2: oblivious machines with short re-read spans (package `RereadThm2`)

Source: REREAD.md sect. 4, Thm 2: oblivious machine, address sequence `a_1..a_T`, `w_j` = span of the reads of `j`,
`W = ∑ w_j ≤ Δ² q n/(16 h²)` ⟹ `(T/q + 2)(S + 1) ≥ c_Δ n/h⁶`. No bound on the number of reads per bit.

Deviation: the proof here does not use Lemma F (FRESH) at all. After hard-wiring the crossing set, the program is
oblivious and every remaining coordinate is read inside one epoch, so the epoch-boundary states form a *rectangle*
transcript for the epoch blocks, and the proved weak-block lemma (STREAMING (1)) applies directly
(`RereadChirpSwitch`). The constant is explicit and the span condition is `W h² ≤ q Δ² n/64`.

Statement (`reread_oblivious_bound`, `n = m³`, `T = O.reads.length` reads; internal steps are free):
for `0 < Δ ≤ 1`, `1 ≤ h`, `h²/n ≤ Δ²/128`, `1 ≤ q`, `q h⁴ ≤ (Δ²/1600) n`, `W h² ≤ q (Δ²/64) n` and gap `≥ Δ`:

  `rereadC Δ · n/h⁶ ≤ (T/q + 3) · log₂ |St|`.

Proof plan.
1. `exists_offset O.reads q`: `U < q` with `q |C| ≤ W`, `C = crossSet O.reads q U`; then `|C| h²/n ≤ Δ²/64`
   (`W h² ≤ q (Δ²/64) n`, divide by `q n`).
2. `chirp_zero_close` with this `C`, `w = c₂/h²`, `f = O.acc`: the cost is
   `√((|C| + 2(2nw+1)) β²) = √(|C|β² + 4c₂ + 2β²) ≤ √(Δ²/64 + Δ²/32 + Δ²/64) = Δ/4`; so
   `oGap (zeroMean m h w C) O ≥ 3Δ/4` (null part unchanged).
3. `exists_hardwire_gap` (`zeroMean_of_mem`): some `c` with `oGap (zeroMean ...) (O.hardwire C c) ≥ 3Δ/4`.
4. `chirp_switch_core` for `O.hardwire C c`, `blk = epochBlk O.reads q U`, `ℓ = q` (`epochBlk_card`), the same `C`:
   `rereadC Δ n/h⁶ ≤ (switches + 2) log₂|St|`; `hardwire_switches`: `switches + 2 ≤ T/q + 3` (natural division
   `≤` real division: `Nat.cast_div_le`); multiply by `log₂ |St| ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem reread_oblivious_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (hh : 1 ≤ h) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (q : ℕ) (hq : 1 ≤ q)
    (hqh : (q : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (O : OMachine (CIdx m) St)
    (hW : (totalSpan O.reads : ℝ) * h ^ 2 ≤ q * (Δ ^ 2 / 64) * (m : ℝ) ^ 3)
    (hgap : Δ ≤ oGap (chirpMean m h) O) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((O.reads.length : ℝ) / q + 3) * Real.logb 2 (Fintype.card St) := by
  -- basic positivity facts
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmR 3
  have hh0 : 0 < h := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith
  -- step 1: an offset `U` whose crossing set is small
  obtain ⟨U, hU, hcross⟩ := exists_offset O.reads q hq
  -- the crossing set has `|C| h²/n ≤ Δ²/64`
  have hcardC : ((crossSet O.reads q U).card : ℝ) * h ^ 2 ≤ Δ ^ 2 / 64 * (m : ℝ) ^ 3 := by
    have h1 : (q : ℝ) * ((crossSet O.reads q U).card : ℝ) ≤ (totalSpan O.reads : ℝ) := by
      exact_mod_cast hcross
    have h2 : (q : ℝ) * (((crossSet O.reads q U).card : ℝ) * h ^ 2) ≤
        (q : ℝ) * (Δ ^ 2 / 64 * (m : ℝ) ^ 3) := by
      calc (q : ℝ) * (((crossSet O.reads q U).card : ℝ) * h ^ 2)
          = ((q : ℝ) * ((crossSet O.reads q U).card : ℝ)) * h ^ 2 := by ring
        _ ≤ (totalSpan O.reads : ℝ) * h ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (q : ℝ) * (Δ ^ 2 / 64 * (m : ℝ) ^ 3) := by rw [← mul_assoc]; exact hW
    exact le_of_mul_le_mul_left h2 hq0
  have hβC : ((crossSet O.reads q U).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3) ≤ Δ ^ 2 / 64 := by
    rw [mul_div_assoc', div_le_iff₀ hm3]
    exact hcardC
  -- step 2: the chirp is close to its zeroed version (window `c₂/h²`, `C` switched off)
  have hβ4 : h ^ 2 / (m : ℝ) ^ 3 ≤ 1 / 4 := by
    have : Δ ^ 2 / 128 ≤ 1 / 4 := by linarith
    linarith
  have hc₂pos : 0 < min (Δ ^ 2 / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hc₂le : min (Δ ^ 2 / 128) (1 / 2) ≤ Δ ^ 2 / 128 := min_le_left _ _
  have hw : 0 < min (Δ ^ 2 / 128) (1 / 2) / h ^ 2 := div_pos hc₂pos (by positivity)
  have hkey : (m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2) * (h ^ 2 / (m : ℝ) ^ 3)
      = min (Δ ^ 2 / 128) (1 / 2) := by
    field_simp
  have hcost : Real.sqrt ((((crossSet O.reads q U).card : ℝ) + 2 *
      (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2)) + 1)) * (h ^ 2 / (m : ℝ) ^ 3))
      ≤ Δ / 4 := by
    have hexp : (((crossSet O.reads q U).card : ℝ) + 2 *
        (2 * ((m : ℝ) ^ 3 * (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2)) + 1)) * (h ^ 2 / (m : ℝ) ^ 3)
        = ((crossSet O.reads q U).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)
          + 4 * min (Δ ^ 2 / 128) (1 / 2) + 2 * (h ^ 2 / (m : ℝ) ^ 3) := by
      linear_combination 4 * hkey
    have hsq : (Δ / 4) ^ 2 = Δ ^ 2 / 16 := by ring
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_of_eq (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Δ / 4)))
    rw [hexp, hsq]
    linarith
  have hf : ∀ x, 0 ≤ O.acc x ∧ O.acc x ≤ 1 := by
    intro x
    unfold OMachine.acc
    split_ifs <;> norm_num
  have hdiff := chirp_zero_close m hm h hβ4 hw (crossSet O.reads q U) O.acc hf
  have hzero : 3 * Δ / 4 ≤ oGap (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2) (crossSet O.reads q U))
      O := by
    unfold oGap at hgap ⊢
    have habs := abs_le.1 (hdiff.trans hcost)
    linarith [habs.1, habs.2]
  -- step 3: hard-wire the crossing set to a good constant
  obtain ⟨c, hc⟩ := exists_hardwire_gap (crossSet O.reads q U)
    (zeroMean m h (min (Δ ^ 2 / 128) (1 / 2) / h ^ 2) (crossSet O.reads q U))
    (fun θ j hj => zeroMean_of_mem m h _ _ θ hj) O
  have hgapH := le_trans hzero hc
  -- step 4: switch bound for the hard-wired machine
  have hcore := chirp_switch_core hΔ hΔ1 m hm h hh hβ (crossSet O.reads q U)
    (epochBlk O.reads q U) q (fun b => epochBlk_card O.reads q U hq hU b) hqh
    (O.hardwire (crossSet O.reads q U) c) hgapH
  -- step 5: the number of switches is at most `T/q + 3`
  have hsw := hardwire_switches O q U hq hU c
  have hswR : ((switches (epochBlk O.reads q U)
      (O.hardwire (crossSet O.reads q U) c).reads + 2 : ℕ) : ℝ) ≤ (O.reads.length : ℝ) / q + 3 := by
    have h1 := Nat.cast_le (α := ℝ) |>.2 hsw
    have h2 : (((O.reads.length / q + 3 : ℕ)) : ℝ) = ((O.reads.length / q : ℕ) : ℝ) + 3 := by
      push_cast
      ring
    have h3 : ((O.reads.length / q : ℕ) : ℝ) ≤ (O.reads.length : ℝ) / q := Nat.cast_div_le
    linarith
  have hL : 0 ≤ Real.logb 2 (Fintype.card St) := by
    rcases Nat.eq_zero_or_pos (Fintype.card St) with h0 | hpos
    · simp [h0]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hpos)
  calc rereadC Δ * (m : ℝ) ^ 3 / h ^ 6
      ≤ ((switches (epochBlk O.reads q U)
          (O.hardwire (crossSet O.reads q U) c).reads + 2 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) :=
        hcore
    _ ≤ ((O.reads.length : ℝ) / q + 3) * Real.logb 2 (Fintype.card St) :=
        mul_le_mul_of_nonneg_right hswR hL

end GwExponent.Algebra
