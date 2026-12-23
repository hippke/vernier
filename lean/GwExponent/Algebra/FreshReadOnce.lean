-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshChirpEpoch
import GwExponent.Algebra.FreshHorizon

/-!
# Adaptive read-once machines need `S + 1 ≥ c n / h¹⁰` (package `FreshReadOnce`)

Source: FRESH.md, claim, first paragraph ("Any adaptive machine reading each input bit at most once, with a fixed
acceptance gap, has to retain `Ω_Δ(n/h¹⁰)` bits of state at some point ... There is no fixed-order requirement"),
and the last paragraph of the proof ("for a read-once run use `p ≤ ⌈2n/q⌉ + 1`. Thus `S + 1 = Ω_Δ(n/h¹⁰)`").

Statement (`chirp_read_once_bound`): with `n = m³`, `c = freshC Δ`, `1 ≤ h`, `h⁴ ≤ c n`: every adaptive machine
`M : AMachine (CIdx m) St` that is read-once within `T` steps (on every input; `T` arbitrary) and has acceptance gap
`≥ Δ` after `T` steps satisfies

  `c² n / (5 h¹⁰) ≤ log₂ |St| + 1`.

Proof plan. Let `N = |CIdx m| = 2n`, `T₀ = min T N`, `q = ⌊c n / h⁴⌋₊` (`Nat.floor`; `1 ≤ q` from `h⁴ ≤ c n`,
`q h⁴ ≤ c n` from `Nat.floor_le`, and `q ≥ c n/(2 h⁴)` from `Nat.lt_floor_add_one` and `c n/h⁴ ≥ 1`),
`p = (T₀ + q - 1)/q` (so `p q ≥ T₀`: `Nat.div_add_mod`/`Nat.lt_div_mul_add`, and `p ≤ T₀/q + 1 ≤ 2n/q + 1 ≤ 5 h⁴/c`).
Apply `chirp_epoch_bound` to `M' = (M.cut T₀).toEpoch q` with state type `St × Bool`:
`AMachine.toEpoch_depth`; freshness `AMachine.toEpoch_fresh` + `AMachine.cut_readOnce`; acceptance
`AMachine.toEpoch_acc` + `AMachine.cut_acc` (`T₀ ≤ p q`), so `M'.acc p = M.acc T` and the gap hypothesis transfers.
This gives `c n/h⁶ ≤ p · log₂ (2 |St|) = p (log₂ |St| + 1)` (`Fintype.card_prod`, `Fintype.card_bool`,
`Real.logb_mul`, `Real.logb_self_eq_one`). With `p ≤ 5 h⁴/c` (`c ≤ 1/4`, `h ≥ 1`) and `log₂|St| + 1 ≥ 0`:
`log₂|St| + 1 ≥ c n/(h⁶ p) ≥ c² n/(5 h¹⁰)` (`div_le_iff₀`, `nlinarith`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The constant `freshC Δ` is positive for `Δ > 0` (each entry of the `min` is positive). -/
private lemma freshC_pos_ro {Δ : ℝ} (hΔ : 0 < Δ) : 0 < freshC Δ := by
  unfold freshC
  have hc : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

/-- The constant `freshC Δ` is at most `1/4`. -/
private lemma freshC_le_quarter_ro (Δ : ℝ) : freshC Δ ≤ 1 / 4 := min_le_left _ _

/-- Real arithmetic of the epoch count: with `P = p`, `Q = q` (`q ≥ 1`), `0 < c ≤ 1/4`, `1 ≤ H = h⁴`,
`P Q < 2 n + Q` and `c n < 2 Q H`, one has `P c ≤ 5 H`. -/
private lemma epochs_times_c_le {P Q c n H : ℝ} (hc0 : 0 < c) (hc4 : c ≤ 1 / 4) (hH : 1 ≤ H)
    (hQ : 1 ≤ Q) (hP : P * Q < 2 * n + Q) (hX : c * n < 2 * Q * H) : P * c ≤ 5 * H := by
  have e1 : P * Q * c < (2 * n + Q) * c := mul_lt_mul_of_pos_right hP hc0
  have e2 : c * Q ≤ H * Q := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e3 : P * c * Q < 5 * H * Q := by nlinarith
  exact le_of_lt (lt_of_mul_lt_mul_right e3 (by linarith))

theorem chirp_read_once_bound {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : AMachine (CIdx m) St) (T : ℕ) (hR : M.ReadOnce T)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc T) - expect nullLaw (M.acc T)) :
    freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10 ≤ Real.logb 2 (Fintype.card St) + 1 := by
  -- basic facts about the constants
  have hc0 : 0 < freshC Δ := freshC_pos_ro hΔ
  have hc4 : freshC Δ ≤ 1 / 4 := freshC_le_quarter_ro Δ
  have hh0 : 0 < h := by linarith
  have hhne : h ≠ 0 := ne_of_gt hh0
  have h4pos : 0 < h ^ 4 := by positivity
  have h4one : 1 ≤ h ^ 4 := one_le_pow₀ hh
  have hn0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  -- the epoch length `q = ⌊c n / h⁴⌋₊`
  have hX1 : 1 ≤ freshC Δ * (m : ℝ) ^ 3 / h ^ 4 := (one_le_div h4pos).mpr hn
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = ⌊freshC Δ * (m : ℝ) ^ 3 / h ^ 4⌋₊ := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq_def]; exact (Nat.one_le_floor_iff _).mpr hX1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqle : (q : ℝ) ≤ freshC Δ * (m : ℝ) ^ 3 / h ^ 4 := by
    rw [hq_def]; exact Nat.floor_le (by positivity)
  have hqlt : freshC Δ * (m : ℝ) ^ 3 / h ^ 4 < (q : ℝ) + 1 := by
    rw [hq_def]; exact Nat.lt_floor_add_one _
  have hq_mul : (q : ℝ) * h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hqle h4pos.le
    rwa [div_mul_cancel₀ _ h4pos.ne'] at this
  have hX_lt : freshC Δ * (m : ℝ) ^ 3 < 2 * (q : ℝ) * h ^ 4 := by
    have h1 : freshC Δ * (m : ℝ) ^ 3 / h ^ 4 < 2 * (q : ℝ) := by linarith
    rwa [div_lt_iff₀ h4pos] at h1
  -- the number of epochs `p = ⌈T₀ / q⌉`, where `T₀ = min T |CIdx m|`
  have hN : Fintype.card (CIdx m) = m ^ 3 * 2 := by simp [CIdx, Fintype.card_prod]
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, T₀ = min T (Fintype.card (CIdx m)) := ⟨_, rfl⟩
  have hT₀N : T₀ ≤ Fintype.card (CIdx m) := by rw [hT₀]; exact min_le_right _ _
  have hT₀T : T₀ ≤ T := by rw [hT₀]; exact min_le_left _ _
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (T₀ + q - 1) / q := ⟨_, rfl⟩
  have hA := Nat.div_mul_le_self (T₀ + q - 1) q
  have hB := Nat.lt_div_mul_add (a := T₀ + q - 1) (b := q) (by omega)
  rw [← hp] at hA hB
  have hpq : T₀ ≤ p * q := by omega
  have hpN : p * q < Fintype.card (CIdx m) + q := by omega
  have hpR : (p : ℝ) * q < 2 * (m : ℝ) ^ 3 + q := by
    have h1 : ((p * q : ℕ) : ℝ) < ((Fintype.card (CIdx m) + q : ℕ) : ℝ) := by exact_mod_cast hpN
    rw [hN] at h1
    push_cast at h1
    linarith
  have hpc : (p : ℝ) * freshC Δ ≤ 5 * h ^ 4 :=
    epochs_times_c_le hc0 hc4 h4one (by exact_mod_cast hq1) hpR hX_lt
  -- the machine cut at `T₀` and read in epochs of `q` reads
  have hcut : (M.cut T₀).ReadOnce (p * q) := by
    rw [hT₀]; exact M.cut_readOnce hR (min_le_left _ _) (p * q)
  have hF : ((M.cut T₀).toEpoch q).Fresh p := (AMachine.toEpoch_fresh _ q p).mpr hcut
  have hD : ((M.cut T₀).toEpoch q).EpochDepth q := AMachine.toEpoch_depth _ q
  have hacc : ((M.cut T₀).toEpoch q).acc p = M.acc T := by
    rw [AMachine.toEpoch_acc, hT₀]
    exact AMachine.cut_acc M hR (by rw [← hT₀]; exact hpq)
  have hgap' : Δ ≤ mixExpect (chirpMean m h) (((M.cut T₀).toEpoch q).acc p)
      - expect nullLaw (((M.cut T₀).toEpoch q).acc p) := by
    rw [hacc]; exact hgap
  have hE := chirp_epoch_bound hΔ m h hh hn ((M.cut T₀).toEpoch q) p q hq1 hq_mul hF hD hgap'
  -- logarithms: `log₂ |St × Bool| = log₂ |St| + 1`
  have : Nonempty St := ⟨M.init⟩
  have hS0 : (Fintype.card St : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card St := by exact_mod_cast Fintype.card_pos
    exact ne_of_gt this
  have hS1 : (1 : ℝ) ≤ Fintype.card St := by exact_mod_cast Fintype.card_pos
  have hcardprod : ((Fintype.card (St × Bool) : ℕ) : ℝ) = (Fintype.card St : ℝ) * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  rw [hcardprod, Real.logb_mul hS0 two_ne_zero, Real.logb_self_eq_one one_lt_two] at hE
  have hL : 0 ≤ Real.logb 2 (Fintype.card St) + 1 := by
    have := Real.logb_nonneg (b := 2) one_lt_two hS1
    linarith
  -- combine: `c n / h⁶ ≤ p (log₂|St| + 1)` and `p c ≤ 5 h⁴`
  have key : freshC Δ * (freshC Δ * (m : ℝ) ^ 3 / h ^ 6) ≤
      5 * h ^ 4 * (Real.logb 2 (Fintype.card St) + 1) := by
    have e1 := mul_le_mul_of_nonneg_left hE hc0.le
    have e2 := mul_le_mul_of_nonneg_right hpc hL
    nlinarith [e1, e2]
  have hrw : freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10
      = (freshC Δ * (freshC Δ * (m : ℝ) ^ 3 / h ^ 6)) / (5 * h ^ 4) := by
    field_simp
  rw [hrw, div_le_iff₀ (by positivity)]
  linarith [key]

end GwExponent.Algebra
