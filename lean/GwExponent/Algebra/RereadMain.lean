-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadGridPipe
import GwExponent.Algebra.RereadThm2
import GwExponent.Algebra.RereadThm3

/-!
# Part `Reread`: headline theorems (machines that re-read their input)

Sources: `REREAD.md` Thm 2 and Thm 3, `PIPE2.md` Thm 2.1 and Cor. 2.2, `TWOPASS.md`
Prop. A4 (a), (b). `n = m³`, `rereadC Δ = 7Δ²c₂²/19200`,
`c₂ = min (Δ²/128) (1/2)`, `freshC` from `FreshDefs`. No hypothesis on the chirp remains.

1. `reread_switch` (PIPE2 Thm 2.1, gap form): every oblivious program (time-indexed transitions, internal steps,
   arbitrary re-reads) and every partition into blocks of `≤ ℓ` coordinates with `ℓ h⁴ ≤ Δ² n/1600`:
   `rereadC Δ n/h⁶ ≤ (switches + 2) log₂ |St|`.
2. `reread_pipeline`: multi-stage, multi-order streaming pipelines: `(∑_t (switches_t + 1) + 1) log₂ |St|`.
3. `reread_multipass`: `p`-pass streaming machines with any (not necessarily duplicate-free) order.
4. `reread_rowcol` (PIPE2 Cor. 2.2, TWOPASS A4 (b)), `reread_decim` (TWOPASS A4 (a)).
5. `reread_oblivious` (REREAD Thm 2, explicit) and `reread_oblivious_exists` (the `n²/h¹⁰` form).
6. `reread_gap` (REREAD Thm 3, corrected with the time term `log₂(T + 1)`).

All but `reread_oblivious_exists` are closed by `exact`. Plan for `reread_oblivious_exists`: take
`c = min (Δ⁴/204800) (Δ² rereadC Δ/3200)` (positive: `rereadC Δ > 0` for `Δ > 0`) and `q = ⌊Δ² n/(1600 h⁴)⌋₊`.
From `h⁴ ≤ c n` and `Δ ≤ 1`: `h²/n ≤ h⁴/n ≤ Δ²/128`, `m ≥ 1`, `Δ² n/(1600 h⁴) ≥ 1` so `1 ≤ q`, `q h⁴ ≤ Δ² n/1600`
(`Nat.floor_le`), `q ≥ Δ² n/(3200 h⁴)` (`Nat.lt_floor_add_one` and `x ≥ 1`). Span: `W h² ≤ c n²/h⁴ ≤
Δ⁴ n²/(204800 h⁴) ≤ q Δ² n/64`. `reread_oblivious` gives `rereadC n/h⁶ ≤ (T/q + 3) L`; multiply by `q`:
`q rereadC n/h⁶ ≤ (T + 3q) L ≤ (T + n/h⁴) L` (`3q ≤ 3Δ²n/(1600h⁴) ≤ n/h⁴`), and
`q rereadC n/h⁶ ≥ Δ² rereadC n²/(3200 h¹⁰) ≥ c n²/h¹⁰`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem reread_switch {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (O : OMachine (CIdx m) St) (hgap : Δ ≤ oGap (chirpMean m h) O) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((switches blk O.reads + 2 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  exact chirp_switch_bound hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh O hgap

theorem reread_pipeline {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (init : St) (S : List (Machine (CIdx m) St × List (CIdx m))) (hS : S ≠ []) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      (((S.map (fun ML => switches blk ML.2 + 1)).sum + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  exact pipeline_switch_bound hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh init S hS accept hgap

theorem reread_multipass {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (hh : 1 ≤ h) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : Machine (CIdx m) St) (order : List (CIdx m)) (p : ℕ) (hp : 1 ≤ p)
    (hgap : Δ ≤ chirpGap m h M order p) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((p * (switches blk order + 1) + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St) := by
  exact multipass_switch_bound hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh M order p hp hgap

theorem reread_rowcol {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (q₁ q₂ k : ℕ) (hq : q₁ * q₂ = m ^ 3) (hk : 1 ≤ k)
    (hk₁ : k ≤ q₁) (hk₂ : k ≤ q₂) (hkh : 12800 * h ^ 4 ≤ Δ ^ 2 * (k : ℝ) ^ 2)
    {St : Type*} [Fintype St] [DecidableEq St] (init : St) (S : List (Machine (CIdx m) St × List (CIdx m)))
    (hS : S ≠ []) (hord : ∀ ML ∈ S, ML.2 = timeOrder m ∨ ML.2 = colOrder m q₁ q₂) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      2 * S.length * k * ((q₁ : ℝ) + q₂) * Real.logb 2 (Fintype.card St) := by
  exact rowcol_bound hΔ hΔ1 m hm h hh hβ q₁ q₂ k hq hk hk₁ hk₂ hkh init S hS hord accept hgap

theorem reread_decim {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) (hKn : K ≤ m ^ 3)
    (hKh : 6400 * h ^ 4 ≤ Δ ^ 2 * (K : ℝ))
    {St : Type*} [Fintype St] [DecidableEq St] (init : St) (S : List (Machine (CIdx m) St × List (CIdx m)))
    (hS : S ≠ []) (hord : ∀ ML ∈ S, ML.2 = timeOrder m ∨ ML.2 = decOrder m d) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ 2 * S.length * d * (K : ℝ) * Real.logb 2 (Fintype.card St) := by
  exact decim_bound hΔ hΔ1 m hm h hh hβ d K hd hK hKn hKh init S hS hord accept hgap

theorem reread_oblivious {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (hh : 1 ≤ h) (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (q : ℕ) (hq : 1 ≤ q)
    (hqh : (q : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (O : OMachine (CIdx m) St)
    (hW : (totalSpan O.reads : ℝ) * h ^ 2 ≤ q * (Δ ^ 2 / 64) * (m : ℝ) ^ 3)
    (hgap : Δ ≤ oGap (chirpMean m h) O) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      ((O.reads.length : ℝ) / q + 3) * Real.logb 2 (Fintype.card St) := by
  exact reread_oblivious_bound hΔ hΔ1 m hm h hh hβ q hq hqh O hW hgap

theorem reread_oblivious_exists {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ), 1 ≤ h → h ^ 4 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St : Type} [Fintype St] [DecidableEq St] (O : OMachine (CIdx m) St),
        (totalSpan O.reads : ℝ) * h ^ 6 ≤ c * ((m : ℝ) ^ 3) ^ 2 →
        Δ ≤ oGap (chirpMean m h) O →
          c * ((m : ℝ) ^ 3) ^ 2 / h ^ 10 ≤
            ((O.reads.length : ℝ) + (m : ℝ) ^ 3 / h ^ 4) * Real.logb 2 (Fintype.card St) := by
  -- positivity of the rate constant `rereadC Δ`
  have hR : 0 < rereadC Δ := by
    unfold rereadC
    have hmin : 0 < min (Δ ^ 2 / 128) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
    positivity
  have hΔ2 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
  have hΔ4 : Δ ^ 4 ≤ Δ ^ 2 := by
    calc Δ ^ 4 = Δ ^ 2 * Δ ^ 2 := by ring
      _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      _ = Δ ^ 2 := mul_one _
  -- the constant `c`
  obtain ⟨c, hc1, hc2, hcpos⟩ : ∃ c : ℝ, c ≤ Δ ^ 4 / 204800 ∧ c ≤ Δ ^ 2 * rereadC Δ / 3200 ∧ 0 < c :=
    ⟨min (Δ ^ 4 / 204800) (Δ ^ 2 * rereadC Δ / 3200), min_le_left _ _, min_le_right _ _,
      lt_min (by positivity) (by positivity)⟩
  refine ⟨c, hcpos, ?_⟩
  intro m h hh hn St _ _ O hW hgap
  have hh4 : (0:ℝ) < h ^ 4 := by positivity
  have hn0 : (0:ℝ) < c * (m : ℝ) ^ 3 := lt_of_lt_of_le hh4 hn
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp at hn0
    · omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (0:ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hh2' : (1:ℝ) ≤ h ^ 2 := one_le_pow₀ hh
  have hh24 : h ^ 2 ≤ h ^ 4 := by
    have e : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    rw [e]
    nlinarith
  -- the hypothesis `hβ` of the bounds
  have hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128 := by
    rw [div_le_iff₀ hn1]
    have hc3 : c * (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128 * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Δ]) hn1.le
    linarith
  -- the block length `q = ⌊x⌋₊` with `x = Δ² m³ / (1600 h⁴)`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * h ^ 4) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxh : x * h ^ 4 = Δ ^ 2 * (m : ℝ) ^ 3 / 1600 := by
    rw [hx]
    field_simp
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    have h1600 : 1600 * c ≤ Δ ^ 2 := by linarith [sq_nonneg Δ]
    have hm3 : 1600 * c * (m : ℝ) ^ 3 ≤ Δ ^ 2 * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h1600 hn1.le
    nlinarith
  have hq1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hx1)
  set q := ⌊x⌋₊ with hqdef
  have hqx : (q : ℝ) ≤ x := Nat.floor_le hx0
  have hxq : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hxhalf : x / 2 ≤ (q : ℝ) := by linarith
  -- `q h⁴ ≤ Δ² m³ / 1600` and `q h⁴ ≥ Δ² m³ / 3200`
  have hqh : (q : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hqx hh4.le
    linarith [hxh]
  have hqlow : Δ ^ 2 * (m : ℝ) ^ 3 / 3200 ≤ (q : ℝ) * h ^ 4 := by
    have := mul_le_mul_of_nonneg_right hxhalf hh4.le
    linarith [hxh]
  -- the span hypothesis of `reread_oblivious`
  have hW' : (totalSpan O.reads : ℝ) * h ^ 2 ≤ q * (Δ ^ 2 / 64) * (m : ℝ) ^ 3 := by
    have key : (totalSpan O.reads : ℝ) * h ^ 2 * h ^ 4 ≤ (q * (Δ ^ 2 / 64) * (m : ℝ) ^ 3) * h ^ 4 := by
      have e1 : (totalSpan O.reads : ℝ) * h ^ 2 * h ^ 4 = (totalSpan O.reads : ℝ) * h ^ 6 := by ring
      have e2 : (q * (Δ ^ 2 / 64) * (m : ℝ) ^ 3) * h ^ 4 = (q * h ^ 4) * (Δ ^ 2 / 64 * (m : ℝ) ^ 3) := by
        ring
      rw [e1, e2]
      have hc3 : c * ((m : ℝ) ^ 3) ^ 2 ≤ Δ ^ 4 / 204800 * ((m : ℝ) ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (by positivity)
      have hpos : 0 ≤ Δ ^ 2 / 64 * (m : ℝ) ^ 3 := by positivity
      have e3 := mul_le_mul_of_nonneg_right hqlow hpos
      nlinarith [hW, hc3, e3]
    exact le_of_mul_le_mul_right key hh4
  -- apply the oblivious bound
  have hmain := reread_oblivious hΔ hΔ1 m hm h hh hβ q (by omega) hqh O hW' hgap
  have hB : 0 ≤ Real.logb 2 (Fintype.card St) := by
    rcases Nat.eq_zero_or_pos (Fintype.card St) with h0 | h0
    · rw [h0]
      simp
    · exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr h0)
  have hqpos : (0 : ℝ) < q := by linarith
  have h1 : (q : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6) ≤
      ((O.reads.length : ℝ) + 3 * q) * Real.logb 2 (Fintype.card St) := by
    have := mul_le_mul_of_nonneg_left hmain hqpos.le
    calc (q : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6)
        ≤ q * (((O.reads.length : ℝ) / q + 3) * Real.logb 2 (Fintype.card St)) := this
      _ = ((O.reads.length : ℝ) + 3 * q) * Real.logb 2 (Fintype.card St) := by
        field_simp
  -- lower bound: `c m⁶ ≤ q R m³ h⁴`
  have h2 : c * ((m : ℝ) ^ 3) ^ 2 / h ^ 10 ≤ (q : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6) := by
    have hRn : 0 ≤ rereadC Δ * (m : ℝ) ^ 3 := mul_nonneg hR.le hn1.le
    have key2 : c * ((m : ℝ) ^ 3) ^ 2 ≤ (q : ℝ) * rereadC Δ * (m : ℝ) ^ 3 * h ^ 4 := by
      have e := mul_le_mul_of_nonneg_right hqlow hRn
      have e2 : c * ((m : ℝ) ^ 3) ^ 2 ≤ Δ ^ 2 * rereadC Δ / 3200 * ((m : ℝ) ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
      nlinarith [e, e2]
    have e3 : (q : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6)
        = (q : ℝ) * rereadC Δ * (m : ℝ) ^ 3 * h ^ 4 / h ^ 10 := by
      field_simp
    rw [e3]
    exact div_le_div_of_nonneg_right key2 (by positivity)
  -- upper bound on the extra term: `3 q ≤ m³ / h⁴`
  have h3 : 3 * (q : ℝ) ≤ (m : ℝ) ^ 3 / h ^ 4 := by
    rw [le_div_iff₀ hh4]
    have hD : Δ ^ 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := mul_le_of_le_one_left hn1.le hΔ2
    nlinarith [hqh, hD]
  have h4' : ((O.reads.length : ℝ) + 3 * q) * Real.logb 2 (Fintype.card St)
      ≤ ((O.reads.length : ℝ) + (m : ℝ) ^ 3 / h ^ 4) * Real.logb 2 (Fintype.card St) :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  calc c * ((m : ℝ) ^ 3) ^ 2 / h ^ 10
      ≤ (q : ℝ) * (rereadC Δ * (m : ℝ) ^ 3 / h ^ 6) := h2
    _ ≤ ((O.reads.length : ℝ) + 3 * q) * Real.logb 2 (Fintype.card St) := h1
    _ ≤ ((O.reads.length : ℝ) + (m : ℝ) ^ 3 / h ^ 4) * Real.logb 2 (Fintype.card St) := h4'

theorem reread_gap {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) (h : ℝ) (hh : 1 ≤ h)
    (hn : h ^ 4 ≤ freshC Δ * (m : ℝ) ^ 3) {St : Type*} [Fintype St] [DecidableEq St]
    (M : AMachine (CIdx m) St) (T w : ℕ) (hG : M.GapBounded T w)
    (hgap : Δ ≤ mixExpect (chirpMean m h) (M.acc T) - expect nullLaw (M.acc T)) :
    freshC Δ ^ 2 / 5 * (m : ℝ) ^ 3 / h ^ 10 ≤
      Real.logb 2 (Fintype.card St) + w * Real.logb 2 (4 * (m : ℝ) ^ 3 + 1) + Real.logb 2 ((T : ℝ) + 1) := by
  exact reread_gap_bound hΔ m h hh hn M T w hG hgap

end GwExponent.Algebra
