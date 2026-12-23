-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlTapeBudget

/-!
# One-tape machines on the Boolean chirp: `(S + 1) E₀W ≥ c n²/(D h¹⁰)` (package `YlTapeChirp`)

Source: LOCALITY.md sect. 1, boxed bound `(S+1) E₀W = Ω_Δ(n²/h¹⁰)`.

Statements (`n = m³`, `ylTapeC Δ = Δ³ rereadC(Δ/3)/345600`).
* `yl_tape_chirp` (explicit): `0 < Δ ≤ 1`, `m ≥ 1`, `h ≥ 1`, `D ≥ 1`, `D h⁴ ≤ Δ² n/14400`, `h⁶ ≤ rereadC(Δ/3) n/4`;
  every halting one-tape machine with at most `D` signs per cell and gap `≥ Δ`:
  `ylTapeC Δ · n²/(D h¹⁰) ≤ (log₂|St| + 1) E₀ W`.
* `yl_tape_chirp_exists`: the same with one constant: `∃ c > 0` such that `D h⁶ ≤ c n` implies
  `c n²/(D h¹⁰) ≤ (log₂|St| + 1) E₀ W`.

Proof plan for `yl_tape_chirp`. Put `E = E₀W ≥ 0` (`expect` of a nonnegative function under `nullLaw ≥ 0`),
`X = Δ² n/(14400 D h⁴) ≥ 1`, `q = ⌊X⌋₊ ≥ 1` (`Nat.one_le_floor_iff`), `q ≥ X/2` (`Nat.lt_floor_add_one`, `X ≥ 1`),
`D q h⁴ ≤ D X h⁴ = (Δ/3)² n/1600` (`Nat.floor_le`), `h² ≤ h⁴ ≤ D h⁴ ≤ Δ² n/14400 ≤ (Δ/3)² n/128` (so `hβ`).
Budget `C = ⌊3E/(Δ q)⌋₊`: `E ≤ (Δ/3) q (C+1)` (`Nat.lt_floor_add_one`) and `C ≤ 3E/(Δq)` (`Nat.floor_le`).
`yl_tape_budget` gives `R ≤ C L + log₂ 3` with `R = rereadC(Δ/3) n/h⁶ ≥ 4` (from `hh6`) and
`L = log₂(2|St|+1) ≥ 0`; `log₂ 3 ≤ 2` (`Real.logb_le_logb_of_le`, `3 ≤ 2²`, `Real.logb_self_rpow`) so
`R/2 ≤ C L ≤ 3 E L/(Δ q)`, i.e. `Δ q R ≤ 6 E L`. Then `L ≤ 2 (log₂|St| + 1)` (`2|St| + 1 ≤ 4|St|`, `|St| ≥ 1` from
`M.q0`; `Real.logb_mul`, `Real.logb_self_eq_one`; `Real.logb_nonneg`). Hence
`E (log₂|St|+1) ≥ Δ q R/12 ≥ Δ X R/24 = Δ³ rereadC(Δ/3) n²/(345600 D h¹⁰)`; `field_simp`, `nlinarith`.
For `yl_tape_chirp_exists`: `c = min (Δ²/14400) (min (rereadC(Δ/3)/4) (ylTapeC Δ))`, positive
(`rereadC` of a positive argument is positive: unfold, `positivity`); `D h⁶ ≤ c n` gives `D h⁴ ≤ D h⁶ ≤ c n`
(`h ≥ 1`) and `h⁶ ≤ D h⁶` (`D ≥ 1`); apply `yl_tape_chirp` and `c ≤ ylTapeC Δ` (`div_le_div_of_nonneg_right`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Real-number core of `yl_tape_chirp`: from the budget inequality to the final bound. -/
private lemma yl_chirp_core {Δ n h E S Dr rc : ℝ} (hΔ : 0 < Δ) (hn : 0 < n) (hh : 1 ≤ h) (hD : 1 ≤ Dr)
    (hrc : 0 < rc) (hE : 0 ≤ E) (X q C L : ℝ)
    (hX : X = Δ ^ 2 * n / (14400 * Dr * h ^ 4)) (hq1 : 1 ≤ q) (hqX : X < 2 * q)
    (hCq : C * (Δ * q) ≤ 3 * E) (hL0 : 0 ≤ L) (hL : L ≤ 2 * (S + 1))
    (hh6 : h ^ 6 ≤ rc / 4 * n)
    (hbud : rc * n / h ^ 6 ≤ C * L + 2) :
    Δ ^ 3 * rc * n ^ 2 / (345600 * (Dr * h ^ 10)) ≤ (S + 1) * E := by
  have hh0 : 0 < h := by linarith
  have hh6p : 0 < h ^ 6 := by positivity
  have hR4 : 4 ≤ rc * n / h ^ 6 := by
    rw [le_div_iff₀ hh6p]; nlinarith
  set R := rc * n / h ^ 6 with hR
  have hCL : R / 2 ≤ C * L := by linarith
  have hqpos : 0 < Δ * q := by positivity
  -- Δ q R ≤ 6 E L
  have h1 : Δ * q * R ≤ 6 * E * L := by
    have : C * L * (Δ * q) ≤ 3 * E * L := by
      calc C * L * (Δ * q) = (C * (Δ * q)) * L := by ring
        _ ≤ 3 * E * L := mul_le_mul_of_nonneg_right hCq hL0
    nlinarith
  have h2 : Δ * q * R ≤ 12 * E * (S + 1) := by nlinarith [mul_le_mul_of_nonneg_left hL hE]
  have hDh : 0 < 14400 * Dr * h ^ 4 := by positivity
  have h3 : Δ * X * R ≤ 24 * E * (S + 1) := by
    have : Δ * X * R ≤ Δ * (2 * q) * R := by
      have : 0 ≤ Δ * R := by positivity
      nlinarith
    nlinarith
  have h4 : Δ * X * R = Δ ^ 3 * rc * n ^ 2 / (14400 * (Dr * h ^ 10)) := by
    rw [hX, hR]; field_simp
  have hDp : 0 < Dr * h ^ 10 := by positivity
  rw [h4] at h3
  rw [div_le_iff₀ (by positivity)] at h3 ⊢
  nlinarith

theorem yl_tape_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (D : ℕ) (hD1 : 1 ≤ D) (hDh : (D : ℝ) * h ^ 4 ≤ Δ ^ 2 / 14400 * (m : ℝ) ^ 3)
    (hh6 : h ^ 6 ≤ rereadC (Δ / 3) / 4 * (m : ℝ) ^ 3)
    {St Γ : Type*} [Fintype St] [DecidableEq St] (M : YlTape (CIdx m) St Γ) (hM : M.Halts)
    (hD : M.DensityLe D) (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) :
    ylTapeC Δ * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
      (Real.logb 2 (Fintype.card St) + 1) * expect nullLaw (fun x => (M.haltTime x : ℝ)) := by
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hh0 : 0 < h := by linarith
  have hrc : 0 < rereadC (Δ / 3) := by
    unfold rereadC
    have : 0 < Δ / 3 := by positivity
    have : 0 < min ((Δ / 3) ^ 2 / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
    positivity
  set E := expect nullLaw (fun x => (M.haltTime x : ℝ)) with hEdef
  have hE : 0 ≤ E := by
    refine Finset.sum_nonneg (fun x _ => ?_)
    exact mul_nonneg (nullLaw_isProb.1 x) (Nat.cast_nonneg _)
  have hcard : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 ⟨M.q0⟩
  have hcardr : (1 : ℝ) ≤ Fintype.card St := by exact_mod_cast hcard
  set S := Real.logb 2 (Fintype.card St) with hSdef
  have hS : 0 ≤ S := Real.logb_nonneg (by norm_num) hcardr
  set L := Real.logb 2 (2 * Fintype.card St + 1) with hLdef
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hL : L ≤ 2 * (S + 1) := by
    have h4 : Real.logb 2 (4 * (Fintype.card St : ℝ)) = 2 + S := by
      rw [Real.logb_mul (by norm_num) (by positivity), hSdef]
      congr 1
      have : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    have : L ≤ Real.logb 2 (4 * (Fintype.card St : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    linarith
  have hlog3 : Real.logb 2 3 ≤ 2 := by
    have : Real.logb 2 3 ≤ Real.logb 2 4 :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  -- the interval length `q`
  set X : ℝ := Δ ^ 2 * (m : ℝ) ^ 3 / (14400 * D * h ^ 4) with hX
  have hDh4 : (0 : ℝ) < 14400 * D * h ^ 4 := by positivity
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hDh4]; nlinarith
  set q := ⌊X⌋₊ with hqdef
  have hq : 1 ≤ q := (Nat.one_le_floor_iff X).2 hX1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqX : X < 2 * q := by
    have := Nat.lt_floor_add_one X
    rw [← hqdef] at this; linarith
  have hqle : (q : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hqh : ((D * q : ℕ) : ℝ) * h ^ 4 ≤ (Δ / 3) ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    push_cast
    have hh4 : 0 < h ^ 4 := by positivity
    have : (D : ℝ) * q * h ^ 4 ≤ D * X * h ^ 4 := by
      have : (D : ℝ) * h ^ 4 * q ≤ D * h ^ 4 * X := mul_le_mul_of_nonneg_left hqle (by positivity)
      nlinarith
    have hXe : (D : ℝ) * X * h ^ 4 = Δ ^ 2 / 14400 * (m : ℝ) ^ 3 := by
      rw [hX]; field_simp
    have : (Δ / 3) ^ 2 / 1600 = Δ ^ 2 / 14400 := by ring
    nlinarith
  have hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ (Δ / 3) ^ 2 / 128 := by
    rw [div_le_iff₀ hn]
    have h24 : h ^ 2 ≤ h ^ 4 := by nlinarith [sq_nonneg h, sq_nonneg (h ^ 2 - 1), sq_nonneg (h - 1)]
    have h5 : h ^ 4 ≤ (D : ℝ) * h ^ 4 := by nlinarith [pow_pos hh0 4]
    have : (Δ / 3) ^ 2 / 128 * (m : ℝ) ^ 3 = Δ ^ 2 / 1152 * (m : ℝ) ^ 3 := by ring
    rw [this]
    nlinarith [mul_pos (pow_pos hΔ 2) hn]
  -- the budget `C`
  have hqΔ : 0 < Δ * q := by positivity
  set C := ⌊3 * E / (Δ * q)⌋₊ with hCdef
  have hC : E ≤ Δ / 3 * q * ((C : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (3 * E / (Δ * q))
    rw [← hCdef, div_lt_iff₀ hqΔ] at this
    nlinarith
  have hCle : (C : ℝ) ≤ 3 * E / (Δ * q) := Nat.floor_le (by positivity)
  have hCq : (C : ℝ) * (Δ * q) ≤ 3 * E := by rwa [le_div_iff₀ hqΔ] at hCle
  have hbud := yl_tape_budget hΔ hΔ1 m hm h hh hβ M hM D hD q hq hqh C hC hgap
  have hbud' : rereadC (Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤ C * L + 2 := by linarith
  have := yl_chirp_core hΔ hn hh hDr hrc hE X q C L hX hq1 hqX hCq hL0 hL hh6 hbud'
  unfold ylTapeC
  calc _ = Δ ^ 3 * rereadC (Δ / 3) * ((m : ℝ) ^ 3) ^ 2 / (345600 * (D * h ^ 10)) := by
        field_simp
    _ ≤ _ := this

theorem yl_tape_chirp_exists {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (h : ℝ) (D : ℕ), 1 ≤ m → 1 ≤ h → 1 ≤ D → (D : ℝ) * h ^ 6 ≤ c * (m : ℝ) ^ 3 →
      ∀ {St Γ : Type} [Fintype St] [DecidableEq St] (M : YlTape (CIdx m) St Γ), M.Halts → M.DensityLe D →
        Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc →
          c * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) ≤
            (Real.logb 2 (Fintype.card St) + 1) * expect nullLaw (fun x => (M.haltTime x : ℝ)) := by
  have hrc : 0 < rereadC (Δ / 3) := by
    unfold rereadC
    have : 0 < Δ / 3 := by positivity
    have : 0 < min ((Δ / 3) ^ 2 / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
    positivity
  have hC : 0 < ylTapeC Δ := by unfold ylTapeC; positivity
  refine ⟨min (Δ ^ 2 / 14400) (min (rereadC (Δ / 3) / 4) (ylTapeC Δ)), ?_, ?_⟩
  · exact lt_min (by positivity) (lt_min (by positivity) hC)
  intro m h D hm hh hD hDh St Γ _ _ M hM hMD hgap
  set c := min (Δ ^ 2 / 14400) (min (rereadC (Δ / 3) / 4) (ylTapeC Δ)) with hc
  have hc1 : c ≤ Δ ^ 2 / 14400 := min_le_left _ _
  have hc2 : c ≤ rereadC (Δ / 3) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ ylTapeC Δ := (min_le_right _ _).trans (min_le_right _ _)
  have hn : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h46 : h ^ 4 ≤ h ^ 6 := pow_le_pow_right₀ hh (by norm_num)
  have hh4 : 0 < h ^ 4 := by positivity
  have hA : (D : ℝ) * h ^ 4 ≤ Δ ^ 2 / 14400 * (m : ℝ) ^ 3 :=
    calc (D : ℝ) * h ^ 4 ≤ D * h ^ 6 := mul_le_mul_of_nonneg_left h46 (by positivity)
      _ ≤ c * (m : ℝ) ^ 3 := hDh
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 hn
  have hB : h ^ 6 ≤ rereadC (Δ / 3) / 4 * (m : ℝ) ^ 3 :=
    calc h ^ 6 ≤ D * h ^ 6 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < h) 6]
      _ ≤ c * (m : ℝ) ^ 3 := hDh
      _ ≤ _ := mul_le_mul_of_nonneg_right hc2 hn
  have := yl_tape_chirp hΔ hΔ1 m hm h hh D hD hA hB M hM hMD hgap
  refine le_trans ?_ this
  have : 0 ≤ ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) := by positivity
  calc c * ((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10) = c * (((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)) := by ring
    _ ≤ ylTapeC Δ * (((m : ℝ) ^ 3) ^ 2 / ((D : ℝ) * h ^ 10)) := mul_le_mul_of_nonneg_right hc3 this
    _ = _ := by ring

end GwExponent.Algebra
