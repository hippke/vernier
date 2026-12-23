-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# Centred chirp window: sample times are a rescaled native grid (package `ProdWinTime`)

For `1 ≤ mA ≤ m` with `m³ - mA³` even, the `mA³` central samples of the `m³`-grid are `t = ρ y` with `y` on the
native `mA³`-grid and `ρ = mA³/m³`:
  `ctime m (winOff + l') = ρ · ctime mA l'`  (FACTORS Lemma 1.1 (b) proof, first line).
Hence `chirpVec m l d = ρ^{d+1} chirpVec mA l' d`. Also: the window has `mA³` samples, and every chirp phase
coordinate is at most `1/32` in absolute value (so 8-fold signed sums are at most `1/4`).
Checked numerically (`prod_numerics/test_wincover.py`, identity error ≤ 6e-17).

Proof plan.
1. `winOff_add_le`: `winOff ≤ (m³ - mA³)` (`Nat.div_le_self`) and `mA³ ≤ m³` (`Nat.pow_le_pow_left`); omega-style
   (`Nat.add_sub_cancel'`). `card_winL`: `WinL ≃ Fin (mA³)` by `l ↦ l - winOff` (inverse `l' ↦ l' + winOff`,
   bound from step 1); `Fintype.card_congr`, `Fintype.card_fin`.
2. `win_chirpVec`: the same equivalence `e`. With `2 ∣ m³ - mA³`, `(winOff : ℝ) = (m³ - mA³)/2` (`Nat.cast_div`,
   `Nat.cast_sub`). Then `((l' + off) + 1/2)/m³ - 1/2 = (mA³/m³)((l' + 1/2)/mA³ - 1/2)` (`field_simp`, `ring`);
   raise to the power `d + 1` (`mul_pow`) and divide by `16`.
3. `chirpVec_abs_le`: `|ctime m l| ≤ 1/2` (`0 ≤ l + 1/2 ≤ m³`, `div_le_one`), so `|ctime^{d+1}| ≤ (1/2)^{d+1} ≤ 1/2`
   (`abs_pow`, `pow_le_pow_left₀`, `pow_le_of_le_one`); divide by `16`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The window fits in the `m³`-grid: its right end `winOff + mA³` is at most `m³`. -/
theorem winOff_add_le {m mA : ℕ} (hmA : mA ≤ m) : winOff m mA + mA ^ 3 ≤ m ^ 3 := by
  have h1 : winOff m mA ≤ m ^ 3 - mA ^ 3 := Nat.div_le_self _ _
  have h2 : mA ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hmA 3
  omega

/-- Reindexing of the window: `l ↦ l - winOff` is a bijection `WinL m mA ≃ Fin (mA³)`. -/
private def winEquiv {m mA : ℕ} (hmA : mA ≤ m) : WinL m mA ≃ Fin (mA ^ 3) where
  toFun l := ⟨(l : ℕ) - winOff m mA, by have := l.2.2; omega⟩
  invFun l' := ⟨⟨(l' : ℕ) + winOff m mA, by have := winOff_add_le hmA; have := l'.isLt; omega⟩,
    by simp only [Nat.le_add_left, true_and]; have := l'.isLt; omega⟩
  left_inv l := by
    have := l.2.1
    apply Subtype.ext
    apply Fin.ext
    simp only
    omega
  right_inv l' := by
    apply Fin.ext
    simp only
    omega

theorem card_winL {m mA : ℕ} (hmA : mA ≤ m) : Fintype.card (WinL m mA) = mA ^ 3 := by
  rw [Fintype.card_congr (winEquiv hmA), Fintype.card_fin]

/-- The window has the same chirp phases as the native `mA³`-grid, rescaled by `ρ = mA³/m³`. -/
theorem win_chirpVec {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (hpar : 2 ∣ m ^ 3 - mA ^ 3) :
    ∃ e : WinL m mA ≃ Fin (mA ^ 3), ∀ (l : WinL m mA) (d : Fin 3),
      chirpVec m l.1 d = ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ ((d : ℕ) + 1) * chirpVec mA (e l) d := by
  refine ⟨winEquiv hmA, fun l d => ?_⟩
  have hle : mA ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hmA 3
  have hoff : (winOff m mA : ℝ) = ((m : ℝ) ^ 3 - (mA : ℝ) ^ 3) / 2 := by
    unfold winOff
    rw [Nat.cast_div hpar (by norm_num), Nat.cast_sub hle]
    norm_num
  have hl : ((l : ℕ) : ℝ) = (winOff m mA : ℝ) + (((winEquiv hmA) l : ℕ) : ℝ) := by
    have h := l.2.1
    have hval : ((winEquiv hmA) l : ℕ) = (l : ℕ) - winOff m mA := rfl
    have h' : winOff m mA + ((winEquiv hmA) l : ℕ) = (l : ℕ) := by
      rw [hval]
      omega
    have h'' := congrArg (fun n : ℕ => (n : ℝ)) h'
    simp only [Nat.cast_add] at h''
    linarith
  have hM : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < (m : ℝ) := by
      have : (1 : ℝ) ≤ (mA : ℝ) := by exact_mod_cast hmA1
      have : (mA : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA
      linarith
    exact pow_pos this 3
  have hN : (0 : ℝ) < (mA : ℝ) ^ 3 := by
    have : (0 : ℝ) < (mA : ℝ) := by exact_mod_cast hmA1
    exact pow_pos this 3
  have hct : ctime m l.1 = ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) * ctime mA ((winEquiv hmA) l) := by
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h
      rw [h] at hM
      norm_num at hM
    have hmA0 : (mA : ℝ) ≠ 0 := by
      intro h
      rw [h] at hN
      norm_num at hN
    unfold ctime
    rw [hl, hoff]
    field_simp
    ring
  unfold chirpVec
  rw [hct, mul_pow, mul_div_assoc]

/-- Every chirp phase coordinate is at most `1/32` in absolute value: `|ctime| ≤ 1/2` and `|ctime|^{d+1} ≤ 1/2`. -/
theorem chirpVec_abs_le (m : ℕ) (hm : 1 ≤ m) (l : Fin (m ^ 3)) (d : Fin 3) : |chirpVec m l d| ≤ 1 / 32 := by
  have hM : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact pow_pos this 3
  have hl1 : (l : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have : (l : ℕ) + 1 ≤ m ^ 3 := l.isLt
    exact_mod_cast this
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have hfrac0 : 0 ≤ ((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 :=
    div_nonneg (by linarith) hM.le
  have hfrac1 : ((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 ≤ 1 :=
    (div_le_one hM).2 (by linarith)
  have hc : |ctime m l| ≤ 1 / 2 := by
    unfold ctime
    rw [abs_le]
    constructor <;> linarith
  have hpow : |ctime m l ^ ((d : ℕ) + 1)| ≤ 1 / 2 := by
    rw [abs_pow]
    exact le_trans (pow_le_of_le_one (abs_nonneg _) (le_trans hc (by norm_num)) (by omega)) hc
  unfold chirpVec
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have : |ctime m l ^ ((d : ℕ) + 1)| / 16 ≤ (1 / 2) / 16 :=
    div_le_div_of_nonneg_right hpow (by norm_num)
  linarith

end GwExponent.Algebra
