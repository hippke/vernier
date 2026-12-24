-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgProgDefs

/-!
# Spin columns, label bits and FFT length of the fixed-rate family (package `QgColumns`)

Statements (span `L ≥ 1` seconds):
* `bCount L ≤ 3 L²`, `kCount L ≤ 3 L³` (so `C = O(L^5)` spin columns: `fdot` resolution `1/L²`, `fddot` resolution
  `1/L³` over the box of the quantum-search notes, sect. 1);
* `bCount L ≤ 2^{bBits L}`, `2 kCount L ≤ 2^{kBits L}` and `2^{bBits L + kBits L} ≤ 72 L^5`;
* `8 N ≤ 2^{fftExp L} ≤ 16 N` with `N = nSamp L = 1480 L`;
* cross-check with the quantum-search notes, sect. 3: at `L = 1 yr` the column count `(⌈1500L²/τ⌉+1)(⌈7500L³/(8τ²)⌉+1)` is
  `38 916 714 503 984` (the table entry for `D = 135`).

Source: the quantum-search notes, sect. 1 ("0 ≤ b ≤ ⌈1500 L²/τ⌉, 0 ≤ k ≤ ⌈7500 L³/(8τ²)⌉ ... There are C = O(L^5) spin columns") and
sect. 3 (table); checked.

Proof plan.
1. `1500 L² / τ ≤ L²` (`Nat.div_le_self`-type: `1500 L² / τ ≤ 1500 L² / 1500` as `τ ≥ 1500`; `Nat.div_le_div_left`),
   and `2 ≤ 2 L²`; similarly for `kCount` with `8 τ² ≥ 7500`.
2. `Nat.le_pow_clog` (`x ≤ 2^{clog 2 x}`) and `Nat.pow_clog_lt`-type upper bound `2^{clog 2 x} < 2x` for `x ≥ 2`
   (from `Nat.clog` minimality: `Nat.pow_pred_clog_lt_self`); then `2^{bBits} < 2·3L²`, `2^{kBits} < 2·2·3L³`,
   product `≤ 72 L^5` (`pow_add`, `nlinarith`).
3. Same for `fftExp` with `x = 8N ≥ 2`.
4. The README value: `norm_num [yrSec, tauSec]` / `decide` on the explicit natural numbers.
-/

namespace GwPaper.Qg

/-- `τ ≥ 1500` (so that `1500 L² / τ ≤ L²`). -/
theorem qgc_tau_ge : 1500 ≤ tauSec := by
  unfold tauSec yrSec
  norm_num

/-- `8 τ² ≥ 7500` (so that `7500 L³ / (8 τ²) ≤ L³`). -/
theorem qgc_tau2_ge : 7500 ≤ 8 * tauSec ^ 2 := by
  have h := qgc_tau_ge
  have h2 : 1500 * 1500 ≤ tauSec * tauSec := Nat.mul_le_mul h h
  nlinarith

/-- `2^{clog 2 x} ≤ 2x` for `x ≥ 2`. -/
theorem qgc_pow_clog_le (x : ℕ) (hx : 2 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 x) with h | h
  · rw [h]
    omega
  · obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have h1 := Nat.pow_pred_clog_lt_self 2 (x := x) (by omega)
    rw [hc] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]
    omega

theorem bCount_le (L : ℕ) (hL : 1 ≤ L) : bCount L ≤ 3 * L ^ 2 := by
  unfold bCount
  have h1 : 1500 * L ^ 2 / tauSec ≤ L ^ 2 := by
    apply Nat.div_le_of_le_mul
    have h := Nat.mul_le_mul_right (L ^ 2) qgc_tau_ge
    linarith
  have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  omega

theorem kCount_le (L : ℕ) (hL : 1 ≤ L) : kCount L ≤ 3 * L ^ 3 := by
  unfold kCount
  have h1 : 7500 * L ^ 3 / (8 * tauSec ^ 2) ≤ L ^ 3 := by
    apply Nat.div_le_of_le_mul
    have h := Nat.mul_le_mul_right (L ^ 3) qgc_tau2_ge
    linarith
  have h2 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL
  omega

theorem bits_ge (L : ℕ) : bCount L ≤ 2 ^ bBits L ∧ 2 * kCount L ≤ 2 ^ kBits L := by
  unfold bBits kBits
  exact ⟨Nat.le_pow_clog (by norm_num) _, Nat.le_pow_clog (by norm_num) _⟩

theorem bits_le (L : ℕ) (hL : 1 ≤ L) : 2 ^ (bBits L + kBits L) ≤ 72 * L ^ 5 := by
  have hb2 : 2 ≤ bCount L := by unfold bCount; exact Nat.le_add_left _ _
  have hk2 : 2 ≤ kCount L := by unfold kCount; exact Nat.le_add_left _ _
  have hb : 2 ^ bBits L ≤ 6 * L ^ 2 := by
    have h1 := qgc_pow_clog_le (bCount L) hb2
    have h2 := bCount_le L hL
    unfold bBits
    omega
  have hk : 2 ^ kBits L ≤ 12 * L ^ 3 := by
    have h1 := qgc_pow_clog_le (2 * kCount L) (by omega)
    have h2 := kCount_le L hL
    unfold kBits
    omega
  rw [pow_add]
  have h := Nat.mul_le_mul hb hk
  have e : 6 * L ^ 2 * (12 * L ^ 3) = 72 * L ^ 5 := by ring
  rw [e] at h
  exact h

theorem fftExp_bounds (L : ℕ) (hL : 1 ≤ L) : 8 * nSamp L ≤ 2 ^ fftExp L ∧ 2 ^ fftExp L ≤ 16 * nSamp L := by
  have hN : 2 ≤ 8 * nSamp L := by unfold nSamp; omega
  unfold fftExp
  exact ⟨Nat.le_pow_clog (by norm_num) _, by have := qgc_pow_clog_le (8 * nSamp L) hN; omega⟩

theorem readme_columns_D135 :
    ((1500 * yrSec ^ 2 + tauSec - 1) / tauSec + 1) *
      ((7500 * yrSec ^ 3 + 8 * tauSec ^ 2 - 1) / (8 * tauSec ^ 2) + 1) = 38916714503984 := by
  unfold tauSec yrSec
  norm_num

end GwPaper.Qg
