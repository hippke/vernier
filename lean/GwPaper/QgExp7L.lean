-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgColumns

/-!
# Gate count of the fixed-rate search as a function of the span (package `QgExp7L`)

Statements. For span `L ≥ 1` (seconds), word width `p ≥ 1`, polynomial degree `d`:
* `colOps N m d ≤ 2·10⁷ · L · (d + log₂ L + 1)` for `N = nSamp L`, `m = fftExp L`;
* `fixedRateGates L p d ≤ 10¹² · p² · (d + log₂ L + 1) · L³ · √L`  (i.e. `Õ(L^{7/2})`).
The constant has a margin of about 100 over the largest ratio found numerically (`0.0073`,
spans `1 … 10^{10}` s).

Source: the quantum-search notes, sect. 2 ("the full work is Õ(N √C) = Õ(L^{7/2}), including data reads, uncomputation and the final
verification").

Proof plan.
1. `fftExp_bounds`: `2^m ≤ 16 N = 23680 L`, and `m ≤ log₂(23680 L) + 1 ≤ log₂ L + 16` (`Nat.clog` vs `Real.logb`:
   `2^m ≤ 23680 L` gives `m ≤ logb 2 (23680 L)` via `Real.logb_le_logb`, `Real.logb_pow`/`Real.logb_self_eq_one`,
   `Real.logb_mul`; `logb 2 23680 < 15`).
2. `colOps N m d ≤ N(27 + 8d) + 2^m (15 + 14 m) + 13` (drop the nat subtraction: `Nat.sub_le`), then insert 1
   (`push_cast`, `nlinarith`).
3. `n = bBits L + kBits L` with `2^n ≤ 72 L^5` (`bits_le`): `Kmax = max 1 ⌈√(2^n)⌉₊ ≤ √72 L^{5/2} + 1 ≤ 10 L² √L`
   (`Nat.ceil_lt_add_one`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `L^5 = (L²)² L`); `n ≤ log₂ 72 + 5 log₂ L ≤ 7 + 5 log₂ L`.
4. `searchGates 26 n G Kmax = 26 (2 + n + (Kmax - 1)(2G + 6n + 4) + G)` with `G = 16 p² colOps`; bound term by term
   (`nlinarith`/`gcongr`), using `1 ≤ L`, `1 ≤ p`, `0 ≤ log₂ L`.
-/

namespace GwPaper.Qg

theorem qge7l_log_helper (k a e : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (h : (2 : ℝ) ^ k ≤ 2 ^ a * L ^ e) : (k : ℝ) ≤ a + e * Real.logb 2 L := by
  have hL0 : 0 < L := by linarith
  have hpos : (0 : ℝ) < 2 ^ a * L ^ e := by positivity
  have h1 : (k : ℝ) ≤ Real.logb 2 (2 ^ a * L ^ e) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    rw [Real.rpow_natCast]
    exact h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h1
  simpa using h1

theorem qge7l_fft (L : ℕ) (hL : 1 ≤ L) :
    ((2 : ℝ) ^ fftExp L ≤ 23680 * L) ∧ ((fftExp L : ℝ) ≤ 15 + Real.logb 2 L) := by
  have hb := (fftExp_bounds L hL).2
  unfold nSamp at hb
  have hb' : (2 : ℝ) ^ fftExp L ≤ 23680 * (L : ℝ) := by
    have : ((2 ^ fftExp L : ℕ) : ℝ) ≤ ((16 * (1480 * L) : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  refine ⟨hb', ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have := qge7l_log_helper (fftExp L) 15 1 L hL1 (by norm_num; linarith)
  simpa using this

theorem qge7l_aux (L : ℝ) (hL : 1 ≤ L) :
    (1 : ℝ) ≤ L ^ 3 * Real.sqrt L ∧ L ≤ L ^ 3 * Real.sqrt L := by
  have h1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL
  have h3 : L ≤ L ^ 3 := by
    calc L = L * 1 * 1 := by ring
      _ ≤ L * L * L := by gcongr
      _ = L ^ 3 := by ring
  have h4 : L ^ 3 * 1 ≤ L ^ 3 * Real.sqrt L := by gcongr
  constructor
  · have : 1 ≤ L ^ 3 := one_le_pow₀ hL
    linarith
  · linarith

theorem colOps_le (L d : ℕ) (hL : 1 ≤ L) :
    (colOps (nSamp L) (fftExp L) d : ℝ) ≤ 2e7 * L * (d + Real.logb 2 L + 1) := by
  obtain ⟨h2, hm⟩ := qge7l_fft L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hN : (nSamp L : ℝ) = 1480 * L := by unfold nSamp; push_cast; ring
  have hle : 2 ^ fftExp L ≥ nSamp L := by
    have := (fftExp_bounds L hL).1
    omega
  have hc : (colOps (nSamp L) (fftExp L) d : ℝ) ≤
      (nSamp L : ℝ) * (27 + 8 * d) + 2 ^ fftExp L * (15 + 14 * (fftExp L : ℝ)) + 13 := by
    unfold colOps
    push_cast [Nat.cast_sub hle]
    nlinarith [(Nat.cast_nonneg (α := ℝ) (nSamp L))]
  rw [hN] at hc
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2' : (2 : ℝ) ^ fftExp L * (15 + 14 * (fftExp L : ℝ)) ≤ 23680 * L * (15 + 14 * (15 + Real.logb 2 L)) := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by positivity)
  nlinarith

theorem qge7l_sq (L n : ℕ) (hL1 : (1:ℝ) ≤ L) (h1 : (2 : ℝ) ^ n ≤ 72 * (L : ℝ) ^ 5) :
    Real.sqrt ((2 : ℝ) ^ n) ≤ 9 * (L ^ 2 * Real.sqrt L) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (9 * ((L : ℝ) ^ 2 * Real.sqrt L)) ^ 2 = 81 * (L : ℝ) ^ 5 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ L by positivity)
    calc (9 * ((L : ℝ) ^ 2 * Real.sqrt L)) ^ 2
        = 81 * (L : ℝ) ^ 4 * (Real.sqrt L) ^ 2 := by ring
      _ = 81 * (L : ℝ) ^ 5 := by rw [this]; ring
  rw [e]
  have h5 : (0 : ℝ) ≤ (L : ℝ) ^ 5 := by positivity
  linarith
set_option maxHeartbeats 4000000 in
theorem qge7l_core (L p d n C : ℕ) (hL : 1 ≤ L) (hp : 1 ≤ p) (hbits : 2 ^ n ≤ 72 * L ^ 5)
    (hC : (C : ℝ) ≤ 2e7 * L * (d + Real.logb 2 L + 1)) :
    (searchGates 26 n (16 * p ^ 2 * C) (max 1 ⌈Real.sqrt (2 ^ n)⌉₊) : ℝ) ≤ 1e12 * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 3 * Real.sqrt L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set ℓ := Real.logb 2 L with hℓ
  set S : ℝ := d + ℓ + 1 with hS
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hCr : (C : ℝ) ≤ 2e7 * L * S := hC
  -- n bound
  have hn : ((n : ℕ) : ℝ) ≤ 7 + 5 * ℓ := by
    have h := qge7l_log_helper n 7 5 L hL1 (by
      have : ((2 ^ n : ℕ) : ℝ) ≤ ((72 * L ^ 5 : ℕ) : ℝ) := by exact_mod_cast hbits
      push_cast at this
      have h5 : (0 : ℝ) ≤ (L : ℝ) ^ 5 := by positivity
      norm_num
      nlinarith)
    simpa using h
  have hnS : (n : ℝ) ≤ 7 * S := by rw [hS]; nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- sqrt bound
  have hsq1 : (1 : ℝ) ≤ L ^ 2 * Real.sqrt L := by
    have : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    nlinarith
  have hsqrt : ((max 1 ⌈Real.sqrt (2 ^ n)⌉₊ : ℕ) : ℝ) ≤ 10 * (L ^ 2 * Real.sqrt L) := by
    have h72 : Real.sqrt ((2 : ℝ) ^ n) ≤ 9 * (L ^ 2 * Real.sqrt L) := by
      have h1 : (2 : ℝ) ^ n ≤ 72 * (L : ℝ) ^ 5 := by
        have : ((2 ^ n : ℕ) : ℝ) ≤ ((72 * L ^ 5 : ℕ) : ℝ) := by exact_mod_cast hbits
        push_cast at this
        exact this
      exact qge7l_sq L n hL1 h1
    have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((2 : ℝ) ^ n))
    push_cast [Nat.cast_max]
    refine max_le (by linarith) ?_
    linarith
  -- assemble
  set K : ℕ := max 1 ⌈Real.sqrt (2 ^ n)⌉₊ with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKr : ((K - 1 : ℕ) : ℝ) ≤ 10 * (L ^ 2 * Real.sqrt L) := by
    have : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    linarith
  have hG : ((16 * p ^ 2 * C : ℕ) : ℝ) ≤ 3.2e8 * p ^ 2 * L * S := by
    push_cast
    have hp2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 := by positivity
    nlinarith
  set G : ℕ := 16 * p ^ 2 * C with hGdef
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
  have hLS : (1 : ℝ) ≤ L * S := by nlinarith
  have hM : (0 : ℝ) ≤ L ^ 2 * Real.sqrt L := by positivity
  have hT : ((2 * G + 6 * n + 4 : ℕ) : ℝ) ≤ 6.5e8 * p ^ 2 * L * S := by
    push_cast
    nlinarith
  have hT' : 2 * (G : ℝ) + 6 * n + 4 ≤ 6.5e8 * p ^ 2 * L * S := by
    have := hT
    push_cast at this
    exact this
  have hT0 : (0 : ℝ) ≤ 2 * (G : ℝ) + 6 * n + 4 := by positivity
  obtain ⟨hbig, hLb⟩ := qge7l_aux L hL1
  set Lb : ℝ := L ^ 3 * Real.sqrt L with hLbdef
  set Y : ℝ := (p : ℝ) ^ 2 * S with hY
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hp2 hS1
  have hSY : S ≤ Y := le_mul_of_one_le_left (by linarith) hp2
  have hprod : ((K - 1 : ℕ) : ℝ) * (2 * (G : ℝ) + 6 * n + 4) ≤ 6.5e9 * (Y * Lb) := by
    calc ((K - 1 : ℕ) : ℝ) * (2 * (G : ℝ) + 6 * n + 4)
        ≤ (10 * (L ^ 2 * Real.sqrt L)) * (6.5e8 * p ^ 2 * L * S) :=
          mul_le_mul hKr hT' hT0 (by positivity)
      _ = 6.5e9 * (Y * Lb) := by rw [hY, hLbdef]; ring
  have hrest : (2 : ℝ) + n + G ≤ 3.3e8 * (Y * Lb) := by
    have hG' : (G : ℝ) ≤ 3.2e8 * (Y * L) := by
      have : (G : ℝ) ≤ 3.2e8 * p ^ 2 * L * S := by exact_mod_cast hG
      calc (G : ℝ) ≤ 3.2e8 * p ^ 2 * L * S := this
        _ = 3.2e8 * (Y * L) := by rw [hY]; ring
    have h1 := mul_le_mul_of_nonneg_left hLb (show 0 ≤ Y by linarith)
    have h2 := mul_le_mul_of_nonneg_left hbig (show 0 ≤ Y by linarith)
    nlinarith
  unfold searchGates trialGates iterGates
  push_cast
  have e : 1e12 * (p : ℝ) ^ 2 * S * L ^ 3 * Real.sqrt L = 1e12 * (Y * Lb) := by
    rw [hY, hLbdef]; ring
  rw [e]
  have hGc : (G : ℝ) = 16 * (p : ℝ) ^ 2 * C := by rw [hGdef]; push_cast; ring
  rw [hGc] at hprod hrest ⊢
  linarith

theorem fixedRateGates_le (L p d : ℕ) (hL : 1 ≤ L) (hp : 1 ≤ p) :
    (fixedRateGates L p d : ℝ) ≤ 1e12 * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 3 * Real.sqrt L := by
  unfold fixedRateGates
  exact qge7l_core L p d _ _ hL hp (bits_le L hL) (colOps_le L d hL)

end GwPaper.Qg
