-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgProgDefs

/-!
# Gate count of the growing-span search as a function of the span (package `QgExp9L`)

Statement. For all positive family constants `ch, cb, cr, cn` there is `K₀` such that for all `L ≥ 1`, `p ≥ 1`, `d`,
`H` blocks (`1 ≤ H ≤ ch L`), block length `Bs ≤ cb L²` (so `N = H Bs = O(L³)` samples: sampling rate `∝ L²`),
`Rr ≤ cr L²` residual spin pairs, FFT length `2^m ≤ 256 H`, and `n` coarse-label bits with `2^n ≤ cn L³`:
`growGates n H Bs Rr m d p ≤ K₀ · p² · (d + log₂ L + 1) · L⁴ · √L`  (i.e. `Õ(L^{9/2})`).

Source: the quantum-search notes, sect. 4 ("Õ(√(L³) [L³ + L² H]) = Õ(L^{9/2})"); the constants `ch, cb, cr, cn` encode the fixed
physical ranges, the block duration `h`, the spacing `δ` and the oversampling 128, which README leaves symbolic.

Proof plan.
1. `growOps ≤ H Bs (27 + 8d) + 4 H Bs + 13 + Rr (20 H + 2^m (15 + 14 m) + 2)` (`Nat.sub_le`); with the hypotheses
   `≤ C₁ L³ (d + m + 1)` and `m ≤ log₂(256 ch L) ≤ C₂ + log₂ L` (`Real.logb_le_logb`, `Real.logb_mul`).
2. `Kmax ≤ √(cn) L √L + 1`, `n ≤ log₂ (cn L³)`; `searchGates` term by term as in `QgExp7L` (`nlinarith`, `gcongr`).
3. Choose `K₀` explicitly from `ch, cb, cr, cn` (products and `max … 1`).
-/

namespace GwPaper.Qg

private lemma qgx9l_nat_le_logb (k : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) (h : (2 : ℝ) ^ k ≤ c * x) :
    (k : ℝ) ≤ Real.logb 2 c + Real.logb 2 x := by
  rw [← Real.logb_mul hc.ne' hx.ne']
  rw [Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hc hx), Real.rpow_natCast]
  exact h

private lemma qgx9l_growOps_le (H Bs Rr m d : ℕ) :
    (growOps H Bs Rr m d : ℝ) ≤ 13 + H * Bs * (31 + 8 * d) +
      Rr * (20 * H + 15 * 2 ^ m + 14 * m * 2 ^ m + 2) := by
  have h : growOps H Bs Rr m d ≤ 2 + H * Bs * (27 + 8 * d) + 4 * (H * Bs) + 1 +
      Rr * (20 * H + 4 * 2 ^ m + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) + 10 := by
    unfold growOps
    have h1 : 4 * H * (Bs - 1) ≤ 4 * (H * Bs) := by
      have := Nat.sub_le Bs 1
      calc 4 * H * (Bs - 1) = 4 * (H * (Bs - 1)) := by ring
        _ ≤ 4 * (H * Bs) := by gcongr
    have h2 : 4 * (2 ^ m - H) ≤ 4 * 2 ^ m := by
      have := Nat.sub_le (2 ^ m) H
      omega
    have h3 : Rr * (20 * H + 4 * (2 ^ m - H) + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) ≤
        Rr * (20 * H + 4 * 2 ^ m + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) := by
      gcongr
    omega
  have h' : (growOps H Bs Rr m d : ℝ) ≤ ((2 + H * Bs * (27 + 8 * d) + 4 * (H * Bs) + 1 +
      Rr * (20 * H + 4 * 2 ^ m + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) + 10 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  refine h'.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 4000000 in
theorem growGates_le_L (ch cb cr cn : ℝ) (hch : 0 < ch) (hcb : 0 < cb) (hcr : 0 < cr) (hcn : 0 < cn) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ L p d H Bs Rr m n : ℕ, 1 ≤ L → 1 ≤ p → 1 ≤ H →
      (H : ℝ) ≤ ch * L → (Bs : ℝ) ≤ cb * L ^ 2 → (Rr : ℝ) ≤ cr * L ^ 2 → 2 ^ m ≤ 256 * H →
      (2 : ℝ) ^ n ≤ cn * L ^ 3 →
      (growGates n H Bs Rr m d p : ℝ) ≤ K₀ * p ^ 2 * (d + Real.logb 2 L + 1) * L ^ 4 * Real.sqrt L := by
  set a : ℝ := |Real.logb 2 (256 * ch)| with ha_def
  set Bn : ℝ := |Real.logb 2 cn| with hBn_def
  have ha0 : 0 ≤ a := abs_nonneg _
  have hBn0 : 0 ≤ Bn := abs_nonneg _
  set E : ℝ := 3860 * ch + 3584 * ch * (a + 1) + 2 with hE
  set C₁ : ℝ := 13 + 31 * ch * cb + cr * E with hC₁
  set C₂ : ℝ := 32 * C₁ + 6 * (Bn + 3) + 4 with hC₂
  have hE0 : 0 < E := by positivity
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hsc : 0 ≤ Real.sqrt cn := Real.sqrt_nonneg _
  refine ⟨26 * (1 + Real.sqrt cn) * C₂, by positivity, ?_⟩
  intro L p d H Bs Rr m n hL hp hH hHL hBs hRr hm hn
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL0 : (0 : ℝ) < L := by linarith
  set ℓ : ℝ := Real.logb 2 L with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.logb_nonneg (by norm_num) hLr
  set X : ℝ := d + ℓ + 1 with hX
  have hX1 : 1 ≤ X := by linarith
  -- bounds on m, 2^m, n
  have hMr : (2 : ℝ) ^ m ≤ 256 * H := by exact_mod_cast hm
  have hM : (2 : ℝ) ^ m ≤ 256 * ch * L := by
    calc (2 : ℝ) ^ m ≤ 256 * H := hMr
      _ ≤ 256 * (ch * L) := by gcongr
      _ = 256 * ch * L := by ring
  have hmlog : (m : ℝ) ≤ a + ℓ := by
    have := qgx9l_nat_le_logb m (256 * ch) L (by positivity) hL0 hM
    have h2 : Real.logb 2 (256 * ch) ≤ a := le_abs_self _
    linarith
  have hmX : (m : ℝ) ≤ (a + 1) * X := by
    have : a + ℓ ≤ (a + 1) * X := by
      rw [hX]; nlinarith [mul_nonneg ha0 hd0, mul_nonneg ha0 hℓ0]
    linarith
  have hnlog : (n : ℝ) ≤ Bn + 3 * ℓ := by
    have h3 : (2 : ℝ) ^ n ≤ cn * L ^ 3 := hn
    have := qgx9l_nat_le_logb n cn (L ^ 3) hcn (by positivity) h3
    rw [Real.logb_pow] at this
    have h2 : Real.logb 2 cn ≤ Bn := le_abs_self _
    push_cast at this
    linarith
  have hnX : (n : ℝ) ≤ (Bn + 3) * X := by
    have : Bn + 3 * ℓ ≤ (Bn + 3) * X := by
      rw [hX]; nlinarith [mul_nonneg hBn0 hd0, mul_nonneg hBn0 hℓ0]
    linarith
  -- operation count
  have hO : (growOps H Bs Rr m d : ℝ) ≤ C₁ * L ^ 3 * X := by
    refine (qgx9l_growOps_le H Bs Rr m d).trans ?_
    have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hLr
    have hLL : L ≤ (L : ℝ) ^ 3 := by nlinarith
    have hL2 : (L : ℝ) ^ 2 ≤ L ^ 3 := by nlinarith
    have hHB : (H : ℝ) * Bs ≤ ch * cb * L ^ 3 := by
      calc (H : ℝ) * Bs ≤ (ch * L) * (cb * L ^ 2) :=
            mul_le_mul hHL hBs (Nat.cast_nonneg _) (by positivity)
        _ = ch * cb * L ^ 3 := by ring
    have hd8 : (31 : ℝ) + 8 * d ≤ 31 * X := by rw [hX]; linarith
    have t1 : (H : ℝ) * Bs * (31 + 8 * d) ≤ 31 * ch * cb * L ^ 3 * X := by
      calc (H : ℝ) * Bs * (31 + 8 * d) ≤ (ch * cb * L ^ 3) * (31 * X) :=
            mul_le_mul hHB hd8 (by positivity) (by positivity)
        _ = 31 * ch * cb * L ^ 3 * X := by ring
    have hin : (20 * (H : ℝ) + 15 * 2 ^ m + 14 * m * 2 ^ m + 2) ≤ L * X * E := by
      have e1 : (20 * (H : ℝ)) ≤ 20 * ch * L := by linarith
      have e2 : (15 * (2 : ℝ) ^ m) ≤ 15 * (256 * ch * L) := by linarith
      have e3 : 14 * (m : ℝ) * 2 ^ m ≤ 14 * ((a + 1) * X) * (256 * ch * L) := by
        have : (m : ℝ) * 2 ^ m ≤ ((a + 1) * X) * (256 * ch * L) :=
          mul_le_mul hmX hM (by positivity) (by positivity)
        linarith
      have hLX : (1 : ℝ) ≤ L * X := one_le_mul_of_one_le_of_one_le hLr hX1
      have e4 : (2 : ℝ) ≤ 2 * (L * X) := by linarith
      have e5 : ch * L ≤ ch * L * X := by
        have := mul_le_mul_of_nonneg_left hX1 (mul_pos hch hL0).le
        linarith
      rw [hE]
      have e6 : (0 : ℝ) ≤ ch * L * X * a := by positivity
      linarith
    have t2 : (Rr : ℝ) * (20 * H + 15 * 2 ^ m + 14 * m * 2 ^ m + 2) ≤ C₁ * L ^ 3 * X - 13 - 31 * ch * cb * L ^ 3 * X := by
      calc (Rr : ℝ) * (20 * H + 15 * 2 ^ m + 14 * m * 2 ^ m + 2) ≤ (cr * L ^ 2) * (L * X * E) :=
            mul_le_mul hRr hin (by positivity) (by positivity)
        _ = cr * E * L ^ 3 * X := by ring
        _ ≤ C₁ * L ^ 3 * X - 13 - 31 * ch * cb * L ^ 3 * X := by
          rw [hC₁]
          have := mul_le_mul hL3 hX1 zero_le_one (by positivity)
          nlinarith [this]
    linarith
  -- the number of Grover iterations
  have hs2 : Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt cn * (L * Real.sqrt L) := by
    calc Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (cn * L ^ 3) := Real.sqrt_le_sqrt hn
      _ = Real.sqrt cn * (L * Real.sqrt L) := by
        have h3 : (L : ℝ) ^ 3 = L ^ 2 * L := by ring
        rw [Real.sqrt_mul hcn.le, h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL0.le]
  have hj : ((max 1 ⌈Real.sqrt ((2 : ℝ) ^ n)⌉₊ - 1 : ℕ) : ℝ) ≤ Real.sqrt cn * (L * Real.sqrt L) := by
    have hs0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_nonneg _
    have hc := Nat.ceil_lt_add_one hs0
    rcases le_total ⌈Real.sqrt ((2 : ℝ) ^ n)⌉₊ 1 with h | h
    · rw [max_eq_left h]
      simp only [Nat.sub_self, Nat.cast_zero]
      positivity
    · rw [max_eq_right h, Nat.cast_sub (by omega)]
      push_cast
      linarith
  have hLs : (1 : ℝ) ≤ L * Real.sqrt L := by
    have : (1 : ℝ) ≤ Real.sqrt L := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hLr
    exact one_le_mul_of_one_le_of_one_le hLr this
  unfold growGates searchGates trialGates iterGates
  generalize (max 1 ⌈Real.sqrt ((2 : ℝ) ^ n)⌉₊ - 1 : ℕ) = j at hj ⊢
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hG : (16 * p ^ 2 * growOps H Bs Rr m d : ℝ) ≤ 16 * C₁ * p ^ 2 * L ^ 3 * X := by
    have := mul_le_mul_of_nonneg_left hO (by positivity : (0 : ℝ) ≤ 16 * p ^ 2)
    linarith [this]
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hLr
  have hP : (1 : ℝ) ≤ p ^ 2 * L ^ 3 * X := by
    have h1 : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ hpr
    have := one_le_mul_of_one_le_of_one_le h1 hL3
    exact one_le_mul_of_one_le_of_one_le this hX1
  have hB : (2 * (16 * p ^ 2 * growOps H Bs Rr m d : ℝ) + 6 * n + 4) ≤ C₂ * (p ^ 2 * L ^ 3 * X) := by
    have : 6 * (n : ℝ) ≤ 6 * (Bn + 3) * (p ^ 2 * L ^ 3 * X) := by
      have h1 : (1 : ℝ) ≤ p ^ 2 * L ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hpr) hL3
      have hXP : X ≤ p ^ 2 * L ^ 3 * X := le_mul_of_one_le_left (by linarith) h1
      have := mul_le_mul_of_nonneg_left hXP (by positivity : (0 : ℝ) ≤ Bn + 3)
      linarith [this]
    rw [hC₂]
    linarith [hG, hP]
  have hT : (2 + n + j * (2 * (16 * p ^ 2 * growOps H Bs Rr m d : ℝ) + 6 * n + 4) +
      (16 * p ^ 2 * growOps H Bs Rr m d : ℝ)) ≤
      (1 + Real.sqrt cn) * (L * Real.sqrt L) * (C₂ * (p ^ 2 * L ^ 3 * X)) := by
    have hGn : (0 : ℝ) ≤ 16 * p ^ 2 * growOps H Bs Rr m d := by positivity
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set B : ℝ := 2 * (16 * p ^ 2 * growOps H Bs Rr m d : ℝ) + 6 * n + 4 with hBdef
    have hB0 : 0 ≤ B := by positivity
    have h1 : 2 + (n : ℝ) + (16 * p ^ 2 * growOps H Bs Rr m d : ℝ) ≤ B := by rw [hBdef]; linarith
    have h2 : (1 + (j : ℝ)) ≤ (1 + Real.sqrt cn) * (L * Real.sqrt L) := by
      nlinarith [mul_nonneg hsc (by linarith : (0 : ℝ) ≤ L * Real.sqrt L - 1)]
    calc _ ≤ (1 + (j : ℝ)) * B := by nlinarith [mul_nonneg hjn hB0]
      _ ≤ (1 + Real.sqrt cn) * (L * Real.sqrt L) * (C₂ * (p ^ 2 * L ^ 3 * X)) :=
          mul_le_mul h2 hB hB0 (by positivity)
  push_cast
  calc _ ≤ 26 * ((1 + Real.sqrt cn) * (L * Real.sqrt L) * (C₂ * (p ^ 2 * L ^ 3 * X))) := by
        have := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 26)
        refine le_trans (le_of_eq ?_) this
        ring
    _ = _ := by ring

end GwPaper.Qg
