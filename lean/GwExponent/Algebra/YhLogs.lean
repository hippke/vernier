-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: the logarithmic bookkeeping (dyadic index `n`, level count `N`, range `M`, final constant)

Real-number inequalities only. The number of dyadic classes, the number of levels and `log M` are all `O(1 + log T)`
(EXTENSION.md sect. C: "The first factor is logarithmic on the indicated s range. Summing over H costs another log").

* `yh_exists_n`: `n = Nat.clog 2 ⌈T⌉₊`. `T ≤ ⌈T⌉₊ ≤ 2^n` (`Nat.le_ceil`, `Nat.le_pow_clog`, cast with `Nat.cast_le`,
  `Nat.cast_pow`); `n ≥ 1` since `⌈T⌉₊ ≥ 2` (`Nat.clog_pos`); `2^{n-1} < ⌈T⌉₊ < T + 1 ≤ 3T/2` (`Nat.pow_pred_clog_lt_self`,
  `Nat.ceil_lt_add_one`), so `(n - 1) log 2 < log (3T/2)` (`Real.log_lt_log`, `Real.log_pow`), and with
  `log 2 > 0.69` (`Real.log_two_gt_d9`) `n ≤ 1 + (log 1.5 + log T)/log 2 ≤ 3 (1 + log T)` (`Real.log_nonneg`, `div_le_iff`).
* `yh_exists_nL`: `pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 4)` (take `le_of_lt`).
* `yh_Ms_ge`: `yhMs n T = 3 T⁴ 2^{80n} ≥ 3 · 16 · 1 ≥ 2` (`pow_le_pow_left`, `one_le_pow₀`).
* `yh_N_ok`: `16 L 2^{3n+4} · 3 T⁴ 2^{80n} ≤ 16 · 4^{nL} 2^{3n+4} · 4 · 2^{4n} 2^{80n} = 4^{nL} 2^{87n+10} ≤ 4^{nL} 4^{44n+5}`
  (`T⁴ ≤ 2^{4n}` from `hTn` by `pow_le_pow_left`; `4^k = 2^{2k}` by `pow_mul`; `pow_le_pow_right₀`; `ring_nf`, `gcongr`).
* `yh_logM_le`: `log (3 T⁴ 2^{80n}) = log 3 + 4 log T + 80 n log 2` (`Real.log_mul`, `Real.log_pow`), `log 3 < 1.1`
  (`Real.log_lt_sub_one_of_pos` or `Real.log_le_sub_one_of_pos`: `log 3 ≤ 2`), `log 2 < 0.7` (`Real.log_two_lt_d9`),
  `n ≤ 3 (1 + log T)`, `log T ≥ 0`: `1 + log M ≤ 1 + 2 + 4 log T + 56 · 3 (1 + log T) ≤ 200 (1 + log T)` (`nlinarith`).
* `yh_final_const`: with `x = 1 + log T ≥ 1`: `(1 + log M)³ ≤ 200³ x³` (`yh_logM_le`, `pow_le_pow_left`);
  `1 + N = nL + 44n + 6 ≤ (nL + 50) n ≤ 3 (nL + 50) x`; `(42n + 5)^{3/2} ≤ (42n+5)² ≤ (47 n)² ≤ 141² x²`
  (`Real.rpow_le_rpow_of_exponent_le` with base `≥ 1`, `Real.rpow_natCast`); `max (A x⁵) B · 141² x² ≤ 141² max A B x⁷`
  (`max_le`, `le_max_left`, `x⁵ ≥ 1`, `pow_le_pow_right₀`, `mul_le_mul`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_exists_n (T : ℝ) (hT : 2 ≤ T) :
    ∃ n : ℕ, 1 ≤ n ∧ T ≤ 2 ^ n ∧ (n : ℝ) ≤ 3 * (1 + Real.log T) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hm2' : (2 : ℝ) ≤ (⌈T⌉₊ : ℝ) := le_trans hT (Nat.le_ceil T)
  have hm2 : 2 ≤ ⌈T⌉₊ := by exact_mod_cast hm2'
  have hpow_nat : 2 ^ (Nat.clog 2 ⌈T⌉₊ - 1) < ⌈T⌉₊ := by
    have h := Nat.pow_pred_clog_lt_self 2 (x := ⌈T⌉₊) (by omega)
    simpa [Nat.pred_eq_sub_one] using h
  have hn1 : 1 ≤ Nat.clog 2 ⌈T⌉₊ := Nat.clog_pos (by norm_num) (by omega)
  refine ⟨Nat.clog 2 ⌈T⌉₊, hn1, ?_, ?_⟩
  · have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h2 : ⌈T⌉₊ ≤ 2 ^ Nat.clog 2 ⌈T⌉₊ := Nat.le_pow_clog (by norm_num) _
    have h2' : (⌈T⌉₊ : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 ⌈T⌉₊ := by exact_mod_cast h2
    linarith
  · set n := Nat.clog 2 ⌈T⌉₊ with hn
    have hc : (2 : ℝ) ^ (n - 1) < 2 * T := by
      have h1 : (2 : ℝ) ^ (n - 1) < (⌈T⌉₊ : ℝ) := by exact_mod_cast hpow_nat
      have h2 : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hlog := Real.log_lt_log (by positivity) hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1]
      simp
    rw [hcast] at hlog
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem yh_exists_nL (L : ℝ) : ∃ nL : ℕ, L ≤ 4 ^ nL := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 4)
  exact ⟨k, le_of_lt hk⟩

theorem yh_Ms_ge (T : ℝ) (hT : 2 ≤ T) (n : ℕ) : 2 ≤ yhMs n T := by
  unfold yhMs
  have h1 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ 2 ^ (80 * n) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ T ^ 4 * 2 ^ (80 * n) := one_le_mul_of_one_le_of_one_le h1 h2
  linarith

theorem yh_N_ok (L T : ℝ) (hL : 1 ≤ L) (hT : 2 ≤ T) (n nL : ℕ) (hTn : T ≤ 2 ^ n) (hnL : L ≤ 4 ^ nL) :
    16 * L * 2 ^ (3 * n + 4) * yhMs n T ≤ 4 ^ (nL + 44 * n + 5) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have h4 : ∀ k : ℕ, (4 : ℝ) ^ k = 2 ^ (2 * k) := fun k => by
    rw [pow_mul]
    norm_num
  have hT4 : T ^ 4 ≤ (2 : ℝ) ^ (n * 4) := by
    have h := pow_le_pow_left₀ hT0 hTn 4
    rwa [← pow_mul] at h
  have hL' : L ≤ (2 : ℝ) ^ (2 * nL) := by
    rw [← h4]
    exact hnL
  have hexp : (2 : ℝ) ^ (2 * nL) * 2 ^ (87 * n + 10) ≤ 2 ^ (2 * (nL + 44 * n + 5)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL0 : (0 : ℝ) ≤ L := by linarith
  unfold yhMs
  rw [h4]
  calc 16 * L * 2 ^ (3 * n + 4) * (3 * T ^ 4 * 2 ^ (80 * n))
      ≤ 16 * 2 ^ (2 * nL) * 2 ^ (3 * n + 4) * (4 * 2 ^ (n * 4) * 2 ^ (80 * n)) := by
        gcongr
        norm_num
    _ = (2 : ℝ) ^ (2 * nL) * 2 ^ (87 * n + 10) := by ring
    _ ≤ 2 ^ (2 * (nL + 44 * n + 5)) := hexp

theorem yh_logM_le (T : ℝ) (hT : 2 ≤ T) (n : ℕ) (hn : (n : ℝ) ≤ 3 * (1 + Real.log T)) :
    1 + Real.log (yhMs n T) ≤ 200 * (1 + Real.log T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hM : Real.log (yhMs n T) = Real.log 3 + 4 * Real.log T + 80 * n * Real.log 2 := by
    unfold yhMs
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hl2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hnl2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 0.7 := mul_le_mul_of_nonneg_left hl2 hn0
  rw [hM]
  nlinarith

theorem yh_final_const (Cu L T : ℝ) (hCu : 0 ≤ Cu) (hL : 1 ≤ L) (hT : 2 ≤ T) (n nL : ℕ) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ 3 * (1 + Real.log T)) :
    max (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ^ 2) ((2 * L) ^ 3) *
        ((42 * n + 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      (141 ^ 2 * max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3)) * (1 + Real.log T) ^ 7 := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hnL0 : (0 : ℝ) ≤ (nL : ℝ) := by positivity
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hx1 : (1 : ℝ) ≤ 1 + Real.log T := by linarith
  have hx0 : (0 : ℝ) ≤ 1 + Real.log T := by linarith
  have hA0 : 0 ≤ 1 + Real.log (yhMs n T) := by
    have hM : (2 : ℝ) ≤ yhMs n T := yh_Ms_ge T hT n
    have : 0 ≤ Real.log (yhMs n T) := Real.log_nonneg (by linarith)
    linarith
  have hA : 1 + Real.log (yhMs n T) ≤ 200 * (1 + Real.log T) := yh_logM_le T hT n hn
  have hA3 : (1 + Real.log (yhMs n T)) ^ 3 ≤ (200 * (1 + Real.log T)) ^ 3 :=
    pow_le_pow_left₀ hA0 hA 3
  have hK : (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ≤ 3 * ((nL : ℝ) + 50) * (1 + Real.log T) := by
    push_cast
    nlinarith [mul_nonneg hnL0 (by linarith : (0 : ℝ) ≤ 1 + Real.log T)]
  have hK2 : (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ^ 2 ≤ (3 * ((nL : ℝ) + 50) * (1 + Real.log T)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hK 2
  have hMx0 : 0 ≤ max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) := by
    have : 0 ≤ 8 * L ^ 3 := by
      have := pow_nonneg hL0 3
      linarith
    exact le_trans this (le_max_right _ _)
  have hx5 : (1 : ℝ) ≤ (1 + Real.log T) ^ 5 := one_le_pow₀ hx1
  have hT1 : Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ^ 2 ≤
      max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) * (1 + Real.log T) ^ 5 := by
    have hstep : Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ^ 2 ≤
        Cu * (200 * (1 + Real.log T)) ^ 3 * (3 * ((nL : ℝ) + 50) * (1 + Real.log T)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA3 hCu) hK2 (by positivity)
        (mul_nonneg hCu (pow_nonneg (by linarith) 3))
    have heq : Cu * (200 * (1 + Real.log T)) ^ 3 * (3 * ((nL : ℝ) + 50) * (1 + Real.log T)) ^ 2 =
        (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) * (1 + Real.log T) ^ 5 := by
      ring
    rw [heq] at hstep
    exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 5))
  have hT2 : (2 * L) ^ 3 ≤ max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) * (1 + Real.log T) ^ 5 := by
    have h8 : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
    rw [h8]
    exact le_trans (le_max_right _ _) (le_mul_of_one_le_right hMx0 hx5)
  have hmax : max (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + ((nL + 44 * n + 5 : ℕ) : ℝ)) ^ 2) ((2 * L) ^ 3) ≤
      max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) * (1 + Real.log T) ^ 5 :=
    max_le hT1 hT2
  have hP : ((42 * n + 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 141 ^ 2 * (1 + Real.log T) ^ 2 := by
    have hb1 : (1 : ℝ) ≤ ((42 * n + 5 : ℕ) : ℝ) := by push_cast; linarith
    have hb2 : ((42 * n + 5 : ℕ) : ℝ) ≤ 141 * (1 + Real.log T) := by push_cast; linarith
    have h1 : ((42 * n + 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ ((42 * n + 5 : ℕ) : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
    have h2 : ((42 * n + 5 : ℕ) : ℝ) ^ (2 : ℝ) = ((42 * n + 5 : ℕ) : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ (141 * (1 + Real.log T)) ^ 2 := pow_le_pow_left₀ (by positivity) hb2 2
      _ = 141 ^ 2 * (1 + Real.log T) ^ 2 := by ring
  have hprod := mul_le_mul hmax hP (by positivity)
    (mul_nonneg hMx0 (pow_nonneg hx0 5))
  have hfin : max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) * (1 + Real.log T) ^ 5 *
      (141 ^ 2 * (1 + Real.log T) ^ 2) =
      141 ^ 2 * max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3) * (1 + Real.log T) ^ 7 := by
    ring
  linarith

end GwExponent.Algebra
