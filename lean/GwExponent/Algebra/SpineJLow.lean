-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircJBounds

/-!
# `J_crit ≥ √L` for large `m` (package `SpineJLow`)

For `a > 1/2` (so that the set defining `J_crit` is nonempty, `Jcrit_bounds`), eventually `√L ≤ J_crit`,
`L = log m³`. Needed so that the chain depth `d_j ≥ log₃(j/8) - 1` is `≥ (log L)/(2 log 3) - O(1)` on the window
(MLS Cor 4.4 proof uses `d_j ≥ ln L / (2 ln 3)`, which presupposes `j ≥ J_crit - 1 ≳ L / log L`; the Circ part only
provides `K ≤ J_crit` for fixed `K`).

Proof plan. For `j ≤ √L`: `λ_j = h^{2j}/(j! m⁶) ≤ L^{2a√L} / m⁶ = exp(2a √L log L - 2L) < 1` for large `m`
(`hPow`, `Real.rpow_natCast`, `Real.exp_log`; `√L log L = o(L)` via `Real.isLittleO_log_rpow_atTop` or
`tendsto_pow_log_div_mul_add_atTop` as in `lamJ_small_eventually`). Hence every `j` with `λ_j ≥ 1` is `> √L`, and
`Jcrit = sInf {…} ≥ √L` by `le_csInf` (nonempty by `Jcrit_bounds`/`lamJ_large_eventually`, `Nat.sInf_mem`).
-/

open Finset

namespace GwExponent.Algebra

/-- `2a log s < s` once `s ≥ 4a(|log(4a)|+1)+1` (so `s` beats the logarithm, `log s ≤ s/(4a) - 1 + log(4a)`). -/
private lemma sqrt_aux_two_a_log_lt {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : 4 * a * (|Real.log (4 * a)| + 1) + 1 ≤ s) : 2 * a * Real.log s < s := by
  have h4a : 0 < 4 * a := by linarith
  have h2a : 0 < 2 * a := by linarith
  have hpos : 0 ≤ 4 * a * (|Real.log (4 * a)| + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity)
  have hs0 : 0 < s := by linarith
  have hq : 0 < s / (4 * a) := div_pos hs0 h4a
  have hlq : Real.log (s / (4 * a)) ≤ s / (4 * a) - 1 := Real.log_le_sub_one_of_pos hq
  have hdiv : Real.log (s / (4 * a)) = Real.log s - Real.log (4 * a) :=
    Real.log_div hs0.ne' h4a.ne'
  have hfrac : 2 * a * (s / (4 * a)) = s / 2 := by
    field_simp
    norm_num
  have habs : Real.log (4 * a) ≤ |Real.log (4 * a)| := le_abs_self _
  have hlog : Real.log s ≤ s / (4 * a) - 1 + Real.log (4 * a) := by linarith
  have hmul : 2 * a * Real.log s ≤ 2 * a * (s / (4 * a) - 1 + Real.log (4 * a)) :=
    mul_le_mul_of_nonneg_left hlog h2a.le
  have hexp : 2 * a * (s / (4 * a) - 1 + Real.log (4 * a))
      = s / 2 - 2 * a + 2 * a * Real.log (4 * a) := by
    rw [mul_add, mul_sub, hfrac]
    ring
  have hab : 2 * a * Real.log (4 * a) ≤ 2 * a * |Real.log (4 * a)| :=
    mul_le_mul_of_nonneg_left habs h2a.le
  nlinarith [hmul, hexp, hab, hs]

/-- For `m` with `√L ≥ 4a(|log(4a)|+1)+1`, `L = log m³`, and every natural `j ≤ √L`: `λ_j < 1`.
Indeed `log(h^{2j}) = 2j·a·log L = 4j·a·log s ≤ 4 s·a·log s < 2 s² = 2L = log m⁶` (`s = √L`). -/
private lemma sqrt_aux_lamJ_lt_one {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) (hm0 : (0 : ℝ) < m)
    (hR : 4 * a * (|Real.log (4 * a)| + 1) + 1 ≤ Real.sqrt (Real.log ((m : ℝ) ^ 3)))
    (j : ℕ) (hj : (j : ℝ) ≤ Real.sqrt (Real.log ((m : ℝ) ^ 3))) :
    lamJ m (hPow a m) j < 1 := by
  have ha0 : 0 < a := by linarith
  unfold hPow lamJ
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hL
  set s : ℝ := Real.sqrt L with hsdef
  have hpos : 0 ≤ 4 * a * (|Real.log (4 * a)| + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) ha0.le) (by positivity)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hLpos : 0 < L := Real.sqrt_pos.1 hs0
  have hs2 : s ^ 2 = L := Real.sq_sqrt hLpos.le
  have hLm : L = 3 * Real.log m := by rw [hL, Real.log_pow]; norm_num
  have hLlog : Real.log L = 2 * Real.log s := by
    rw [← hs2, Real.log_pow]
    push_cast
    ring
  have hkey : 2 * a * Real.log s < s := sqrt_aux_two_a_log_lt ha0 hR
  have hX0 : 0 ≤ 2 * a * Real.log s := mul_nonneg (by linarith) (Real.log_nonneg hs1)
  have h1 : (j : ℝ) * (2 * a * Real.log s) ≤ s * (2 * a * Real.log s) :=
    mul_le_mul_of_nonneg_right hj hX0
  have h2 : s * (2 * a * Real.log s) < s * s := mul_lt_mul_of_pos_left hkey hs0
  have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hm6 : Real.log ((m : ℝ) ^ 6) = 2 * L := by
    rw [Real.log_pow, hLm]
    push_cast
    ring
  have hlogh : Real.log (L ^ a) = a * Real.log L := Real.log_rpow hLpos a
  have hpow : (L ^ a) ^ (2 * j) < (m : ℝ) ^ 6 := by
    have hA : 0 < (L ^ a) ^ (2 * j) := pow_pos (Real.rpow_pos_of_pos hLpos a) _
    have hB : 0 < (m : ℝ) ^ 6 := pow_pos hm0 6
    rw [← Real.log_lt_log_iff hA hB, Real.log_pow, hlogh, hm6, hLlog, ← hs2]
    push_cast
    nlinarith [h1, h2]
  rw [div_lt_one (mul_pos (by linarith) (pow_pos hm0 6))]
  exact lt_of_lt_of_le hpow (le_mul_of_one_le_left (pow_nonneg hm0.le 6) hfac1)

theorem Jcrit_ge_sqrt {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → Real.sqrt (Real.log ((m : ℝ) ^ 3)) ≤ (Jcrit m (hPow a m) : ℝ) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨N1, hN1⟩ := lamJ_large_eventually ha one_pos
  refine ⟨max N1 ⌈Real.exp ((4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2)⌉₊, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : ⌈Real.exp ((4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2)⌉₊ ≤ m :=
    le_trans (le_max_right _ _) hm
  have hexp : Real.exp ((4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hm2)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogm : (4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2 ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hLm : Real.log ((m : ℝ) ^ 3) = 3 * Real.log m := by
    rw [Real.log_pow]
    norm_num
  have hpos : 0 ≤ 4 * a * (|Real.log (4 * a)| + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) ha0.le) (by positivity)
  have hR0 : 0 ≤ 4 * a * (|Real.log (4 * a)| + 1) + 1 := by linarith
  have hRL2 : (4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2 ≤ Real.log ((m : ℝ) ^ 3) := by
    rw [hLm]
    nlinarith [sq_nonneg (4 * a * (|Real.log (4 * a)| + 1) + 1)]
  have hR : 4 * a * (|Real.log (4 * a)| + 1) + 1 ≤ Real.sqrt (Real.log ((m : ℝ) ^ 3)) := by
    calc 4 * a * (|Real.log (4 * a)| + 1) + 1
        = Real.sqrt ((4 * a * (|Real.log (4 * a)| + 1) + 1) ^ 2) := (Real.sqrt_sq hR0).symm
      _ ≤ Real.sqrt (Real.log ((m : ℝ) ^ 3)) := Real.sqrt_le_sqrt hRL2
  have hex : ∃ k, 1 ≤ lamJ m (hPow a m) k := ⟨_, hN1 m hm1⟩
  by_contra hlt
  push_neg at hlt
  have hmem : 1 ≤ lamJ m (hPow a m) (Jcrit m (hPow a m)) :=
    Nat.sInf_mem (s := {j : ℕ | 1 ≤ lamJ m (hPow a m) j}) hex
  exact absurd hmem (not_le.2 (sqrt_aux_lamJ_lt_one ha m hm0 hR _ hlt.le))

end GwExponent.Algebra
