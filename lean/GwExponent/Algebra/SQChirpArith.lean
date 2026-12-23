-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs

/-!
# The chirp instance: parameter conditions (package `SQChirpArith`)

Source: SQ.md Cor 2.2 ("the condition τ ≥ h²/√n is t ≤ n²/(4h⁴)"), Cor 2.3 ("kt ≤ n²/(16h⁴)", "8kh²√t ≤ n",
"2kh² ≤ n"), Thm 3 (U1) ("for t > 16n/h² and h ≤ 2√n this is < h/(8√n)"). Pure real arithmetic, `N = m³ > 0`.

Statements (`N > 0`).
* `unary_cond`: `t > 0`, `4h⁴t ≤ N²` → `2 · (h²/(2√N)) ≤ √(N/t)/2`.
* `kwise_cond`: `k t > 0`, `16h⁴kt ≤ N²` → `2 · (h²/(2√N)) ≤ √(N/(kt))/4`.
* `kwise_X_cond`: `2kh² ≤ N` → `k · (2h²/N) ≤ 1`; `kwise_Xt_cond`: `8kh²√t ≤ N` → `4k(2h²/N)√t ≤ 1`.
* `upper_cond`: `0 < h`, `h² ≤ 4N`, `16N < h² t` → `max(1/t, 1/(2√t)) < (h/√N)/8`.
* `fg_cond`: `64kh⁴ ≤ N`, `k ≥ 1` → `8kh²√(N/k) ≤ N` and `16h⁴ k (N/k) ≤ N²`.

Proof plan. Everything by squaring: both sides non-negative, `Real.le_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_div`,
`Real.sq_sqrt`, `Real.sqrt_lt'`, `div_le_div_iff₀`, then `nlinarith`/`positivity`.
* `unary_cond`: LHS `= h²/√N`; `h²/√N ≤ √(N/t)/2` iff `2h² ≤ √N √(N/t) = N/√t` iff `4h⁴ t ≤ N²`.
* `kwise_cond`: the same with `kt` and factor 4.
* `upper_cond`: `1/(2√t) < h/(8√N)` iff `4√N < h√t` iff `16N < h²t` (squares); `1/t < h/(8√N)` iff `8√N < ht`;
  from `h²t > 16N` and `h ≤ 2√N`: `ht > 16N/h ≥ 8√N`.
* `fg_cond`: `(8kh²√(N/k))² = 64 k h⁴ N ≤ N²`; second: `16h⁴N ≤ 64kh⁴N ≤ N²`.
-/

open Finset

namespace GwExponent.Algebra

/-- A nonnegative `a` with `a ^ 2 ≤ b ^ 2` and `0 < b` satisfies `a ≤ b`. -/
private lemma le_of_sq_le_sq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- From `4 h⁴ t ≤ N²` (with `N > 0`, `t > 0`): `2 h² √t ≤ N`. -/
private lemma unary_key {N h t : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 4 * h ^ 4 * t ≤ N ^ 2) :
    2 * h ^ 2 * Real.sqrt t ≤ N := by
  have hts : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  refine le_of_sq_le_sq' (by positivity) hN ?_
  calc (2 * h ^ 2 * Real.sqrt t) ^ 2 = 4 * h ^ 4 * Real.sqrt t ^ 2 := by ring
    _ = 4 * h ^ 4 * t := by rw [hts]
    _ ≤ N ^ 2 := hc

theorem unary_cond {N h t : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 4 * h ^ 4 * t ≤ N ^ 2) :
    2 * (h ^ 2 / (2 * Real.sqrt N)) ≤ Real.sqrt (N / t) / 2 := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsne : Real.sqrt N ≠ 0 := hs.ne'
  have hNs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have key := unary_key hN ht hc
  rw [Real.sqrt_div hN.le t]
  have e1 : 2 * (h ^ 2 / (2 * Real.sqrt N)) = h ^ 2 / Real.sqrt N := by
    field_simp
  rw [e1, div_div, div_le_div_iff₀ hs (by positivity)]
  nlinarith

theorem kwise_cond {N h k t : ℝ} (hN : 0 < N) (hkt : 0 < k * t) (hc : 16 * h ^ 4 * (k * t) ≤ N ^ 2) :
    2 * (h ^ 2 / (2 * Real.sqrt N)) ≤ Real.sqrt (N / (k * t)) / 4 := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsne : Real.sqrt N ≠ 0 := hs.ne'
  have hNs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hws : Real.sqrt (k * t) ^ 2 = k * t := Real.sq_sqrt hkt.le
  have key : 4 * h ^ 2 * Real.sqrt (k * t) ≤ N := by
    refine le_of_sq_le_sq' (by positivity) hN ?_
    calc (4 * h ^ 2 * Real.sqrt (k * t)) ^ 2 = 16 * h ^ 4 * Real.sqrt (k * t) ^ 2 := by ring
      _ = 16 * h ^ 4 * (k * t) := by rw [hws]
      _ ≤ N ^ 2 := hc
  rw [Real.sqrt_div hN.le (k * t)]
  have e1 : 2 * (h ^ 2 / (2 * Real.sqrt N)) = h ^ 2 / Real.sqrt N := by
    field_simp
  rw [e1, div_div, div_le_div_iff₀ hs (by positivity)]
  nlinarith

theorem kwise_X_cond {N h k : ℝ} (hN : 0 < N) (hc : 2 * k * h ^ 2 ≤ N) : k * (2 * h ^ 2 / N) ≤ 1 := by
  have e : k * (2 * h ^ 2 / N) = (2 * k * h ^ 2) / N := by ring
  rw [e]
  exact (div_le_one hN).mpr hc

theorem kwise_Xt_cond {N h k t : ℝ} (hN : 0 < N) (hc : 8 * k * h ^ 2 * Real.sqrt t ≤ N) :
    4 * k * (2 * h ^ 2 / N) * Real.sqrt t ≤ 1 := by
  have e : 4 * k * (2 * h ^ 2 / N) * Real.sqrt t = (8 * k * h ^ 2 * Real.sqrt t) / N := by ring
  rw [e]
  exact (div_le_one hN).mpr hc

theorem upper_cond {N h t : ℝ} (hN : 0 < N) (hh : 0 < h) (hh2 : h ^ 2 ≤ 4 * N) (ht : 16 * N < h ^ 2 * t) :
    max (1 / t) (1 / (2 * Real.sqrt t)) < h / Real.sqrt N / 8 := by
  have htpos : 0 < t := by
    by_contra hcon
    have hcon' : t ≤ 0 := not_lt.mp hcon
    nlinarith [mul_nonneg (sq_nonneg h) (neg_nonneg.mpr hcon')]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hu : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hu2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
  -- h ≤ 2 √N, from h² ≤ 4N = (2 √N)²
  have hle : h ≤ 2 * Real.sqrt N :=
    le_of_sq_le_sq' hh.le (by positivity) (by rw [mul_pow, hs2]; nlinarith)
  -- h t > 8 √N: from h² t > 16 N and h ≤ 2 √N
  have hht : 8 * Real.sqrt N < h * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (mul_pos hh htpos).le]
  -- √t h > 4 √N: from (√t h)² = h² t > 16 N = (4 √N)²
  have hprod : (Real.sqrt t * h) ^ 2 = h ^ 2 * t := by
    rw [mul_pow, hu2]; ring
  have h4 : 4 * Real.sqrt N < Real.sqrt t * h := by
    nlinarith [mul_pos hu hh]
  apply max_lt
  · rw [div_div, div_lt_div_iff₀ htpos (by positivity)]
    nlinarith
  · rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem fg_cond {N h k : ℝ} (hN : 0 < N) (hk : 1 ≤ k) (hc : 64 * k * h ^ 4 ≤ N) :
    8 * k * h ^ 2 * Real.sqrt (N / k) ≤ N ∧ 16 * h ^ 4 * (k * (N / k)) ≤ N ^ 2 := by
  have hkpos : 0 < k := by linarith
  have hkne : k ≠ 0 := hkpos.ne'
  have hkN : k * (N / k) = N := by
    field_simp
  have hh4 : 0 ≤ h ^ 4 := by positivity
  constructor
  · have hq : Real.sqrt (N / k) ^ 2 = N / k := Real.sq_sqrt (div_nonneg hN.le hkpos.le)
    refine le_of_sq_le_sq' (by positivity) hN ?_
    calc (8 * k * h ^ 2 * Real.sqrt (N / k)) ^ 2
        = 64 * k * h ^ 4 * (k * Real.sqrt (N / k) ^ 2) := by ring
      _ = 64 * k * h ^ 4 * N := by rw [hq, hkN]
      _ ≤ N * N := mul_le_mul_of_nonneg_right hc hN.le
      _ = N ^ 2 := by ring
  · rw [hkN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg hh4 hN.le),
      mul_le_mul_of_nonneg_right hc hN.le]

end GwExponent.Algebra
