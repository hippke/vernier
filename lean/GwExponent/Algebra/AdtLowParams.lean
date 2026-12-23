-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtChirp
import GwExponent.Algebra.SQEpsLow
import GwExponent.Algebra.SQEpsHigh
import GwExponent.Algebra.SQDegree

/-!
# Low-degree constant of Cor 3.4 is `n^{o(1)}` (package `AdtLowParams`)

Source: `ADT.md` Cor 3.4 proof, "Low: `k = j0 - 1 = O(ln L)` … `κ_low N = exp(O((ln L)²)) = n^{o(1)}`".

Statement (`low_params`). For `a > 0`, `τ > 0`, `ε > 0` there is `N0` such that for `m ≥ N0`, with `h = hPow a m = L^a`
(`L = ln m³`) and `j0 = adtJ0 m = max 24 ⌈ln L⌉`: `κ_low(729 Cbox8) ≤ (m³)^ε / 4`.

Proof plan (`k = j0 - 1`, so `23 ≤ k ≤ ln L + 24`).
* For large `m`: `h ≥ 1` and `2k ≤ h²` (`L^{2a}` beats `2(ln L + 24)`: `Real.isLittleO_log_rpow_atTop`, or
  `Real.add_one_le_exp` / `Real.log_le_sub_one_of_pos` with explicit thresholds).
* `kappaLow`, `sqEps_form_le (C = 729 Cbox8, N = 1, τ/2)`:
  `κ_low ≤ 729 Cbox8 (7 k⁸ h²⁸ max(1, (2/τ)¹⁶) + 2k h^{2k}/(k! (τ/2)²))`; drop `k! ≥ 1`.
* Logarithms: `ln(k⁸ h²⁸) = O(ln L)`, `ln h^{2k} = 2ak ln L ≤ 2a (ln L + 24) ln L = O((ln L)²)`, while `ln (m³)^ε = ε L`;
  `(ln L)² ≤ (ε/(8a+8)) L` for large `L` (`(ln x)² = o(x)`: `Real.isLittleO_pow_log_id_atTop` or `Real.log_le_rpow_div`
  with exponent `1/4`). Collect with `Real.exp_log`, `Real.rpow_natCast`, `Real.rpow_def_of_pos`.
* `Filter.eventually_atTop` → `N0` (`Filter.Tendsto` of `fun m => (m:ℝ)` via `tendsto_natCast_atTop_atTop`,
  `Real.tendsto_log_atTop`).
-/

open Finset Filter Topology

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Eventually in `L`, the budget `D + 2 + 8 (24 + ln L) + 2 (24 + ln L) (ln L · a) ≤ ε L` holds
(with `ln L` of order `(ln L)²`, which is `o(L)`), together with `1 ≤ L` and `max 1 (51/a²) ≤ ln L`. -/
private lemma eventually_log_budget (a ε D : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ max 1 (51 / a ^ 2) ≤ Real.log L ∧
      D + 2 + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a) ≤ ε * L := by
  have hc : (8 + 48 * a + 2 * a) ≠ 0 := by positivity
  have hηpos : 0 < ε / (4 * (8 + 48 * a + 2 * a)) := by positivity
  have hη : (8 + 48 * a + 2 * a) * (ε / (4 * (8 + 48 * a + 2 * a))) = ε / 4 := by
    field_simp
  have hb1 := Real.isLittleO_log_id_atTop.bound hηpos
  have hb2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hηpos
  filter_upwards [hb1, hb2, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (51 / a ^ 2)),
    eventually_ge_atTop ((D + 194) / (ε / 2))] with L h1 h2 hL1 hlog hPL
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hL0 : 0 ≤ L := by linarith
  simp only [Real.norm_eq_abs, id_eq] at h1 h2
  rw [abs_of_nonneg hℓ, abs_of_nonneg hL0] at h1
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hL0] at h2
  have hP : D + 194 ≤ L * (ε / 2) := (div_le_iff₀ (by positivity)).1 hPL
  have e1 : (8 + 48 * a) * Real.log L ≤ (8 + 48 * a) * (ε / (4 * (8 + 48 * a + 2 * a)) * L) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e2 : 2 * a * Real.log L ^ 2 ≤ 2 * a * (ε / (4 * (8 + 48 * a + 2 * a)) * L) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : (8 + 48 * a) * (ε / (4 * (8 + 48 * a + 2 * a)) * L) + 2 * a * (ε / (4 * (8 + 48 * a + 2 * a)) * L)
      = ε / 4 * L := by
    rw [← hη]; ring
  have hexp : D + 2 + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a)
      = (D + 194) + (8 + 48 * a) * Real.log L + 2 * a * Real.log L ^ 2 := by ring
  have hεL : 0 ≤ ε * L := by positivity
  rw [hexp]
  refine ⟨hL1, hlog, ?_⟩
  nlinarith [e1, e2, e3, hP, hεL]

/-- `2k ≤ h²` for `h = L^a`: once `k ≤ 24 + ln L` and `ln L ≥ 51/a²`, `h² = exp (2 a ln L)` beats `2k`. -/
private lemma two_k_le_sq (a : ℝ) (ha : 0 < a) {L : ℝ} {k : ℕ} (hL1 : 1 ≤ L)
    (hlog : max 1 (51 / a ^ 2) ≤ Real.log L) (hkL : (k : ℝ) ≤ 24 + Real.log L) :
    2 * (k : ℝ) ≤ (L ^ a) ^ 2 := by
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hℓ1 : 1 ≤ Real.log L := le_trans (le_max_left _ _) hlog
  have hℓ51 : 51 / a ^ 2 ≤ Real.log L := le_trans (le_max_right _ _) hlog
  have h51 : 51 ≤ Real.log L * a ^ 2 := (div_le_iff₀ (by positivity)).1 hℓ51
  have hx : 0 ≤ 2 * (Real.log L * a) := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hL : (L ^ a) ^ 2 = Real.exp (2 * (Real.log L * a)) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < L) a, ← Real.exp_natCast_mul]
    congr 1
  have hprod : Real.log L * 51 ≤ Real.log L * (Real.log L * a ^ 2) :=
    mul_le_mul_of_nonneg_left h51 hℓ0
  rw [hL]
  nlinarith [hq, hprod, hkL, hℓ1, hx]

/-- The budget bound: `D k⁸ h^{2k} ≤ e^{εL}/4` with `h = L^a`, `k ≤ 24 + ln L`, once the eventual budget holds. -/
private lemma budget_bound (a ε D : ℝ) (ha : 0 < a) {L : ℝ} {k : ℕ}
    (hL1 : 1 ≤ L) (hkL : (k : ℝ) ≤ 24 + Real.log L)
    (hbud : D + 2 + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a) ≤ ε * L) :
    D * (k : ℝ) ^ 8 * (L ^ a) ^ (2 * k) ≤ Real.exp (ε * L) / 4 := by
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLpos : (0 : ℝ) < L := by linarith
  have hx0 : 0 ≤ Real.log L * a := mul_nonneg hℓ0 ha.le
  have hT : (L ^ a) ^ (2 * k) = Real.exp (2 * (k : ℝ) * (Real.log L * a)) := by
    rw [Real.rpow_def_of_pos hLpos a, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKle : (k : ℝ) ≤ Real.exp (24 + Real.log L) :=
    le_trans hkL (by linarith [Real.add_one_le_exp (24 + Real.log L)])
  have hK8 : (k : ℝ) ^ 8 ≤ Real.exp (8 * (24 + Real.log L)) := by
    calc (k : ℝ) ^ 8 ≤ (Real.exp (24 + Real.log L)) ^ 8 := pow_le_pow_left₀ hK0 hKle 8
      _ = Real.exp (8 * (24 + Real.log L)) := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hTle : Real.exp (2 * (k : ℝ) * (Real.log L * a))
      ≤ Real.exp (2 * (24 + Real.log L) * (Real.log L * a)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hx0)
  have hDle : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hmain : D * (k : ℝ) ^ 8 * (L ^ a) ^ (2 * k)
      ≤ Real.exp D * Real.exp (8 * (24 + Real.log L)) * Real.exp (2 * (24 + Real.log L) * (Real.log L * a)) := by
    rw [hT]
    exact mul_le_mul (mul_le_mul hDle hK8 (by positivity) (Real.exp_nonneg _)) hTle
      (Real.exp_nonneg _) (by positivity)
  have hsum : Real.exp D * Real.exp (8 * (24 + Real.log L)) * Real.exp (2 * (24 + Real.log L) * (Real.log L * a))
      = Real.exp (D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    norm_num at hq
    linarith
  have hbud' : D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a) + 2 ≤ ε * L := by
    linarith [hbud]
  have h3 : Real.exp (D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a)) * Real.exp 2
      = Real.exp (D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a) + 2) := by
    rw [← Real.exp_add]
  have h4 : Real.exp (D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a) + 2)
      ≤ Real.exp (ε * L) := Real.exp_le_exp.2 hbud'
  have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (D + 8 * (24 + Real.log L) + 2 * (24 + Real.log L) * (Real.log L * a)))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hfin := hmain.trans_eq hsum
  nlinarith [hfin, h5, h3, h4]

/-- Degree-`k` low-order term: `sqEps` with the frame constants `729 Cbox8 h^{2(q_r r)}` at `τ/2` is at most
`D k⁸ h^{2k}`, `D = 729 Cbox8 (7 max(1,(2/τ)¹⁶) + 2/(τ/2)²)`, for `k ≥ 8` and `2k ≤ h²`. -/
private lemma sqEps_low_le' {h τ : ℝ} {k : ℕ} (hτ : 0 < τ) (hh : 1 ≤ h) (hk : 14 ≤ k)
    (hkh : 2 * (k : ℝ) ≤ h ^ 2) :
    sqEps (fun r => 729 * (Cbox8 : ℝ) * h ^ (2 * (qExp r * r))) k (τ / 2) ≤
      729 * (Cbox8 : ℝ) * (7 * max 1 (1 / (τ / 2) ^ 16) + 2 / (τ / 2) ^ 2) * (k : ℝ) ^ 8 * h ^ (2 * k) := by
  have hkey := sqEps_form_le (C := 729 * (Cbox8 : ℝ)) (N := 1) (h := h) (τ := τ / 2)
    (by positivity) one_pos hh (by linarith) (by omega) hkh
  simp only [div_one] at hkey
  refine hkey.trans ?_
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hT : 0 ≤ h ^ (2 * k) := pow_nonneg (by linarith) _
  have hh28 : h ^ 28 ≤ h ^ (2 * k) := pow_le_pow_right₀ hh (by omega)
  have hKk : (k : ℝ) ≤ (k : ℝ) ^ 8 := le_self_pow₀ hK1 (by norm_num)
  have hM : 0 ≤ max 1 (1 / (τ / 2) ^ 16) := le_trans zero_le_one (le_max_left _ _)
  have hs : 0 < (τ / 2) ^ 2 := by positivity
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hK8 : 0 ≤ (k : ℝ) ^ 8 := by positivity
  have a1 : 7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / (τ / 2) ^ 16)
      ≤ 7 * (k : ℝ) ^ 8 * h ^ (2 * k) * max 1 (1 / (τ / 2) ^ 16) := by
    have := mul_le_mul_of_nonneg_left hh28 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (mul_nonneg hK8 hM))
    linarith [this]
  have a2 : 2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * (τ / 2) ^ 2)
      ≤ 2 / (τ / 2) ^ 2 * (k : ℝ) ^ 8 * h ^ (2 * k) := by
    have b1 : 2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * (τ / 2) ^ 2)
        ≤ 2 * (k : ℝ) * h ^ (2 * k) / (τ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hs (le_mul_of_one_le_left hs.le hfac)
    have b2 : 2 * (k : ℝ) * h ^ (2 * k) / (τ / 2) ^ 2 = 2 / (τ / 2) ^ 2 * (k : ℝ) * h ^ (2 * k) := by
      ring
    have b3 : 2 / (τ / 2) ^ 2 * (k : ℝ) * h ^ (2 * k) ≤ 2 / (τ / 2) ^ 2 * (k : ℝ) ^ 8 * h ^ (2 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKk (by positivity)) hT
    linarith
  have hC : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hC
  calc 729 * (Cbox8 : ℝ) * (7 * (k : ℝ) ^ 8 * h ^ 28 * max 1 (1 / (τ / 2) ^ 16)
        + 2 * (k : ℝ) * h ^ (2 * k) / ((k.factorial : ℝ) * (τ / 2) ^ 2))
      ≤ 729 * (Cbox8 : ℝ) * (7 * (k : ℝ) ^ 8 * h ^ (2 * k) * max 1 (1 / (τ / 2) ^ 16)
        + 2 / (τ / 2) ^ 2 * (k : ℝ) ^ 8 * h ^ (2 * k)) := hmul
    _ = 729 * (Cbox8 : ℝ) * (7 * max 1 (1 / (τ / 2) ^ 16) + 2 / (τ / 2) ^ 2) * (k : ℝ) ^ 8 * h ^ (2 * k) := by
      ring

theorem low_params {a τ ε : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      kappaLow (729 * (Cbox8 : ℝ)) (hPow a m) τ (adtJ0 m) ≤ ((m : ℝ) ^ 3) ^ ε / 4 := by
  have hev := eventually_log_budget a ε
    (729 * (Cbox8 : ℝ) * (7 * max 1 (1 / (τ / 2) ^ 16) + 2 / (τ / 2) ^ 2)) ha hε
  have hlog : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hlog.eventually hev)
  refine ⟨max N0 1, fun m hm => ?_⟩
  have hmN : N0 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hL1, hlogL, hbud⟩ := hN0 m hmN
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  -- index `k = adtJ0 m - 1`
  have hj24 : 24 ≤ adtJ0 m := le_max_left _ _
  obtain ⟨k, hkdef⟩ : ∃ k, adtJ0 m = k + 1 := ⟨adtJ0 m - 1, by omega⟩
  have hk8 : 8 ≤ k := by omega
  have hkL : (k : ℝ) ≤ 24 + Real.log (Real.log ((m : ℝ) ^ 3)) := by
    have hℓ0 : 0 ≤ Real.log (Real.log ((m : ℝ) ^ 3)) := Real.log_nonneg hL1
    have hc : ((⌈Real.log (Real.log ((m : ℝ) ^ 3))⌉₊ : ℕ) : ℝ)
        ≤ Real.log (Real.log ((m : ℝ) ^ 3)) + 1 :=
      (Nat.ceil_lt_add_one hℓ0).le
    have hj : ((adtJ0 m : ℕ) : ℝ) ≤ 25 + Real.log (Real.log ((m : ℝ) ^ 3)) := by
      unfold adtJ0
      rw [Nat.cast_max]
      exact max_le (by push_cast; linarith) (by linarith)
    rw [hkdef] at hj
    push_cast at hj
    linarith
  have hh1 : 1 ≤ hPow a m := by
    unfold hPow
    exact Real.one_le_rpow hL1 ha.le
  have hkh : 2 * (k : ℝ) ≤ (hPow a m) ^ 2 := two_k_le_sq a ha hL1 hlogL hkL
  have hsq := sqEps_low_le' (h := hPow a m) hτ hh1 (by omega) hkh
  have hB := budget_bound a ε (729 * (Cbox8 : ℝ) * (7 * max 1 (1 / (τ / 2) ^ 16) + 2 / (τ / 2) ^ 2))
    ha hL1 hkL hbud
  have hpowε : ((m : ℝ) ^ 3) ^ ε = Real.exp (ε * Real.log ((m : ℝ) ^ 3)) := by
    rw [Real.rpow_def_of_pos hm3, mul_comm]
  rw [hpowε]
  unfold kappaLow
  rw [hkdef, Nat.add_sub_cancel]
  exact hsq.trans hB

end GwExponent.Algebra
