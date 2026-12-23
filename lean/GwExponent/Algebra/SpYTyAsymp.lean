-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs

/-!
# The type count is `n^{o(1)}` at the admissible formal degree (package `SpYTyAsymp`)

Source: SPINE2.md Cor 2.7 proof ("ln Ty_j ≤ (2 d_j + 2) ln(D_max + 1) + (d_j + 1)(ln(D_max + 1) + 3 C_Q D_max^{2/3}) + … =
o(L), because d_j ≤ ln L and D_max^{2/3} ln L = o(L)"), with the elementary count (one more `ln`): for
`q = dmaxHalf m = ⌊L^{3/2}/(ln L)^4⌋`, `S = cutS q`, every chain depth `d ≤ dSp (jHi h m)` (all degrees of the
window, `h = Cs √L`): `tyB q d S ≤ n^ε` for large `m`.
Arithmetic: `ln tyB ≤ ln(q+1) + (d+1)(2 ln(q+1) + 2S(S+1) ln(q+1) + (q/S) ln(2(q+1)²+1))`; `S ≤ q^{1/3} + 1`,
`q/S ≤ q^{2/3}`, `q^{2/3} ≤ L/(ln L)^{8/3}`, `ln(q+1) ≤ 2 ln L`, `d + 1 ≤ log₃(jHi) + 1 ≤ ln L` (jHi = O(L)), so
`ln tyB ≤ 14 L/(ln L)^{2/3} + O((ln L)²) = o(L)`. Very slow: the exponent `ln tyB / L` is still `≈ 14/(ln L)^{2/3}`.

Proof plan (real asymptotics as SpineParams / CircBParamsE). Take logs (`Real.log_le_log_iff`, `Nat.cast_pow`,
`Real.log_pow`, `Real.log_mul`), bound each factor as above (`Nat.floor_le`, `Real.rpow_natCast`,
`Real.rpow_le_rpow_left_iff`, `Nat.log_le_log`-type monotonicity of `dSp`, `Real.log_le_sub_one_of_pos`), and conclude
with `isLittleO`-free elementary limits: `(ln L)^{2/3} ≥ 28/ε` and `(ln L)² ≤ ε L/4` for large `L`
(`Real.tendsto_pow_log_div_mul_add_atTop` or `Real.isLittleO_log_rpow_atTop`), `L = 3 ln m → ∞`.
-/

open Finset

namespace GwExponent.Algebra

/-- Eventually `(log L)^n ≤ c L` for `c > 0` (from the limit `log^n x / (c x) → 0`). -/
lemma tyA_ev_log_pow_le (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in Filter.atTop, Real.log L ^ n ≤ c * L := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop c 0 n hc.ne'
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, Real.log L ^ n / (c * L + 0) < 1 :=
    h.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1, Filter.eventually_gt_atTop 0] with L hL hL0
  have hpos : 0 < c * L + 0 := by rw [add_zero]; exact mul_pos hc hL0
  rw [div_lt_one hpos, add_zero] at hL
  exact hL.le

/-- `(L^{3/2})^2 = L^3` for `L ≥ 0`. -/
lemma tyA_rpow32_sq {L : ℝ} (hL : 0 ≤ L) : (L ^ ((3:ℝ)/2)) ^ 2 = L ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL, ← Real.rpow_natCast]; norm_num

/-- Lower bound `2 ≤ ⌊L^{3/2}/(ln L)^4⌋₊` for large `L`. -/
lemma tyA_q_two (L : ℝ) (hL2 : 2 ≤ L) (hℓ : 1 ≤ Real.log L) (h8 : Real.log L ^ 8 ≤ L) :
    2 ≤ ⌊L ^ ((3:ℝ)/2) / Real.log L ^ 4⌋₊ := by
  have hL0 : 0 ≤ L := by linarith
  have hr0 : 0 ≤ L ^ ((3:ℝ)/2) := Real.rpow_nonneg hL0 _
  have hr2 := tyA_rpow32_sq hL0
  have hℓ4 : 0 < Real.log L ^ 4 := pow_pos (by linarith) 4
  have hX : 2 ≤ L ^ ((3:ℝ)/2) / Real.log L ^ 4 := by
    rw [le_div_iff₀ hℓ4]
    have hsq : (2 * Real.log L ^ 4) ^ 2 ≤ (L ^ ((3:ℝ)/2)) ^ 2 := by
      rw [hr2]
      have e : (2 * Real.log L ^ 4) ^ 2 = 4 * Real.log L ^ 8 := by ring
      rw [e]
      have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
      have h5 : L * 4 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left h4 hL0
      have e3 : L * L ^ 2 = L ^ 3 := by ring
      have hL3 : 4 * L ≤ L ^ 3 := by linarith
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hr0 hsq
  exact Nat.le_floor (by exact_mod_cast hX)

/-- Core real estimate: `(1 + (d+1) K) ln(q+1) ≤ ε L` with `K = 2 + 2S(S+1) + 3⌊q/S⌋`, `S = cutS q`,
for `2 ≤ q ≤ L^{3/2}/(ln L)^4`, `d + 1 ≤ 2 ln L`, `ln L ≥ (96/ε)^3`, `(ln L)^2 ≤ (ε/216) L`. -/
lemma tyA_core {ε : ℝ} (hε : 0 < ε) (L : ℝ) (hL2 : 2 ≤ L) (hℓ : 1 ≤ Real.log L)
    (hℓ2 : Real.log L ^ 2 ≤ ε / 216 * L) (hℓ3 : (96 / ε) ^ 3 ≤ Real.log L)
    (q : ℕ) (hq2 : 2 ≤ q) (hqX : (q : ℝ) ≤ L ^ ((3:ℝ)/2) / Real.log L ^ 4)
    (d : ℕ) (hd : (d : ℝ) + 1 ≤ 2 * Real.log L) :
    (1 + ((d : ℝ) + 1) * (2 + 2 * (cutS q : ℝ) * ((cutS q : ℝ) + 1) + 3 * ((q / cutS q : ℕ) : ℝ)))
      * Real.log ((q : ℝ) + 1) ≤ ε * L := by
  have hL0 : 0 < L := by linarith
  have hr0 : 0 ≤ L ^ ((3:ℝ)/2) := Real.rpow_nonneg hL0.le _
  have hr2 := tyA_rpow32_sq hL0.le
  have hℓ4 : 1 ≤ Real.log L ^ 4 := one_le_pow₀ hℓ
  have hℓ4pos : 0 < Real.log L ^ 4 := by linarith
  have hqℓ : (q : ℝ) * Real.log L ^ 4 ≤ L ^ ((3:ℝ)/2) := (le_div_iff₀ hℓ4pos).1 hqX
  have hqr : (q : ℝ) ≤ L ^ ((3:ℝ)/2) := by
    have : (q : ℝ) ≤ (q : ℝ) * Real.log L ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg q) hℓ4
    linarith
  have hqL2 : (q : ℝ) ≤ L ^ 2 := by
    have h1 : L ^ ((3:ℝ)/2) ≤ L ^ 2 := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [hr2]
      have e : (L ^ 2) ^ 2 = L ^ 4 := by ring
      rw [e]
      nlinarith [pow_pos hL0 3]
    linarith
  have hlog : Real.log ((q : ℝ) + 1) ≤ 3 * Real.log L := by
    have hq1 : (q : ℝ) + 1 ≤ 2 * L ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have h := Real.log_le_log hpos hq1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    push_cast at h
    linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  have hqpos : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  -- the cube root t = q^{1/3}, S = cutS q = ⌊t⌋ + 1
  set t : ℝ := (q : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htpos : 0 < t := Real.rpow_pos_of_pos hqpos _
  have ht3 : t ^ 3 = (q : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hS : cutS q = ⌊t⌋₊ + 1 := rfl
  have hSt : t ≤ (cutS q : ℝ) := by
    rw [hS]; push_cast; exact (Nat.lt_floor_add_one t).le
  have hSt1 : (cutS q : ℝ) ≤ t + 1 := by
    rw [hS]; push_cast; linarith [Nat.floor_le ht0]
  set S := cutS q with hSdef
  have hSpos : (0 : ℝ) < S := lt_of_lt_of_le htpos hSt
  have hdiv : ((q / S : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : ((q / S : ℕ) : ℝ) * (S : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self q S
    have h2 : ((q / S : ℕ) : ℝ) * t ≤ ((q / S : ℕ) : ℝ) * S :=
      mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _)
    have h3 : ((q / S : ℕ) : ℝ) * t ≤ t ^ 2 * t := by
      have e : t ^ 2 * t = (q : ℝ) := by rw [← ht3]; ring
      linarith
    exact le_of_mul_le_mul_right h3 htpos
  have hK0 : 0 ≤ 2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ) := by positivity
  have hK : 2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ) ≤ 8 * t ^ 2 + 9 := by
    have h1 : (S : ℝ) * ((S : ℝ) + 1) ≤ (t + 1) * (t + 2) :=
      mul_le_mul hSt1 (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (t - 1), hdiv]
  -- the bound on u = t^2 ℓ^2
  set ℓ := Real.log L with hℓdef
  have hqℓ2 : ((q : ℝ) * ℓ ^ 4) ^ 2 ≤ L ^ 3 := by
    rw [← hr2]; exact pow_le_pow_left₀ (by positivity) hqℓ 2
  have hu3 : (t ^ 2 * ℓ ^ 2) ^ 3 * ℓ ^ 2 ≤ L ^ 3 := by
    have e : (t ^ 2 * ℓ ^ 2) ^ 3 * ℓ ^ 2 = ((q : ℝ) * ℓ ^ 4) ^ 2 := by
      rw [← ht3]; ring
    linarith
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hc3 : (96 / ε) ^ 3 * (ε / 96) ^ 3 = 1 := by field_simp
  have hcℓ : 1 ≤ (ε / 96) ^ 3 * ℓ ^ 2 := by
    have h0 : (96 / ε) ^ 3 ≤ ℓ ^ 2 := le_trans hℓ3 hℓsq
    have h : (ε / 96) ^ 3 * (96 / ε) ^ 3 ≤ (ε / 96) ^ 3 * ℓ ^ 2 :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hc3' : (ε / 96) ^ 3 * (96 / ε) ^ 3 = 1 := by rw [mul_comm]; exact hc3
    linarith [hc3', h]
  have hu : t ^ 2 * ℓ ^ 2 ≤ (ε / 96) * L := by
    have h1 : (t ^ 2 * ℓ ^ 2) ^ 3 ≤ ((ε / 96) * L) ^ 3 := by
      have h2 : (t ^ 2 * ℓ ^ 2) ^ 3 ≤ (t ^ 2 * ℓ ^ 2) ^ 3 * ((ε / 96) ^ 3 * ℓ ^ 2) :=
        le_mul_of_one_le_right (by positivity) hcℓ
      have h3 : (t ^ 2 * ℓ ^ 2) ^ 3 * ((ε / 96) ^ 3 * ℓ ^ 2)
          = (ε / 96) ^ 3 * ((t ^ 2 * ℓ ^ 2) ^ 3 * ℓ ^ 2) := by ring
      have h4 : (ε / 96) ^ 3 * ((t ^ 2 * ℓ ^ 2) ^ 3 * ℓ ^ 2) ≤ (ε / 96) ^ 3 * L ^ 3 :=
        mul_le_mul_of_nonneg_left hu3 (by positivity)
      have h5 : (ε / 96) ^ 3 * L ^ 3 = ((ε / 96) * L) ^ 3 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  -- assemble
  have hE : 1 + ((d : ℝ) + 1) * (2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ))
      ≤ 1 + 2 * ℓ * (8 * t ^ 2 + 9) := by
    have h1 : ((d : ℝ) + 1) * (2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ))
        ≤ (2 * ℓ) * (2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hd hK0
    have h2 : (2 * ℓ) * (2 + 2 * (S : ℝ) * ((S : ℝ) + 1) + 3 * ((q / S : ℕ) : ℝ))
        ≤ (2 * ℓ) * (8 * t ^ 2 + 9) :=
      mul_le_mul_of_nonneg_left hK (by linarith)
    linarith
  have hmain := mul_le_mul hE hlog hlog0 (by positivity)
  have hexp : (1 + 2 * ℓ * (8 * t ^ 2 + 9)) * (3 * ℓ) = 3 * ℓ + 48 * (t ^ 2 * ℓ ^ 2) + 54 * ℓ ^ 2 := by
    ring
  have h57 : 3 * ℓ + 54 * ℓ ^ 2 ≤ 57 * (ε / 216 * L) := by nlinarith
  nlinarith [hmain, hexp, hu, h57]

/-- Nat bound: `tyB q d S ≤ (q+1)^(1 + K (d+1))` with `K = 2 + 2S(S+1) + 3⌊q/S⌋`, for `q ≥ 2`. -/
lemma tyA_tyB_le_pow (q d S : ℕ) (hq : 2 ≤ q) :
    tyB q d S ≤ (q + 1) ^ (1 + (2 + 2 * S * (S + 1) + 3 * (q / S)) * (d + 1)) := by
  have hx3 : 3 ≤ q + 1 := by omega
  have hx : 2 * (q + 1) ^ 2 + 1 ≤ (q + 1) ^ 3 := by nlinarith
  have h1 : (2 * (q + 1) ^ 2 + 1) ^ (q / S) ≤ (q + 1) ^ (3 * (q / S)) := by
    calc (2 * (q + 1) ^ 2 + 1) ^ (q / S) ≤ ((q + 1) ^ 3) ^ (q / S) := Nat.pow_le_pow_left hx _
      _ = (q + 1) ^ (3 * (q / S)) := by rw [← pow_mul]
  have h2 : (q + 1) ^ 2 * ((q + 1) ^ (2 * S * (S + 1)) * (2 * (q + 1) ^ 2 + 1) ^ (q / S))
      ≤ (q + 1) ^ (2 + 2 * S * (S + 1) + 3 * (q / S)) := by
    have h3 : (q + 1) ^ (2 + 2 * S * (S + 1) + 3 * (q / S))
        = (q + 1) ^ 2 * ((q + 1) ^ (2 * S * (S + 1)) * (q + 1) ^ (3 * (q / S))) := by
      rw [pow_add, pow_add, mul_assoc]
    rw [h3]
    gcongr
  unfold tyB
  calc (q + 1) * ((q + 1) ^ 2 * ((q + 1) ^ (2 * S * (S + 1)) * (2 * (q + 1) ^ 2 + 1) ^ (q / S))) ^ (d + 1)
      ≤ (q + 1) * ((q + 1) ^ (2 + 2 * S * (S + 1) + 3 * (q / S))) ^ (d + 1) := by gcongr
    _ = (q + 1) ^ (1 + (2 + 2 * S * (S + 1) + 3 * (q / S)) * (d + 1)) := by
      rw [← pow_mul, pow_add, pow_one]

/-- Chain depth bound: `d ≤ log M + log L` with `M = e² Cs² + 1` and `L = ln(m³)`. -/
lemma tyA_dSp_bound (Cs : ℝ) (hCs : 0 < Cs) (m : ℕ)
    (hL : 1 ≤ Real.log ((m : ℝ) ^ 3)) (d : ℕ) (hd : d ≤ dSp (jHi (hHalf Cs m) m)) :
    (d : ℝ) ≤ Real.log (Real.exp 2 * Cs ^ 2 + 1) + Real.log (Real.log ((m : ℝ) ^ 3)) := by
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hM1 : 1 ≤ Real.exp 2 * Cs ^ 2 + 1 := by
    have : 0 ≤ Real.exp 2 * Cs ^ 2 := by positivity
    linarith
  have hlogM : 0 ≤ Real.log (Real.exp 2 * Cs ^ 2 + 1) := Real.log_nonneg hM1
  have hlogL : 0 ≤ Real.log (Real.log ((m : ℝ) ^ 3)) := Real.log_nonneg hL
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Nat.cast_zero]; linarith
  · have h0 : jHi (hHalf Cs m) m / 8 ≠ 0 := by
      intro h
      unfold dSp at hd
      rw [h, Nat.log_zero_right] at hd
      omega
    have h3 : 3 ^ d ≤ jHi (hHalf Cs m) m / 8 :=
      calc 3 ^ d ≤ 3 ^ (Nat.log 3 (jHi (hHalf Cs m) m / 8)) := Nat.pow_le_pow_right (by norm_num) hd
        _ ≤ jHi (hHalf Cs m) m / 8 := Nat.pow_log_le_self 3 h0
    have hsq : hHalf Cs m ^ 2 = Cs ^ 2 * Real.log ((m : ℝ) ^ 3) := by
      unfold hHalf; rw [mul_pow, Real.sq_sqrt hL0]
    have hNR : (jHi (hHalf Cs m) m : ℝ) ≤ (Real.exp 2 * Cs ^ 2 + 1) * Real.log ((m : ℝ) ^ 3) := by
      have hA : 0 ≤ Real.exp 2 * (Cs ^ 2 * Real.log ((m : ℝ) ^ 3)) :=
        mul_nonneg (Real.exp_pos 2).le (mul_nonneg (sq_nonneg _) hL0)
      have h1 : ((⌊Real.exp 2 * (Cs ^ 2 * Real.log ((m : ℝ) ^ 3))⌋₊ : ℕ) : ℝ)
          ≤ Real.exp 2 * (Cs ^ 2 * Real.log ((m : ℝ) ^ 3)) := Nat.floor_le hA
      have h2 : ((⌊Real.log ((m : ℝ) ^ 3)⌋₊ : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 3) :=
        Nat.floor_le hL0
      have e : (jHi (hHalf Cs m) m : ℝ)
          = ((⌊Real.exp 2 * (Cs ^ 2 * Real.log ((m : ℝ) ^ 3))⌋₊ : ℕ) : ℝ)
            + ((⌊Real.log ((m : ℝ) ^ 3)⌋₊ : ℕ) : ℝ) := by
        unfold jHi; rw [hsq]; push_cast; ring
      rw [e]
      have e2 : (Real.exp 2 * Cs ^ 2 + 1) * Real.log ((m : ℝ) ^ 3)
          = Real.exp 2 * (Cs ^ 2 * Real.log ((m : ℝ) ^ 3)) + Real.log ((m : ℝ) ^ 3) := by ring
      linarith
    have h5 : (3 : ℝ) ^ d ≤ (jHi (hHalf Cs m) m : ℝ) := by
      exact_mod_cast (h3.trans (Nat.div_le_self _ 8))
    have h6 : (3 : ℝ) ^ d ≤ (Real.exp 2 * Cs ^ 2 + 1) * Real.log ((m : ℝ) ^ 3) := h5.trans hNR
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have h7 := Real.log_le_log hpos3 h6
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith)] at h7
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_le_mul_of_nonneg_left hlog3 hd0]

theorem one_le_cutS (q : ℕ) : 1 ≤ cutS q := by
  unfold cutS; omega

theorem tyB_half {Cs ε : ℝ} (hCs : 0 < Cs) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ d : ℕ, d ≤ dSp (jHi (hHalf Cs m) m) →
      (tyB (dmaxHalf m) d (cutS (dmaxHalf m)) : ℝ) ≤ ((m : ℝ) ^ 3) ^ ε := by
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ L ∧ 1 ≤ Real.log L ∧ Real.log L ^ 2 ≤ ε / 216 * L ∧
      Real.log L ^ 8 ≤ L ∧ (96 / ε) ^ 3 ≤ Real.log L ∧
      Real.log (Real.exp 2 * Cs ^ 2 + 1) + 1 ≤ Real.log L := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      tyA_ev_log_pow_le 2 (c := ε / 216) (by positivity),
      (tyA_ev_log_pow_le 8 (c := 1) one_pos).mono (fun L h => by simpa using h),
      Real.tendsto_log_atTop.eventually_ge_atTop ((96 / ε) ^ 3),
      Real.tendsto_log_atTop.eventually_ge_atTop (Real.log (Real.exp 2 * Cs ^ 2 + 1) + 1)]
      with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 hev
  have hmL : Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (hmL.eventually_ge_atTop L0)
  refine ⟨max N1 1, fun m hm d hd => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨hL2, hℓ1, hℓ2, hℓ8, hℓ3, hM⟩ := hL0 _ (hN1 m hmN)
  have hL1 : 1 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hdb := tyA_dSp_bound Cs hCs m hL1 d hd
  have hd2 : (d : ℝ) + 1 ≤ 2 * Real.log (Real.log ((m : ℝ) ^ 3)) := by linarith
  have hq2 : 2 ≤ dmaxHalf m := tyA_q_two _ hL2 hℓ1 hℓ8
  have hqX : ((dmaxHalf m : ℕ) : ℝ) ≤
      Real.log ((m : ℝ) ^ 3) ^ ((3 : ℝ) / 2) / Real.log (Real.log ((m : ℝ) ^ 3)) ^ 4 := by
    unfold dmaxHalf
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity))
  have hcore := tyA_core hε (Real.log ((m : ℝ) ^ 3)) hL2 hℓ1 hℓ2 hℓ3 (dmaxHalf m) hq2 hqX d hd2
  have hnat := tyA_tyB_le_pow (dmaxHalf m) d (cutS (dmaxHalf m)) hq2
  have hnatR : ((tyB (dmaxHalf m) d (cutS (dmaxHalf m)) : ℕ) : ℝ) ≤
      (((dmaxHalf m : ℝ) + 1)) ^ (1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1)) := by
    exact_mod_cast hnat
  have hxpos : (0 : ℝ) < (dmaxHalf m : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexp : ((dmaxHalf m : ℝ) + 1) ^ (1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1))
      = Real.exp (((1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1) : ℕ) : ℝ) * Real.log ((dmaxHalf m : ℝ) + 1)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hxpos]
  have hcast : (((1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1) : ℕ) : ℝ)) * Real.log ((dmaxHalf m : ℝ) + 1)
      ≤ ε * Real.log ((m : ℝ) ^ 3) := by
    have e : (((1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1) : ℕ) : ℝ))
        = 1 + ((d : ℝ) + 1) * (2 + 2 * (cutS (dmaxHalf m) : ℝ) * ((cutS (dmaxHalf m) : ℝ) + 1)
          + 3 * ((dmaxHalf m / cutS (dmaxHalf m) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [e]
    exact hcore
  have hmpow : ((m : ℝ) ^ 3) ^ ε = Real.exp (ε * Real.log ((m : ℝ) ^ 3)) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  calc ((tyB (dmaxHalf m) d (cutS (dmaxHalf m)) : ℕ) : ℝ)
      ≤ ((dmaxHalf m : ℝ) + 1) ^ (1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1)) := hnatR
    _ = Real.exp (((1 + (2 + 2 * cutS (dmaxHalf m) * (cutS (dmaxHalf m) + 1)
        + 3 * (dmaxHalf m / cutS (dmaxHalf m))) * (d + 1) : ℕ) : ℝ)
          * Real.log ((dmaxHalf m : ℝ) + 1)) := hexp
    _ ≤ Real.exp (ε * Real.log ((m : ℝ) ^ 3)) := Real.exp_le_exp.2 hcast
    _ = ((m : ℝ) ^ 3) ^ ε := hmpow.symm

end GwExponent.Algebra
