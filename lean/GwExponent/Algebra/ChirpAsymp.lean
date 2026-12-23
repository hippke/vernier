-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Parameter choices for the asymptotic chirp theorems (package `ChirpAsymp`)

Pure real analysis: with `n = m³`, `L = log n`, `h = L^a`, the error terms of `ordered_lift_chirp` are
`≤ c/2` for all large `m`.

* `roabp_params` (`k₀ = 1`, `G₁ = 1`, `η = 1/2`): `s = 8 ⌈log₂(64 h⁷/c)⌉ + 8`; the low-order sum is
  `≤ √(260/m) s h^s` and `h^s = exp(O((log L)²)) = n^{o(1)}`.
* `lift_params` (Thm 2.1, `k₀ ≤ n^κ`, `G₁ = √2 n^{3B/2}`, `η = L^{-b}`): `s = ⌊L/(12 a log L)⌋`
  (so `h^s ≤ n^{1/12}`) and `b = ⌈96 a (2B + 8κ + 2)⌉` (LOWER.md's choice) make both terms `o(1)`.
  The integer `b` depends only on `(a, B, κ)`; `N₀` on `(a, B, κ, c)`.

Source: LOWER.md Thm 2.1 proof (choice of `s` and `b`), Cor. 2.2.

Proof plan. Explicit monotone bounds, no limits: `Real.log_le_sub_one_of_pos`, `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`
is not needed; use `Real.rpow_natCast`, `Real.rpow_le_rpow_left_iff`, `Real.exp_log`, and
`isLittleO_log_rpow_atTop`/`tendsto_pow_mul_exp_neg_atTop_nhds_zero` converted to an explicit threshold with
`Filter.eventually_atTop` (allowed: the statement is the `∃ N₀` form). Low-order sum:
`√(260 h^{2j}/(m j!)) ≤ √260 h^j/√m`, `∑_{j<s} h^j ≤ s h^s`.
Hard package (asymptotics with `log`, `rpow`, floors).
-/

open Finset Filter Topology

namespace GwExponent.Algebra

private lemma ca_sqrt_div_eq (m : ℝ) (hm : 0 < m) :
    Real.sqrt (260 / m) = Real.exp (Real.log 260 / 2 - Real.log (m ^ 3) / 6) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (by norm_num) hm),
    Real.log_div (by norm_num) hm.ne', Real.log_pow]
  congr 1
  push_cast
  ring

private lemma ca_sum_le (x m : ℝ) (s : ℕ) (hx : 1 ≤ x) (hm : 0 < m) :
    ∑ j ∈ Ico 1 s, Real.sqrt (260 * x ^ (2 * j) / (m * (j.factorial : ℝ))) ≤
      s * (Real.sqrt (260 / m) * x ^ s) := by
  have hxs : 0 ≤ x ^ s := pow_nonneg (by linarith) s
  have hterm : ∀ j ∈ Ico 1 s,
      Real.sqrt (260 * x ^ (2 * j) / (m * (j.factorial : ℝ))) ≤ Real.sqrt (260 / m) * x ^ s := by
    intro j hj
    have hjs : j ≤ s := (mem_Ico.mp hj).2.le
    have hf : (1:ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h1 : x ^ (2 * j) ≤ (x ^ s) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hx (by omega)
    have h2 : 260 * x ^ (2 * j) / (m * (j.factorial : ℝ)) ≤ 260 / m * (x ^ s) ^ 2 := by
      have e : 260 * x ^ (2 * j) / (m * (j.factorial : ℝ)) = (260 * x ^ (2 * j) / m) / (j.factorial : ℝ) := by
        rw [div_div, mul_comm]
      have hA : 0 ≤ 260 * x ^ (2 * j) / m := by
        have : 0 ≤ x ^ (2 * j) := pow_nonneg (by linarith) _
        positivity
      have h3 : 260 * x ^ (2 * j) / m ≤ 260 * (x ^ s) ^ 2 / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hm.le
      rw [e]
      calc (260 * x ^ (2 * j) / m) / (j.factorial : ℝ) ≤ 260 * x ^ (2 * j) / m :=
            div_le_self hA hf
        _ ≤ 260 * (x ^ s) ^ 2 / m := h3
        _ = 260 / m * (x ^ s) ^ 2 := by ring
    calc Real.sqrt (260 * x ^ (2 * j) / (m * (j.factorial : ℝ)))
        ≤ Real.sqrt (260 / m * (x ^ s) ^ 2) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (260 / m) * x ^ s := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hxs]
  calc _ ≤ (#(Ico 1 s)) • (Real.sqrt (260 / m) * x ^ s) := sum_le_card_nsmul _ _ _ hterm
    _ ≤ s * (Real.sqrt (260 / m) * x ^ s) := by
        rw [nsmul_eq_mul, Nat.card_Ico]
        have h4 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
        have hp : 0 ≤ Real.sqrt (260 / m) * x ^ s := mul_nonneg (Real.sqrt_nonneg _) hxs
        exact mul_le_mul_of_nonneg_right h4 hp

/-- `M L exp(-L/12) → 0`. -/
private lemma ca_tendsto_lin_exp (M : ℝ) :
    Tendsto (fun L : ℝ => M * L * Real.exp (-(L / 12))) atTop (𝓝 0) := by
  have hx : Tendsto (fun L : ℝ => (L / 12) ^ 1 * Real.exp (-(L / 12))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 12))
  have := hx.const_mul (12 * M)
  rw [mul_zero] at this
  refine this.congr (fun L => ?_)
  simp only [pow_one]
  ring

/-- Generic decay: `(P log L + Q) * exp(K + (P log L + Q) * C * log L - L/6) → 0`. -/
private lemma ca_tendsto_H (P Q C K : ℝ) :
    Tendsto (fun L : ℝ => (P * Real.log L + Q) *
      Real.exp (K + (P * Real.log L + Q) * C * Real.log L - L / 6)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L ^ 1 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun L : ℝ => Real.log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h0 : Tendsto (fun L : ℝ => K / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  -- g L = (K + (P ℓ + Q) C ℓ) / L → 0
  have hg0 : Tendsto (fun L : ℝ => (K + (P * Real.log L + Q) * C * Real.log L) / L)
      atTop (𝓝 0) := by
    have := (h0.add ((h2.const_mul (P * C)).add (h1.const_mul (Q * C))))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun L => ?_)
    ring
  have hg : ∀ᶠ L : ℝ in atTop, (K + (P * Real.log L + Q) * C * Real.log L) / L < 1 / 12 :=
    (tendsto_order.1 hg0).2 (1 / 12) (by norm_num)
  have hL1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have hbound : ∀ᶠ L : ℝ in atTop,
      ‖(P * Real.log L + Q) * Real.exp (K + (P * Real.log L + Q) * C * Real.log L - L / 6)‖ ≤
        (|P| + |Q|) * L * Real.exp (-(L / 12)) := by
    filter_upwards [hL1, hg] with L hL hgL
    have hLpos : 0 < L := by linarith
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
    have hlL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hLpos
      linarith
    have hpre : |P * Real.log L + Q| ≤ (|P| + |Q|) * L := by
      have a1 : |P * Real.log L + Q| ≤ |P * Real.log L| + |Q| := abs_add_le _ _
      rw [abs_mul, abs_of_nonneg hl0] at a1
      have a2 : |P| * Real.log L ≤ |P| * L := mul_le_mul_of_nonneg_left hlL (abs_nonneg _)
      have a3 : |Q| ≤ |Q| * L := le_mul_of_one_le_right (abs_nonneg _) hL
      nlinarith [abs_nonneg P, abs_nonneg Q]
    have hE : K + (P * Real.log L + Q) * C * Real.log L - L / 6 ≤ -(L / 12) := by
      have := (div_lt_iff₀ hLpos).1 hgL
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hpre (Real.exp_le_exp.2 hE) (Real.exp_pos _).le
      (by positivity)
  exact squeeze_zero_norm' hbound (ca_tendsto_lin_exp _)


/-- Step for `roabp_params`: explicit choice `s = 8k`, `k = ⌈T⌉₊`, `T = (7 a log L + log(128/c))/log 2`. -/
private lemma ca_roabp_step (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (m : ℕ) (L : ℝ)
    (hL : L = Real.log ((m : ℝ) ^ 3)) (hm : 0 < (m : ℝ)) (hL1 : 1 ≤ L)
    (hT : 0 ≤ (7 * a * Real.log L + Real.log (128 / c)) / Real.log 2) :
    ∃ s : ℕ, ∑ j ∈ Ico 1 s, Real.sqrt (260 * (L ^ a) ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
        16 * (max 1 (1 * L ^ a)) ^ 7 * (1 / 2 : ℝ) ^ (s / 8) * 1 ≤
      (56 * a / Real.log 2 * Real.log L + (8 * Real.log (128 / c) / Real.log 2 + 8)) *
        Real.exp (Real.log 260 / 2 + (56 * a / Real.log 2 * Real.log L +
          (8 * Real.log (128 / c) / Real.log 2 + 8)) * a * Real.log L - L / 6) + c / 8 := by
  have hLpos : 0 < L := by linarith
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hx1 : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha.le
  have hxexp : L ^ a = Real.exp (Real.log L * a) := Real.rpow_def_of_pos hLpos a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc128 : 0 < 128 / c := by positivity
  -- the choice of k
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (7 * a * Real.log L + Real.log (128 / c)) / Real.log 2 :=
    ⟨_, rfl⟩
  rw [← hTdef] at hT
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈T⌉₊ := ⟨_, rfl⟩
  have hTk : T ≤ (k : ℝ) := by rw [hkdef]; exact Nat.le_ceil T
  have hkT : (k : ℝ) < T + 1 := by rw [hkdef]; exact Nat.ceil_lt_add_one hT
  refine ⟨8 * k, ?_⟩
  have h8 : 8 * k / 8 = k := Nat.mul_div_cancel_left k (by norm_num)
  rw [h8, one_mul, max_eq_right hx1]
  -- the power of two dominates x^7 * 128/c
  have hyT : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hTk
  rw [Real.rpow_natCast] at hyT
  have hTexp : (2 : ℝ) ^ T = Real.exp (7 * a * Real.log L) * (128 / c) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), hTdef]
    have e : Real.log 2 * ((7 * a * Real.log L + Real.log (128 / c)) / Real.log 2) =
        7 * a * Real.log L + Real.log (128 / c) := by field_simp
    rw [e, Real.exp_add, Real.exp_log hc128]
  have hx7 : (L ^ a) ^ 7 = Real.exp (7 * a * Real.log L) := by
    rw [hxexp, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hY : (L ^ a) ^ 7 * (128 / c) ≤ (2 : ℝ) ^ k := by
    rw [hx7, ← hTexp]; exact hyT
  have hYpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm3 : 16 * (L ^ a) ^ 7 * (1 / 2 : ℝ) ^ k ≤ c / 8 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ hYpos]
    have e : c * ((L ^ a) ^ 7 * (128 / c)) = (L ^ a) ^ 7 * 128 := by field_simp
    have := mul_le_mul_of_nonneg_left hY hc.le
    nlinarith
  -- the sum bound
  set Z := 56 * a / Real.log 2 * Real.log L + (8 * Real.log (128 / c) / Real.log 2 + 8) with hZdef
  have hZT : Z = 8 * T + 8 := by rw [hZdef, hTdef]; ring
  have hk8 : 8 * (k : ℝ) ≤ Z := by rw [hZT]; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hℓa : 0 ≤ Real.log L * a := mul_nonneg hℓ0 ha.le
  have hsqrt := ca_sqrt_div_eq (m : ℝ) hm
  rw [← hL] at hsqrt
  have hsumb := ca_sum_le (L ^ a) (m : ℝ) (8 * k) hx1 hm
  have hpow : (L ^ a) ^ (8 * k) = Real.exp (8 * (k : ℝ) * (Real.log L * a)) := by
    rw [hxexp, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hsqrt, hpow] at hsumb
  push_cast at hsumb
  have hE : 0 ≤ Real.exp (Real.log 260 / 2 - L / 6) := (Real.exp_pos _).le
  have hmain : 8 * (k : ℝ) * (Real.exp (Real.log 260 / 2 - L / 6) *
      Real.exp (8 * (k : ℝ) * (Real.log L * a))) ≤
      Z * (Real.exp (Real.log 260 / 2 - L / 6) * Real.exp (Z * (Real.log L * a))) := by
    refine mul_le_mul hk8 (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk8 hℓa)) hE) ?_ ?_
    · exact mul_nonneg hE (Real.exp_pos _).le
    · exact le_trans (by positivity) hk8
  have hEq : Real.exp (Real.log 260 / 2 + Z * a * Real.log L - L / 6) =
      Real.exp (Real.log 260 / 2 - L / 6) * Real.exp (Z * (Real.log L * a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq]
  linarith


private lemma ca_m_tendsto : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

/-- Exponent arithmetic in the third term of `ca_lift_step`. -/
private lemma ca_exponent_bound (a B κ L ℓ b : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hD : (7 * a + b) * ℓ ≤ L) :
    7 * (L * κ + ℓ * a) + (-((2 * B + 8 * κ + 2) * L) + b * ℓ) + L * (3 * B / 2) ≤ -L := by
  nlinarith [mul_nonneg hκ hL, mul_nonneg hB hL]

/-- Step for `lift_params`: with `s = ⌊L/(12 a log L)⌋₊`, the three estimates hold for every `k0`. -/
private lemma ca_lift_step (a B κ : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (m : ℕ) (L : ℝ) (b : ℕ)
    (hL : L = Real.log ((m : ℝ) ^ 3)) (hm : 0 < (m : ℝ)) (hL2 : 2 ≤ L)
    (hu : 1 ≤ 12 * a * Real.log L)
    (hD : (7 * a + b) * Real.log L ≤ L)
    (hb : 96 * a * (2 * B + 8 * κ + 2) ≤ b) (k0 : ℝ)
    (hk0le : k0 ≤ ((m : ℝ) ^ 3) ^ κ) :
    ∃ s : ℕ,
      ∑ j ∈ Ico 1 s, Real.sqrt (260 * (L ^ a) ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
        16 * (max 1 (k0 * L ^ a)) ^ 7 * (L ^ b)⁻¹ ^ (s / 8) *
          (Real.sqrt 2 * ((m : ℝ) ^ 3) ^ (3 * B / 2)) ≤
      Real.exp (Real.log 260 / 2) * L * Real.exp (-(L / 12)) + 4096 * Real.exp (-L) := by
  have hLpos : 0 < L := by linarith
  have hℓ : 0 < Real.log L := Real.log_pos (by linarith)
  have hℓ0 : 0 ≤ Real.log L := hℓ.le
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hx1 : 1 ≤ L ^ a := Real.one_le_rpow (by linarith) ha.le
  have hxexp : L ^ a = Real.exp (Real.log L * a) := Real.rpow_def_of_pos hLpos a
  -- the choice of s
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌊L / (12 * a * Real.log L)⌋₊ := ⟨_, rfl⟩
  have hu0 : 0 ≤ 12 * a * Real.log L := by linarith
  have hsfl : (s : ℝ) ≤ L / (12 * a * Real.log L) := by
    rw [hsdef]; exact Nat.floor_le (div_nonneg (by linarith) hu0)
  have hsfl2 : L / (12 * a * Real.log L) < (s : ℝ) + 1 := by
    rw [hsdef]; exact Nat.lt_floor_add_one _
  have hs_mul : (s : ℝ) * (12 * a * Real.log L) ≤ L := by
    have := mul_le_mul_of_nonneg_right hsfl hu0
    rwa [div_mul_cancel₀ _ (by linarith : (12 * a * Real.log L) ≠ 0)] at this
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsL : (s : ℝ) ≤ L := by nlinarith
  have hq : (s : ℝ) ≤ 8 * ((s / 8 : ℕ) : ℝ) + 7 := by
    have : s ≤ 8 * (s / 8) + 7 := by omega
    exact_mod_cast this
  refine ⟨s, ?_⟩
  -- the sum: all terms are at most exp(K) * exp(-L/12) * s
  have hsum := ca_sum_le (L ^ a) (m : ℝ) s hx1 hm
  have hsqrt := ca_sqrt_div_eq (m : ℝ) hm
  rw [← hL] at hsqrt
  have hpow : (L ^ a) ^ s = Real.exp ((s : ℝ) * (Real.log L * a)) := by
    rw [hxexp, ← Real.exp_natCast_mul]
  rw [hsqrt, hpow] at hsum
  have hsla : (s : ℝ) * (Real.log L * a) ≤ L / 12 := by nlinarith
  have hE1 : Real.exp (Real.log 260 / 2 - L / 6) * Real.exp ((s : ℝ) * (Real.log L * a)) ≤
      Real.exp (Real.log 260 / 2) * Real.exp (-(L / 12)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hterm1 : (s : ℝ) * (Real.exp (Real.log 260 / 2 - L / 6) * Real.exp ((s : ℝ) * (Real.log L * a)))
      ≤ Real.exp (Real.log 260 / 2) * L * Real.exp (-(L / 12)) := by
    have h := mul_le_mul hsL hE1 (by positivity) hLpos.le
    linarith [h]
  -- the third term
  have hκexp : ((m : ℝ) ^ 3) ^ κ = Real.exp (L * κ) := by
    rw [Real.rpow_def_of_pos hn, ← hL]
  have hYexp : ((m : ℝ) ^ 3) ^ (3 * B / 2) = Real.exp (L * (3 * B / 2)) := by
    rw [Real.rpow_def_of_pos hn, ← hL]
  rw [hκexp] at hk0le
  have hW : k0 * L ^ a ≤ Real.exp (L * κ + Real.log L * a) := by
    rw [hxexp, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hk0le (Real.exp_pos _).le
  have hWnn : 0 ≤ Real.exp (L * κ + Real.log L * a) := (Real.exp_pos _).le
  have hW1 : 1 ≤ Real.exp (L * κ + Real.log L * a) :=
    Real.one_le_exp (add_nonneg (mul_nonneg hLpos.le hκ) (mul_nonneg hℓ0 ha.le))
  have hMle : max 1 (k0 * L ^ a) ≤ 2 * Real.exp (L * κ + Real.log L * a) :=
    max_le (by linarith) (by linarith)
  have hM7 : (max 1 (k0 * L ^ a)) ^ 7 ≤ 128 * Real.exp (7 * (L * κ + Real.log L * a)) := by
    have h1 : (max 1 (k0 * L ^ a)) ^ 7 ≤ (2 * Real.exp (L * κ + Real.log L * a)) ^ 7 :=
      pow_le_pow_left₀ (by linarith [le_max_left 1 (k0 * L ^ a)]) hMle 7
    have h2 : (2 * Real.exp (L * κ + Real.log L * a)) ^ 7 =
        128 * Real.exp (7 * (L * κ + Real.log L * a)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      norm_num
    linarith
  have hLb : L ^ b = Real.exp ((b : ℝ) * Real.log L) := by
    conv_lhs => rw [← Real.exp_log hLpos]
    rw [← Real.exp_natCast_mul]
  have hinv : (L ^ b)⁻¹ = Real.exp (-((b : ℝ) * Real.log L)) := by
    rw [hLb, Real.exp_neg]
  have hpowq : (L ^ b)⁻¹ ^ (s / 8) = Real.exp (((s / 8 : ℕ) : ℝ) * (-((b : ℝ) * Real.log L))) := by
    rw [hinv, ← Real.exp_natCast_mul]
  -- the exponent bound with the choice of b
  have hupos : 0 < 12 * a * Real.log L := by linarith
  have hq' : L - 96 * a * Real.log L ≤ 96 * a * Real.log L * ((s / 8 : ℕ) : ℝ) := by
    have h1 : L < ((s : ℝ) + 1) * (12 * a * Real.log L) := by
      rwa [div_lt_iff₀ hupos] at hsfl2
    have h2 := mul_le_mul_of_nonneg_right hq hu0
    linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hC1 : (2 * B + 8 * κ + 2) * L - (b : ℝ) * Real.log L ≤
      ((s / 8 : ℕ) : ℝ) * ((b : ℝ) * Real.log L) := by
    have key : 96 * a * ((2 * B + 8 * κ + 2) * L - (b : ℝ) * Real.log L) ≤
        96 * a * (((s / 8 : ℕ) : ℝ) * ((b : ℝ) * Real.log L)) := by
      linarith [mul_le_mul_of_nonneg_right hb hLpos.le,
        mul_le_mul_of_nonneg_left hq' hb0]
    exact le_of_mul_le_mul_left key (by positivity)
  have hX : Real.exp (((s / 8 : ℕ) : ℝ) * (-((b : ℝ) * Real.log L))) ≤
      Real.exp (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) :=
    Real.exp_le_exp.2 (by linarith)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hterm3 : 16 * (max 1 (k0 * L ^ a)) ^ 7 * (L ^ b)⁻¹ ^ (s / 8) *
      (Real.sqrt 2 * ((m : ℝ) ^ 3) ^ (3 * B / 2)) ≤ 4096 * Real.exp (-L) := by
    rw [hpowq, hYexp]
    have hsqnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h1 : 16 * (max 1 (k0 * L ^ a)) ^ 7 *
        Real.exp (((s / 8 : ℕ) : ℝ) * (-((b : ℝ) * Real.log L))) ≤
        16 * (128 * Real.exp (7 * (L * κ + Real.log L * a))) *
          Real.exp (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM7 (by norm_num)) hX (Real.exp_pos _).le (by positivity)
    have h2 : Real.sqrt 2 * Real.exp (L * (3 * B / 2)) ≤ 2 * Real.exp (L * (3 * B / 2)) :=
      mul_le_mul_of_nonneg_right hs2 (Real.exp_pos _).le
    have hsplit : Real.exp (7 * (L * κ + Real.log L * a) +
        (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) + L * (3 * B / 2)) =
        Real.exp (7 * (L * κ + Real.log L * a)) *
          Real.exp (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) *
          Real.exp (L * (3 * B / 2)) := by
      simp only [Real.exp_add]
    have hstep1 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hstep2 : 16 * (128 * Real.exp (7 * (L * κ + Real.log L * a))) *
          Real.exp (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) *
          (2 * Real.exp (L * (3 * B / 2))) =
        4096 * Real.exp (7 * (L * κ + Real.log L * a) +
          (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) + L * (3 * B / 2)) := by
      rw [hsplit]
      ring
    have hstep3 : Real.exp (7 * (L * κ + Real.log L * a) +
          (-((2 * B + 8 * κ + 2) * L) + (b : ℝ) * Real.log L) + L * (3 * B / 2)) ≤ Real.exp (-L) := by
      exact Real.exp_le_exp.2 (ca_exponent_bound a B κ L (Real.log L) b hB hκ hLpos.le hD)
    rw [hstep2] at hstep1
    have := mul_le_mul_of_nonneg_left hstep3 (by norm_num : (0:ℝ) ≤ 4096)
    linarith
  linarith [hsum, hterm1, hterm3]


theorem roabp_params {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      1 ≤ Real.log ((m : ℝ) ^ 3) ^ a ∧
      ∃ s : ℕ,
        ∑ j ∈ Ico 1 s, Real.sqrt (260 * (Real.log ((m : ℝ) ^ 3) ^ a) ^ (2 * j) /
            ((m : ℝ) * (j.factorial : ℝ))) +
          16 * (max 1 (1 * Real.log ((m : ℝ) ^ 3) ^ a)) ^ 7 * (1 / 2 : ℝ) ^ (s / 8) * 1 ≤ c / 2 := by
  have hH := ca_tendsto_H (56 * a / Real.log 2) (8 * Real.log (128 / c) / Real.log 2 + 8) a
    (Real.log 260 / 2)
  have hHev := (tendsto_order.1 hH).2 (3 * c / 8) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTev : ∀ᶠ L : ℝ in atTop, 0 ≤ (7 * a * Real.log L + Real.log (128 / c)) / Real.log 2 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (|Real.log (128 / c)| / (7 * a))]
      with L hL
    have h1 : 7 * a * (|Real.log (128 / c)| / (7 * a)) = |Real.log (128 / c)| := by
      field_simp
    have h2 : 7 * a * (|Real.log (128 / c)| / (7 * a)) ≤ 7 * a * Real.log L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : -Real.log (128 / c) ≤ |Real.log (128 / c)| := neg_le_abs _
    apply div_nonneg _ hlog2.le
    linarith
  have hL1ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have hall := ca_m_tendsto.eventually (hL1ev.and (hTev.and hHev))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hall
  refine ⟨max N0 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hL1, hTm, hHm⟩ := hN0 m (le_trans (le_max_left _ _) hm)
  have hpow1 : 1 ≤ Real.log ((m : ℝ) ^ 3) ^ a := Real.one_le_rpow hL1 ha.le
  obtain ⟨s, hs⟩ := ca_roabp_step a c ha hc m _ rfl hmpos hL1 hTm
  exact ⟨hpow1, s, by linarith [hs, hHm]⟩




theorem lift_params {a B κ c : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc : 0 < c) :
    ∃ b N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      1 ≤ Real.log ((m : ℝ) ^ 3) ^ a ∧
      (Real.log ((m : ℝ) ^ 3) ^ b)⁻¹ ≤ 1 / 2 ∧
      ∀ k0 : ℝ, 0 < k0 → k0 ≤ ((m : ℝ) ^ 3) ^ κ →
        ∃ s : ℕ,
          ∑ j ∈ Ico 1 s, Real.sqrt (260 * (Real.log ((m : ℝ) ^ 3) ^ a) ^ (2 * j) /
              ((m : ℝ) * (j.factorial : ℝ))) +
            16 * (max 1 (k0 * Real.log ((m : ℝ) ^ 3) ^ a)) ^ 7 *
              (Real.log ((m : ℝ) ^ 3) ^ b)⁻¹ ^ (s / 8) *
                (Real.sqrt 2 * ((m : ℝ) ^ 3) ^ (3 * B / 2)) ≤ c / 2 := by
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = ⌈96 * a * (2 * B + 8 * κ + 2)⌉₊ := ⟨_, rfl⟩
  have hb : 96 * a * (2 * B + 8 * κ + 2) ≤ (b : ℝ) := by
    rw [hbdef]; exact Nat.le_ceil _
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hbpos; simp at hbpos
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hL2ev : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  have huev : ∀ᶠ L : ℝ in atTop, 1 ≤ 12 * a * Real.log L := by
    filter_upwards [hlog.eventually_ge_atTop (1 / (12 * a))] with L hL
    have h1 : 12 * a * (1 / (12 * a)) = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 12 * a)
    linarith
  have hDev : ∀ᶠ L : ℝ in atTop, (7 * a + b) * Real.log L ≤ L := by
    have h1 : Tendsto (fun L : ℝ => Real.log L ^ 1 / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hD1 : (0 : ℝ) < (7 * a + b) + 1 := by positivity
    filter_upwards [(tendsto_order.1 h1).2 (1 / ((7 * a + b) + 1)) (by positivity),
      eventually_gt_atTop (0 : ℝ), hlog.eventually_ge_atTop 0] with L hlt hLpos hℓ
    rw [pow_one, div_lt_div_iff₀ hLpos hD1] at hlt
    have hℓ0 : 0 ≤ Real.log L := hℓ
    nlinarith
  have hG1ev : ∀ᶠ L : ℝ in atTop,
      Real.exp (Real.log 260 / 2) * L * Real.exp (-(L / 12)) < c / 4 :=
    (tendsto_order.1 (ca_tendsto_lin_exp (Real.exp (Real.log 260 / 2)))).2 (c / 4) (by positivity)
  have hG3ev : ∀ᶠ L : ℝ in atTop, 4096 * Real.exp (-L) < c / 4 := by
    have h := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero)).2 (c / 16384) (by positivity)
    filter_upwards [h] with L hL
    linarith
  have hall := ca_m_tendsto.eventually (hL2ev.and (huev.and (hDev.and (hG1ev.and hG3ev))))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hall
  refine ⟨b, max N0 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hL2, hu, hD, hG1, hG3⟩ := hN0 m (le_trans (le_max_left _ _) hm)
  have hL1 : 1 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hpow1 : 1 ≤ Real.log ((m : ℝ) ^ 3) ^ a := Real.one_le_rpow hL1 ha.le
  have hinv : (Real.log ((m : ℝ) ^ 3) ^ b)⁻¹ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b :=
      le_trans hL2 (le_self_pow₀ hL1 hb0)
    calc (Real.log ((m : ℝ) ^ 3) ^ b)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  refine ⟨hpow1, hinv, fun k0 hk0 hk0le => ?_⟩
  obtain ⟨s, hs⟩ := ca_lift_step a B κ ha hB hκ m _ b rfl hmpos hL2 hu hD hb k0 hk0le
  exact ⟨s, by linarith [hs, hG1, hG3]⟩


end GwExponent.Algebra
