-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircJcrit

/-!
# Size of `J_crit` in the regime `h = L^a`, `a > 1/2` (package `CircJBounds`)

LOWER sect. 0: for `a > 1/2`, `J_crit = (2 + o(1)) L / ((2a - 1) log L)`. Used here only in the weak form
`K ≤ J_crit ≤ δ L` for every fixed `K` and `δ > 0` and all large `m` (`L = log m³`, `h = hPow a m = L^a`).

Proof plan.
1. `Jcrit_le_of`: `Nat.sInf_le` (`k ∈ {j | 1 ≤ lamJ m h j}`).
2. `le_Jcrit_of`: by contradiction: if `Jcrit < K`, `Nat.sInf_mem` (set nonempty by `hex`) gives
   `1 ≤ λ_{Jcrit}`, contradicting `hsmall`.
3. `lamJ_small_eventually`: for `j < K` and `L ≥ 1` (so `h ≥ 1`): `λ_j ≤ h^{2j} / m⁶ ≤ h^{2K} / m⁶`
   (`Nat.factorial_pos`, `pow_le_pow_right₀`), and `h^{2K} = L^{2aK} = (3 log m)^{2aK} < m⁶` for large `m`
   (`Real.isLittleO_log_rpow_atTop` or `Real.tendsto_pow_log_div_mul_add_atTop`: `(log x)^p / x → 0`;
   extract `N0` from `Filter.eventually_atTop`).
4. `lamJ_large_eventually`: `k = ⌈δ L⌉₊`. Need `h^{2k} ≥ k! m⁶`. Use `k! ≤ k^k` (`Nat.factorial_le_pow`), so it
   suffices that `(h²/k)^k ≥ e^{2L} = m⁶` (`Real.exp_log`, `m ≥ 1`), i.e. `k log(h²/k) ≥ 2L` (`Real.log_pow`,
   `Real.exp_le_exp`, `Real.log_le_log_iff`). With `δL ≤ k ≤ δL + 1 ≤ 2δL` (for `δL ≥ 1`) and `h² = L^{2a}`:
   `log(h²/k) ≥ (2a - 1) log L - log(2δ)`, so `k log(h²/k) ≥ δ L ((2a-1) log L - log(2δ)) ≥ 2L` once
   `log L ≥ (2/δ + log(2δ)) / (2a - 1)` (and `L ≥ 1/δ`), true for large `m` (`Real.tendsto_log_atTop`,
   composed with `L = 3 log m → ∞`).
5. `Jcrit_bounds`: steps 1-4 (`max` of the thresholds); the cast `(⌈δL⌉₊ : ℝ) ≤ δL + 1` is absorbed by applying
   step 4 with `δ/2` and `L ≥ 2/δ`.
-/

open Finset

namespace GwExponent.Algebra

/-- If `λ_k ≥ 1` then the critical degree is at most `k` (minimality of `sInf`). -/
theorem Jcrit_le_of {m : ℕ} {h : ℝ} {k : ℕ} (hk : 1 ≤ lamJ m h k) : Jcrit m h ≤ k := by
  exact Nat.sInf_le (s := {j : ℕ | 1 ≤ lamJ m h j}) hk

/-- If `λ_j < 1` for all `j < K` and some `λ_k ≥ 1`, then `J_crit ≥ K`. -/
theorem le_Jcrit_of {m : ℕ} {h : ℝ} {K : ℕ} (hsmall : ∀ j < K, lamJ m h j < 1)
    (hex : ∃ k, 1 ≤ lamJ m h k) : K ≤ Jcrit m h := by
  by_contra hlt
  have hlt' : Jcrit m h < K := not_le.1 hlt
  have hmem : Jcrit m h ∈ {j : ℕ | 1 ≤ lamJ m h j} :=
    Nat.sInf_mem (s := {j : ℕ | 1 ≤ lamJ m h j}) hex
  exact absurd (show 1 ≤ lamJ m h (Jcrit m h) from hmem) (not_le.2 (hsmall _ hlt'))

/-- `1 ≤ log 3`, hence `log m ≥ 1` for real `m ≥ 3`. -/
private lemma one_le_log_of_three_le {m : ℝ} (hm : 3 ≤ m) : 1 ≤ Real.log m := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  exact h3.trans (Real.log_le_log (by norm_num) hm)

/-- For `h = L^a` with `L = log m³`, all `λ_j` with `j < K` tend to `0`: `h^{2K} ≤ L^N ≪ m⁶`
for a natural `N = ⌈a⌉₊ · 2K`, because `(log x)^N / x → 0`. -/
theorem lamJ_small_eventually {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ j < K, lamJ m (hPow a m) j < 1 := by
  set c : ℕ := ⌈a⌉₊ with hc
  set N : ℕ := c * (2 * K) with hN
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log x ^ N / (1 * x + 0)) Filter.atTop
      (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  have hm6 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 6) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (6 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ :=
    Filter.eventually_atTop.1 ((hlim.comp hm6).eventually (gt_mem_nhds one_pos))
  refine ⟨max N1 3, fun m hm j hj => ?_⟩
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hm3' : 3 ≤ m := le_trans (le_max_right _ _) hm
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3'
  have hm0 : (0 : ℝ) < m := by linarith
  have hm6pos : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm0 6
  have hlog1 : 1 ≤ Real.log (m : ℝ) := one_le_log_of_three_le hm3
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hL
  have hLeq : L = 3 * Real.log m := by rw [hL, Real.log_pow]; norm_num
  have hL1 : 1 ≤ L := by rw [hLeq]; linarith
  have hL0 : 0 < L := by linarith
  have hh1 : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha.le
  have hac : L ^ a ≤ L ^ c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil a)
  have hhK : (L ^ a) ^ (2 * K) ≤ L ^ N := by
    rw [hN, pow_mul L c (2 * K)]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hL0 a).le hac _
  have hLN : L ^ N ≤ (Real.log ((m : ℝ) ^ 6)) ^ N := by
    have hle : L ≤ Real.log ((m : ℝ) ^ 6) := by
      rw [Real.log_pow]; push_cast; linarith
    exact pow_le_pow_left₀ hL0.le hle N
  have hsm : Real.log ((m : ℝ) ^ 6) ^ N / (1 * (m : ℝ) ^ 6 + 0) < 1 := hN1 m hmN1
  rw [one_mul, add_zero] at hsm
  have hsm' : Real.log ((m : ℝ) ^ 6) ^ N < (m : ℝ) ^ 6 := (div_lt_one hm6pos).1 hsm
  have hK : (L ^ a) ^ (2 * K) < (m : ℝ) ^ 6 := lt_of_le_of_lt (hhK.trans hLN) hsm'
  have hjK : (L ^ a) ^ (2 * j) ≤ (L ^ a) ^ (2 * K) := pow_le_pow_right₀ hh1 (by omega)
  have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  show (L ^ a) ^ (2 * j) / ((j.factorial : ℝ) * (m : ℝ) ^ 6) < 1
  rw [div_lt_one (mul_pos (by linarith) hm6pos)]
  exact lt_of_le_of_lt hjK (hK.trans_le (le_mul_of_one_le_left hm6pos.le hfac1))

/-- For `a > 1/2` and `k = ⌈δ L⌉` with `L = log m³`: `λ_k ≥ 1`, because
`k! m⁶ ≤ k^k m⁶ ≤ (L^a)^{2k}` reduces to `k log k + 2L ≤ 2k a log L`, which holds since
`k ≥ δL`, `k ≤ 2δL` and `(2a-1) log L ≥ 2/δ + log(2δ)` for large `L`. -/
theorem lamJ_large_eventually {a : ℝ} (ha : 1 / 2 < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 1 ≤ lamJ m (hPow a m) ⌈δ * Real.log ((m : ℝ) ^ 3)⌉₊ := by
  have h2a : 0 < 2 * a - 1 := by linarith
  have h2a' : 2 * a - 1 ≠ 0 := h2a.ne'
  set c0 : ℝ := (2 / δ + Real.log (2 * δ)) / (2 * a - 1) with hc0
  set T : ℝ := max (1 / δ) (Real.exp c0) with hT
  have hT0 : 0 < T := lt_of_lt_of_le (one_div_pos.2 hδ) (le_max_left _ _)
  refine ⟨⌈Real.exp (T / 3)⌉₊, fun m hm => ?_⟩
  have hexp : Real.exp (T / 3) ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogm : T / 3 ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hL
  have hLeq : L = 3 * Real.log m := by rw [hL, Real.log_pow]; norm_num
  have hLT : T ≤ L := by rw [hLeq]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hT0 hLT
  have hδL : 1 ≤ δ * L := by
    have h1 : 1 / δ ≤ L := le_trans (le_max_left _ _) hLT
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hlogL : c0 ≤ Real.log L := by
    have hexpL : Real.exp c0 ≤ L := le_trans (le_max_right _ _) hLT
    have := Real.log_le_log (Real.exp_pos _) hexpL
    rwa [Real.log_exp] at this
  have hcprod : (2 * a - 1) * c0 = 2 / δ + Real.log (2 * δ) := by
    rw [hc0]; field_simp
  have hBlog : 2 / δ + Real.log (2 * δ) ≤ (2 * a - 1) * Real.log L := by
    have := mul_le_mul_of_nonneg_left hlogL h2a.le
    linarith
  set k : ℕ := ⌈δ * L⌉₊ with hk
  have hk1 : δ * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < δ * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : (0 : ℝ) ≤ k := hkpos.le
  have hk2δL : (k : ℝ) ≤ 2 * δ * L := by linarith
  have hlogk : Real.log k ≤ Real.log (2 * δ) + Real.log L := by
    have h1 := Real.log_le_log hkpos hk2δL
    rwa [Real.log_mul (mul_pos two_pos hδ).ne' hL0.ne'] at h1
  have hB : 2 / δ ≤ (2 * a - 1) * Real.log L - Real.log (2 * δ) := by linarith
  have hkB : δ * L * (2 / δ) ≤ (k : ℝ) * ((2 * a - 1) * Real.log L - Real.log (2 * δ)) :=
    mul_le_mul hk1 hB (div_nonneg (by norm_num) hδ.le) hk0
  have e2 : δ * L * (2 / δ) = 2 * L := by field_simp
  have hA : (k : ℝ) * Real.log k ≤ (k : ℝ) * (Real.log (2 * δ) + Real.log L) :=
    mul_le_mul_of_nonneg_left hlogk hk0
  have hfinal : (k : ℝ) * Real.log k + 2 * L ≤ (k : ℝ) * (2 * (a * Real.log L)) := by
    nlinarith [hA, hkB, e2]
  have hlogpow : Real.log ((k : ℝ) ^ k * (m : ℝ) ^ 6) = k * Real.log k + 2 * L := by
    rw [Real.log_mul (pow_pos hkpos k).ne' (pow_pos hm0 6).ne', Real.log_pow, Real.log_pow,
      hLeq]
    push_cast
    ring
  have hlogh : Real.log ((L ^ a) ^ (2 * k)) = 2 * k * (a * Real.log L) := by
    rw [Real.log_pow, Real.log_rpow hL0]
    push_cast
    ring
  have key : (k : ℝ) ^ k * (m : ℝ) ^ 6 ≤ (L ^ a) ^ (2 * k) := by
    refine (Real.log_le_log_iff (mul_pos (pow_pos hkpos k) (pow_pos hm0 6))
      (pow_pos (Real.rpow_pos_of_pos hL0 a) _)).1 ?_
    rw [hlogpow, hlogh]
    linarith [hfinal]
  have hfac : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  show 1 ≤ (L ^ a) ^ (2 * k) / ((k.factorial : ℝ) * (m : ℝ) ^ 6)
  rw [le_div_iff₀ (mul_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos hm0 6)), one_mul]
  exact (mul_le_mul_of_nonneg_right hfac (pow_nonneg hm0.le 6)).trans key

/-- Two-sided weak bounds `K ≤ J_crit ≤ δ L` for all large `m` (`L = log m³`, `h = L^a`). -/
theorem Jcrit_bounds {a : ℝ} (ha : 1 / 2 < a) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      K ≤ Jcrit m (hPow a m) ∧ (Jcrit m (hPow a m) : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) := by
  obtain ⟨N1, hN1⟩ := lamJ_small_eventually (by linarith : (0 : ℝ) < a) K
  obtain ⟨N2, hN2⟩ := lamJ_large_eventually ha (half_pos hδ)
  refine ⟨max (max N1 N2) ⌈Real.exp (2 / δ)⌉₊, fun m hm => ?_⟩
  have hm1 : N1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : N2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : ⌈Real.exp (2 / δ)⌉₊ ≤ m := le_trans (le_max_right _ _) hm
  have hexp : Real.exp (2 / δ) ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm3)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogm : 2 / δ ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have h0 : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hL
  have hLeq : L = 3 * Real.log m := by rw [hL, Real.log_pow]; norm_num
  have hL2 : 2 / δ ≤ L := by rw [hLeq]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hδL : 2 ≤ δ * L := by
    have h1 := (div_le_iff₀ hδ).1 hL2
    linarith
  have hlow : K ≤ Jcrit m (hPow a m) := le_Jcrit_of (hN1 m hm1) ⟨_, hN2 m hm2⟩
  have hup : Jcrit m (hPow a m) ≤ ⌈δ / 2 * L⌉₊ := Jcrit_le_of (hN2 m hm2)
  have hup' : (Jcrit m (hPow a m) : ℝ) ≤ ((⌈δ / 2 * L⌉₊ : ℕ) : ℝ) := by exact_mod_cast hup
  have hceil : ((⌈δ / 2 * L⌉₊ : ℕ) : ℝ) < δ / 2 * L + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (half_pos hδ).le hL0)
  exact ⟨hlow, by linarith⟩

end GwExponent.Algebra
