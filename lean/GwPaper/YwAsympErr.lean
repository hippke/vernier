-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs
import GwExponent.Algebra.YoChirpAsymp

/-!
# Yw: the error terms vanish at the parameter choice of `ywL`, `ywT`, `ywR` (package)

For `a > 1/2`, `c ≥ 0`, `ε > 0`, for all large `m` and every Gaussian amplitude `0 ≤ hG ≤ c √(log n)`, with
`h = (log n)^a` (`yoH a m`), `L = √(6 log log n)`, `t = ⌈4 log₂ log n⌉₊`, `r = ⌈log₂ n⌉₊ + 1`: `L ≥ 1`,
`√2 L hG ≤ h ≤ √n/2`, and the simulation, rotation and sign-map errors are `≤ ε`. part (5) (slow `1/log n` convergence of the table term; `√2 L hG ≤ h` from `m ≈ 10⁹` at
`a = 1`, `c = 1`).

Proof plan. Write `λ = log n → ∞`. `L² = 6 log λ` so `e^{-L²/2} = λ^{-3}` and `φ(L)² = λ^{-6}/(2π)`;
`4^t ≥ λ⁸` (`Nat.le_ceil`, `Real.rpow_logb`), `4^r ≥ 4 n²`. Then `4 ywTab · hG² ≤ 4 c² λ (12 λ^{-3} + 6π λ^{-2}/4
+ 12 L²/(4 n²)) → 0` and `4(e-2) hG⁴/n ≤ 4(e-2) c⁴ λ²/n → 0`; the rotation exponent `64 λ^{2a}/4^r + 4 λ^{4a}/n → 0`
(`(log x)^k / x → 0`: `Real.tendsto_pow_log_div_mul_add_atTop` or `isLittleO_log_rpow_atTop`); `½√(e^S - 1) ≤ ε`
once `S ≤ min(1, 2ε²)` (`Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free: `e^S - 1 ≤ 2S` for `S ≤ 1`,
`Real.exp_bound'` or `Real.add_one_le_exp` + convexity). `yoChirpErr2 m (yoH a m) ≤ ε` and `yoH a m ≤ √n/2`:
`yo_chirp_asymp` (YoChirpAsymp). `√2 L hG ≤ λ^a`: `√2 √(6 log λ) c √λ ≤ λ^a` for large `λ` since `a > 1/2`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw


private lemma yw_errfun_le {S ε : ℝ} (hε : 0 < ε) (h0 : 0 ≤ S) (h1 : S ≤ 1) (h2 : S ≤ 2 * ε ^ 2) :
    1 / 2 * Real.sqrt (Real.exp S - 1) ≤ ε := by
  refine (yo_errfun_small h0 h1).trans ?_
  calc Real.sqrt (S / 2) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = ε := Real.sqrt_sq hε.le

private lemma yw_exp_ge (x : ℝ) (hx : 0 ≤ x) : x ^ 3 ≤ 6 * Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 3
  norm_num [Nat.factorial] at this
  linarith

private lemma yw_tab_core (x n L : ℝ) (t r : ℕ) (hx : 2 ≤ x) (hn : n = Real.exp x)
    (hL2 : L ^ 2 = 6 * Real.log x) (hL1 : 1 ≤ L) (ht : x ^ 4 ≤ 2 ^ t) (hr : 2 * n ≤ 2 ^ r) :
    ywTab L t r ≤ 125 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hE : Real.exp (-(L ^ 2) / 2) = 1 / x ^ 3 := by
    rw [hL2, show -(6 * Real.log x) / 2 = -(((3 : ℕ) : ℝ) * Real.log x) by push_cast; ring,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hx0]
    simp
  have hn6 : x ^ 3 ≤ 6 * n := by rw [hn]; exact yw_exp_ge x hx0.le
  have hn1 : 1 ≤ n := by rw [hn]; exact Real.one_le_exp hx0.le
  have hnpos : 0 < n := by linarith
  have hlogx : Real.log x ≤ x := Real.log_le_self hx0.le
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  unfold ywTab
  rw [hE]
  -- term 1
  have h1 : 12 * (1 / x ^ 3) / L ^ 2 ≤ 12 / x ^ 2 := by
    have : 12 * (1 / x ^ 3) / L ^ 2 ≤ 12 * (1 / x ^ 3) := by
      apply div_le_self (by positivity); nlinarith
    refine this.trans ?_
    rw [show 12 * (1 / x ^ 3) = 12 / x ^ 3 by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  -- term 2
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (2 * Real.pi) with hsdef
  have hP : 0 < (2 : ℝ) ^ t := by positivity
  have h2a : 1 / ((2 : ℝ) ^ t * (2 * (1 / x ^ 3 / s))) ≤ s / (2 * x) := by
    have : 1 / ((2 : ℝ) ^ t * (2 * (1 / x ^ 3 / s))) = x ^ 3 * s / (2 * 2 ^ t) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 3 * s * (2 * x) = 2 * s * x ^ 4 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * s)]
  have h2b : (1 / ((2 : ℝ) ^ t * (2 * (1 / x ^ 3 / s)))) ^ 2 ≤ (s / (2 * x)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2a 2
  have h2c : (s / (2 * x)) ^ 2 = Real.pi / 2 / x ^ 2 := by
    rw [div_pow, hs2]; field_simp
  have h2 : 3 * (1 / ((2 : ℝ) ^ t * (2 * (1 / x ^ 3 / s)))) ^ 2 ≤ 5 / x ^ 2 := by
    rw [h2c] at h2b
    have : 3 * (Real.pi / 2 / x ^ 2) ≤ 5 / x ^ 2 := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_lt_d2]
    nlinarith
  -- term 3
  have hR : 4 * n ^ 2 ≤ ((2 : ℝ) ^ r) ^ 2 := by nlinarith
  have h3 : 3 * (L * 2 / 2 ^ r) ^ 2 ≤ 108 / x ^ 2 := by
    have e1 : 3 * (L * 2 / 2 ^ r) ^ 2 = 12 * L ^ 2 / ((2 : ℝ) ^ r) ^ 2 := by
      rw [div_pow, mul_pow]; ring
    rw [e1, hL2]
    have e2 : 12 * (6 * Real.log x) / ((2 : ℝ) ^ r) ^ 2 ≤ 12 * (6 * Real.log x) / (4 * n ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR
    refine e2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 18 * x * x ^ 2 ≤ 18 * (6 * n) := by nlinarith
    have hn2 : n ≤ n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlogx (by positivity : (0 : ℝ) ≤ 72 * x ^ 2),
      mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ 432)]
  have : 125 / x ^ 2 = 12 / x ^ 2 + 5 / x ^ 2 + 108 / x ^ 2 := by ring
  rw [this]
  linarith

private lemma yw_tab_le (n : ℝ) (hn : Real.exp 2 ≤ n) :
    ywTab (Real.sqrt (6 * Real.log (Real.log n))) ⌈4 * Real.logb 2 (Real.log n)⌉₊
      (⌈Real.logb 2 n⌉₊ + 1) ≤ 125 / Real.log n ^ 2 := by
  have hnpos : 0 < n := lt_of_lt_of_le (Real.exp_pos 2) hn
  have hx2 : 2 ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).mpr hn
  set x := Real.log n with hxdef
  have hx0 : 0 < x := by linarith
  have hnx : n = Real.exp x := (Real.exp_log hnpos).symm
  have hlog2 : 1 ≤ 6 * Real.log x := by
    have := Real.log_le_log (by norm_num) hx2
    have := Real.log_two_gt_d9
    linarith
  have hL2 : Real.sqrt (6 * Real.log x) ^ 2 = 6 * Real.log x := Real.sq_sqrt (by linarith)
  have hL1 : 1 ≤ Real.sqrt (6 * Real.log x) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht : x ^ 4 ≤ 2 ^ ⌈4 * Real.logb 2 x⌉₊ := by
    have h1 : (2 : ℝ) ^ (4 * Real.logb 2 x) ≤ (2 : ℝ) ^ ((⌈4 * Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    have h2 : (4 : ℝ) * Real.logb 2 x = Real.logb 2 (x ^ 4) := by
      rw [Real.logb_pow]; norm_num
    have h3 : (2 : ℝ) ^ (4 * Real.logb 2 x) = x ^ 4 := by
      rw [h2, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [h3] at h1
    exact h1
  have hr : 2 * n ≤ 2 ^ (⌈Real.logb 2 n⌉₊ + 1) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 n) ≤ (2 : ℝ) ^ ((⌈Real.logb 2 n⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hnpos] at h1
    rw [pow_succ]; linarith
  exact yw_tab_core x n _ _ _ hx2 hnx hL2 hL1 ht hr

private lemma yw_sim_le (m : ℕ) (hx : 2 ≤ Real.log ((m : ℝ) ^ 3)) (c : ℝ) (hG : ℝ)
    (hG0 : 0 ≤ hG) (hGc : hG ≤ c * Real.sqrt (Real.log ((m : ℝ) ^ 3))) {ε δ : ℝ} (hε : 0 < ε)
    (hδ1 : δ ≤ 1) (hδ2 : δ ≤ 2 * ε ^ 2) (hK : (24 * c ^ 4 + 500 * c ^ 2) / Real.log ((m : ℝ) ^ 3) ≤ δ) :
    ywChirpErrSim m hG (ywL m) (ywT m) (ywR m) ≤ ε := by
  set n : ℝ := (m : ℝ) ^ 3 with hn
  set x := Real.log n with hxdef
  have hx0 : 0 < x := by linarith
  have hnpos : 0 < n := by
    rcases (show 0 ≤ n by positivity).eq_or_lt with h | h
    · exfalso
      have : x = 0 := by rw [hxdef, ← h, Real.log_zero]
      linarith
    · exact h
  have hexp : Real.exp 2 ≤ n := (Real.le_log_iff_exp_le hnpos).mp hx
  have hnx : n = Real.exp x := (Real.exp_log hnpos).symm
  have hn6 : x ^ 3 ≤ 6 * n := by rw [hnx]; exact yw_exp_ge x hx0.le
  have htab := yw_tab_le n hexp
  have htab0 : 0 ≤ ywTab (ywL m) (ywT m) (ywR m) := by unfold ywTab; positivity
  have htab' : ywTab (ywL m) (ywT m) (ywR m) ≤ 125 / x ^ 2 := htab
  have hGsq : hG ^ 2 ≤ c ^ 2 * x := by
    have := pow_le_pow_left₀ hG0 hGc 2
    rw [mul_pow, Real.sq_sqrt hx0.le] at this
    exact this
  have hG4 : hG ^ 4 ≤ c ^ 4 * x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hGsq 2
    calc hG ^ 4 = (hG ^ 2) ^ 2 := by ring
      _ ≤ (c ^ 2 * x) ^ 2 := this
      _ = c ^ 4 * x ^ 2 := by ring
  have he1 : Real.exp 1 - 2 ≤ 1 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 ≤ Real.exp 1 - 2 := by linarith [Real.exp_one_gt_d9]
  have hA : 4 * (Real.exp 1 - 2) * hG ^ 4 / n ≤ 24 * c ^ 4 / x := by
    rw [div_le_div_iff₀ hnpos hx0]
    have h1 : 4 * (Real.exp 1 - 2) * hG ^ 4 ≤ 4 * (c ^ 4 * x ^ 2) := by
      have := mul_le_mul he1 hG4 (by positivity) (by norm_num)
      nlinarith [pow_nonneg hG0 4]
    have h2 : 4 * (c ^ 4 * x ^ 2) * x ≤ 24 * c ^ 4 * n := by
      nlinarith [mul_le_mul_of_nonneg_left hn6 (by positivity : (0 : ℝ) ≤ 4 * c ^ 4)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hx0.le]
  have hB : 4 * ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 ≤ 500 * c ^ 2 / x := by
    have h1 : ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 ≤ 125 / x ^ 2 * (c ^ 2 * x) :=
      mul_le_mul htab' hGsq (by positivity) (by positivity)
    have h2 : 125 / x ^ 2 * (c ^ 2 * x) = 125 * c ^ 2 / x := by field_simp
    have h3 : 4 * (125 * c ^ 2 / x) = 500 * c ^ 2 / x := by ring
    nlinarith
  have hS0 : 0 ≤ 4 * (Real.exp 1 - 2) * hG ^ 4 / n + 4 * ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 := by
    positivity
  have hS1 : 4 * (Real.exp 1 - 2) * hG ^ 4 / n + 4 * ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 ≤ δ := by
    refine le_trans ?_ hK
    have : (24 * c ^ 4 + 500 * c ^ 2) / x = 24 * c ^ 4 / x + 500 * c ^ 2 / x := by ring
    rw [this]; linarith
  unfold ywChirpErrSim
  rw [← hn]
  rw [show 4 * (Real.exp 1 - 2) * hG ^ 4 / n + 4 * ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 =
    4 * (Real.exp 1 - 2) * hG ^ 4 / n + 4 * ywTab (ywL m) (ywT m) (ywR m) * hG ^ 2 from rfl]
  exact yw_errfun_le hε hS0 (hS1.trans hδ1) (hS1.trans hδ2)

private lemma yw_rot_le (m : ℕ) (a : ℝ) (ha : 0 ≤ a) (hx : 2 ≤ Real.log ((m : ℝ) ^ 3)) (k : ℕ)
    (hk : a * 4 ≤ k) {ε δ : ℝ} (hε : 0 < ε) (hδ1 : δ ≤ 1) (hδ2 : δ ≤ 2 * ε ^ 2)
    (hK : 20 * (Real.log ((m : ℝ) ^ 3) ^ k / Real.exp (Real.log ((m : ℝ) ^ 3))) ≤ δ) :
    ywChirpErrRot m (yoH a m) (ywR m) ≤ ε := by
  set n : ℝ := (m : ℝ) ^ 3 with hn
  set x := Real.log n with hxdef
  have hx0 : 0 < x := by linarith
  have hnpos : 0 < n := by
    rcases (show 0 ≤ n by positivity).eq_or_lt with h | h
    · exfalso
      have : x = 0 := by rw [hxdef, ← h, Real.log_zero]
      linarith
    · exact h
  have hnx : n = Real.exp x := (Real.exp_log hnpos).symm
  have hn1 : 1 ≤ n := by rw [hnx]; exact Real.one_le_exp hx0.le
  have hr : 2 * n ≤ 2 ^ ywR m := by
    unfold ywR
    have h1 : (2 : ℝ) ^ (Real.logb 2 n) ≤ (2 : ℝ) ^ ((⌈Real.logb 2 n⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hnpos] at h1
    rw [pow_succ]; linarith
  have h4r : 4 * n ^ 2 ≤ (4 : ℝ) ^ ywR m := by
    have : (4 : ℝ) ^ ywR m = ((2 : ℝ) ^ ywR m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; nlinarith
  have hh1 : 1 ≤ yoH a m := Real.one_le_rpow (by linarith) ha
  have hh4 : yoH a m ^ 4 ≤ x ^ k := by
    have e1 : yoH a m ^ 4 = x ^ (a * 4) := by
      unfold yoH
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      simp only [Nat.cast_ofNat]
      rfl
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hk
  have hh2 : yoH a m ^ 2 ≤ yoH a m ^ 4 := pow_le_pow_right₀ hh1 (by norm_num)
  have hS0 : 0 ≤ 64 / (4 : ℝ) ^ ywR m * yoH a m ^ 2 + 4 * yoH a m ^ 4 / n := by positivity
  have hA : 64 / (4 : ℝ) ^ ywR m * yoH a m ^ 2 ≤ 16 * yoH a m ^ 4 / n := by
    have h1 : 64 / (4 : ℝ) ^ ywR m ≤ 64 / (4 * n ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h4r
    have h2 : 64 / (4 * n ^ 2) * yoH a m ^ 2 ≤ 16 * yoH a m ^ 4 / n := by
      rw [show 64 / (4 * n ^ 2) * yoH a m ^ 2 = 16 * yoH a m ^ 2 / n ^ 2 by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) hnpos]
      have : 16 * yoH a m ^ 2 * n ≤ 16 * yoH a m ^ 4 * n ^ 2 := by
        have h3 : yoH a m ^ 2 ≤ yoH a m ^ 4 * n := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ yoH a m) 4]
        nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hS1 : 64 / (4 : ℝ) ^ ywR m * yoH a m ^ 2 + 4 * yoH a m ^ 4 / n ≤ δ := by
    refine le_trans ?_ hK
    have e : 20 * (x ^ k / Real.exp x) = 20 * x ^ k / n := by rw [← hnx]; ring
    rw [e]
    have : 4 * yoH a m ^ 4 / n + 16 * yoH a m ^ 4 / n = 20 * yoH a m ^ 4 / n := by ring
    have h5 : 20 * yoH a m ^ 4 / n ≤ 20 * x ^ k / n :=
      div_le_div_of_nonneg_right (by linarith) hnpos.le
    linarith
  unfold ywChirpErrRot
  rw [← hn]
  exact yw_errfun_le hε hS0 (hS1.trans hδ1) (hS1.trans hδ2)

theorem yw_asymp_err (a : ℝ) (ha : 1 / 2 < a) (c : ℝ) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ hG : ℝ, 0 ≤ hG → hG ≤ c * Real.sqrt (Real.log ((m : ℝ) ^ 3)) →
      1 ≤ ywL m ∧ Real.sqrt 2 * ywL m * hG ≤ yoH a m ∧ 0 < yoH a m ∧
        yoH a m ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 ∧
        ywChirpErrSim m hG (ywL m) (ywT m) (ywR m) ≤ ε ∧ ywChirpErrRot m (yoH a m) (ywR m) ≤ ε ∧
        yoChirpErr2 m (yoH a m) ≤ ε := by
  obtain ⟨M0, hM0⟩ := yo_chirp_asymp a (by linarith) hε
  set k : ℕ := ⌈a * 4⌉₊ with hk
  set δ : ℝ := min 1 (2 * ε ^ 2) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  set K : ℝ := 24 * c ^ 4 + 500 * c ^ 2 with hKdef
  have hs : 0 < 2 * a - 1 := by linarith
  have ev : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 12 * c ^ 2 * Real.log x ≤ x ^ (2 * a - 1) ∧ K / x ≤ δ ∧
      20 * (x ^ k / Real.exp x) ≤ δ := by
    have e1 := eventually_ge_atTop (2 : ℝ)
    have e2 : ∀ᶠ x : ℝ in atTop, 12 * c ^ 2 * Real.log x ≤ x ^ (2 * a - 1) := by
      have := (isLittleO_log_rpow_atTop hs).bound (by positivity : (0 : ℝ) < 1 / (12 * c ^ 2 + 1))
      filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hp : 0 ≤ x ^ (2 * a - 1) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
      have h1 : (12 * c ^ 2 + 1) * Real.log x ≤ x ^ (2 * a - 1) := by
        have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 12 * c ^ 2 + 1)
        calc (12 * c ^ 2 + 1) * Real.log x ≤ (12 * c ^ 2 + 1) * (1 / (12 * c ^ 2 + 1) * x ^ (2 * a - 1)) := this
          _ = x ^ (2 * a - 1) := by field_simp
      nlinarith
    have e3 : ∀ᶠ x : ℝ in atTop, K / x ≤ δ :=
      (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds hδpos)
    have e4 : ∀ᶠ x : ℝ in atTop, 20 * (x ^ k / Real.exp x) ≤ δ := by
      have h := ((Real.isLittleO_pow_exp_atTop (n := k)).tendsto_div_nhds_zero).const_mul 20
      exact h.eventually (ge_mem_nhds (by linarith))
    exact e1.and (e2.and (e3.and e4))
  obtain ⟨X, hX⟩ := eventually_atTop.mp ev
  have hn : Tendsto (fun m : ℕ => (m : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop X)
  refine ⟨max M0 M1, fun m hm hG hG0 hGc => ?_⟩
  have hm0 : M0 ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : M1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hL1, hh0, hhn, -, hE2⟩ := hM0 m hm0
  obtain ⟨hx2, hlogc, hKδ, hrot⟩ := hX _ (hM1 m hm1)
  set x := Real.log ((m : ℝ) ^ 3) with hxdef
  have hx0 : 0 < x := by linarith
  have hnpos : 0 < (m : ℝ) ^ 3 := by
    rcases (show 0 ≤ (m : ℝ) ^ 3 by positivity).eq_or_lt with h | h
    · exfalso
      have : x = 0 := by rw [hxdef, ← h, Real.log_zero]
      linarith
    · exact h
  have hypos : 0 < yoH a m := Real.rpow_pos_of_pos hx0 _
  have hLsq : ywL m ^ 2 = 6 * Real.log x := by
    unfold ywL; exact Real.sq_sqrt (by
      have := Real.log_le_log (by norm_num) hx2
      have := Real.log_two_gt_d9
      linarith)
  have hL1' : 1 ≤ ywL m := by
    unfold ywL
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    refine Real.sqrt_le_sqrt ?_
    have := Real.log_le_log (by norm_num) hx2
    have := Real.log_two_gt_d9
    linarith
  refine ⟨hL1', ?_, hypos, hhn, ?_, ?_, hE2⟩
  · -- √2 L hG ≤ h
    have hsq : (Real.sqrt 2 * ywL m * hG) ^ 2 ≤ yoH a m ^ 2 := by
      have e1 : (Real.sqrt 2 * ywL m * hG) ^ 2 = 12 * Real.log x * hG ^ 2 := by
        rw [mul_pow, mul_pow, hLsq, Real.sq_sqrt (by norm_num)]; ring
      have hGsq : hG ^ 2 ≤ c ^ 2 * x := by
        have := pow_le_pow_left₀ hG0 hGc 2
        rw [mul_pow, Real.sq_sqrt hx0.le] at this
        exact this
      have e2 : yoH a m ^ 2 = x ^ (2 * a) := by
        unfold yoH
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        simp only [Nat.cast_ofNat]
        rw [mul_comm]
      have e3 : x ^ (2 * a) = x * x ^ (2 * a - 1) := by
        rw [← Real.rpow_one_add' hx0.le (by linarith)]; ring_nf
      rw [e1, e2, e3]
      have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      calc 12 * Real.log x * hG ^ 2 ≤ 12 * Real.log x * (c ^ 2 * x) :=
            mul_le_mul_of_nonneg_left hGsq (by positivity)
        _ = x * (12 * c ^ 2 * Real.log x) := by ring
        _ ≤ x * x ^ (2 * a - 1) := mul_le_mul_of_nonneg_left hlogc hx0.le
    exact (pow_le_pow_iff_left₀ (by positivity) hypos.le (by norm_num)).mp hsq
  · exact yw_sim_le m hx2 c hG hG0 hGc hε (min_le_left _ _) (min_le_right _ _) hKδ
  · exact yw_rot_le m a (by linarith) hx2 k (Nat.le_ceil _) hε (min_le_left _ _) (min_le_right _ _) hrot

end GwPaper.Yw
