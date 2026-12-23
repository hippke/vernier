-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoProdExp

/-!
# Both errors vanish at polylogarithmic amplitude (package `YoChirpAsymp`, part Yo)

Statement. For every exponent `a ≥ 0` and `ε > 0` there is `M` such that for all `m ≥ M`, with `n = m³`,
`h = yoH a m = (log n)^a` and `L = yoL m = 2 √(log n)`:
`1 ≤ L`, `0 ≤ h ≤ √n/2`, `yoChirpErr1 m h L ≤ ε` and `yoChirpErr2 m h ≤ ε`.
(BOOLEAN.md: "h = (log n)^a ... n sufficiently large"; ONE_BIT.md `L = √(C₁ log(nD))`.)

Proof plan. Write `ℓ = log n` (`n = (m:ℝ)³ → ∞`, `ℓ → ∞`: `Real.tendsto_log_atTop.comp`, `tendsto_natCast_atTop_atTop`,
`tendsto_pow_atTop`). Then `L² = 4ℓ`, `L⁴ = 16ℓ²` (`Real.sq_sqrt`, `ℓ ≥ 0`), `exp(-L²/2) = exp(-2ℓ) = n⁻²`
(`Real.exp_log`, `Real.exp_neg`, `Real.rpow_natCast`). The exponent of `yoChirpErr1` is
`2(2(e-2) ℓ^{4a}/(16 ℓ² n) + 8 ℓ^{2a}/(16 ℓ² n²)) ≤ C ℓ^{4a}/n` for `ℓ ≥ 1` and the exponent of `yoChirpErr2` is
`π²/108 · ℓ^{6a}/n²`; both `→ 0` by `(log x)^b / x → 0`
(`Real.isLittleO_log_rpow_rpow_atTop` or `Real.tendsto_pow_log_div_mul_add_atTop`, applied with `x = n`).
Then `yo_errfun_small` (for exponent `S ≤ 1`: error `≤ √(S/2)`) and `Real.sqrt` small: choose `M` from
`Filter.eventually_atTop` for the four conditions (`Filter.Eventually.and`); `h ≤ √n/2` from `ℓ^a / √n → 0`
(same lemma with `x = n`, exponent `1/2`); `1 ≤ L` from `ℓ ≥ 1/4`; `0 ≤ h` from `Real.rpow_nonneg` (`ℓ ≥ 0`
for `m ≥ 1`).
-/

open Filter

namespace GwExponent.Algebra

/-- Algebraic core: if `ℓ = log n ≥ 1`, `n ≥ 1`, `w = h ≥ 1` and `h⁶ ≤ δ n` with `δ ≤ min(1/4, ε²)`,
all five conclusions hold. -/
private lemma core {m : ℕ} {ε δ w : ℝ} (hε : 0 < ε) (hδ1 : δ ≤ 1 / 4) (hδε : δ ≤ ε ^ 2)
    (hδ0 : 0 ≤ δ) (hn : 1 ≤ (m : ℝ) ^ 3) (hℓ : 1 ≤ Real.log ((m : ℝ) ^ 3)) (hw : 1 ≤ w)
    (hw6 : w ^ 6 ≤ δ * (m : ℝ) ^ 3) (hLdef : yoL m = 2 * Real.sqrt (Real.log ((m : ℝ) ^ 3))) :
    1 ≤ yoL m ∧ 0 ≤ w ∧ w ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 ∧
      yoChirpErr1 m w (yoL m) ≤ ε ∧ yoChirpErr2 m w ≤ ε := by
  set n : ℝ := (m : ℝ) ^ 3 with hn_def
  set ℓ : ℝ := Real.log n with hℓ_def
  have hnpos : 0 < n := by linarith
  have hsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ℓ := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hℓ
  have hL : 1 ≤ yoL m := by rw [hLdef]; linarith
  have hL2 : yoL m ^ 2 = 4 * ℓ := by rw [hLdef]; nlinarith [hsq]
  have hL4 : yoL m ^ 4 = 16 * ℓ ^ 2 := by
    have : yoL m ^ 4 = (yoL m ^ 2) ^ 2 := by ring
    rw [this, hL2]; ring
  have hw2 : w ^ 2 ≤ w ^ 6 := pow_le_pow_right₀ hw (by norm_num)
  have hw4 : w ^ 4 ≤ w ^ 6 := pow_le_pow_right₀ hw (by norm_num)
  have hw2n : w ^ 2 ≤ n / 4 := by nlinarith
  -- the common bound `w⁶ / n ≤ δ`
  have hq : w ^ 6 / n ≤ δ := by rw [div_le_iff₀ hnpos]; linarith
  have hexp : Real.exp (-(yoL m ^ 2) / 2) ≤ 1 / n := by
    have : -(yoL m ^ 2) / 2 = -(2 * ℓ) := by rw [hL2]; ring
    rw [this, Real.exp_neg, show 2 * ℓ = ℓ + ℓ by ring, Real.exp_add, hℓ_def, Real.exp_log hnpos]
    rw [one_div]
    apply inv_anti₀ hnpos
    nlinarith
  have hexp0 : 0 ≤ Real.exp (-(yoL m ^ 2) / 2) := (Real.exp_pos _).le
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he2 : 2 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hL4pos : 0 < yoL m ^ 4 := by positivity
  -- exponent of `yoChirpErr1`
  have hS1_le : 2 * (2 * (Real.exp 1 - 2) * w ^ 4 / (yoL m ^ 4 * n) +
      8 * Real.exp (-(yoL m ^ 2) / 2) * w ^ 2 / yoL m ^ 4) ≤ 2 * δ := by
    have hA : 2 * (Real.exp 1 - 2) * w ^ 4 / (yoL m ^ 4 * n) ≤ w ^ 6 / n / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h16 : 16 ≤ yoL m ^ 4 := by rw [hL4]; nlinarith
      have : 0 ≤ w ^ 4 := by positivity
      have h1 : 2 * (Real.exp 1 - 2) * w ^ 4 ≤ 2 * w ^ 6 := by nlinarith
      calc 2 * (Real.exp 1 - 2) * w ^ 4 ≤ 2 * w ^ 6 := h1
        _ ≤ w ^ 6 / n / 8 * (yoL m ^ 4 * n) := by
          have : w ^ 6 / n / 8 * (yoL m ^ 4 * n) = w ^ 6 * yoL m ^ 4 / 8 := by
            field_simp
          rw [this]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ w) 6]
    have hB : 8 * Real.exp (-(yoL m ^ 2) / 2) * w ^ 2 / yoL m ^ 4 ≤ w ^ 6 / n / 2 := by
      rw [div_le_iff₀ hL4pos]
      have h16 : 16 ≤ yoL m ^ 4 := by rw [hL4]; nlinarith
      have h1 : Real.exp (-(yoL m ^ 2) / 2) * w ^ 2 ≤ 1 / n * w ^ 6 := by
        apply mul_le_mul hexp hw2 (by positivity) (by positivity)
      have : w ^ 6 / n / 2 * yoL m ^ 4 ≥ w ^ 6 / n / 2 * 16 :=
        mul_le_mul_of_nonneg_left h16 (by positivity)
      have hh : 1 / n * w ^ 6 = w ^ 6 / n := by ring
      nlinarith
    linarith
  have hS1_0 : 0 ≤ 2 * (2 * (Real.exp 1 - 2) * w ^ 4 / (yoL m ^ 4 * n) +
      8 * Real.exp (-(yoL m ^ 2) / 2) * w ^ 2 / yoL m ^ 4) := by
    have : 0 ≤ Real.exp 1 - 2 := by linarith
    positivity
  have hE1 : yoChirpErr1 m w (yoL m) ≤ ε := by
    unfold yoChirpErr1
    refine (yo_errfun_small hS1_0 (by linarith)).trans ?_
    calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2) := by
          apply Real.sqrt_le_sqrt; linarith
      _ = ε := Real.sqrt_sq hε.le
  have hE2 : yoChirpErr2 m w ≤ ε := by
    unfold yoChirpErr2
    have hm6 : (m : ℝ) ^ 6 = n ^ 2 := by rw [hn_def]; ring
    rw [hm6]
    have hpi : Real.pi ^ 2 / 108 ≤ 1 / 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    have hS0 : 0 ≤ Real.pi ^ 2 / 108 * w ^ 6 / n ^ 2 := by positivity
    have hS : Real.pi ^ 2 / 108 * w ^ 6 / n ^ 2 ≤ δ := by
      have h1 : Real.pi ^ 2 / 108 * w ^ 6 / n ^ 2 ≤ w ^ 6 / n := by
        rw [div_le_div_iff₀ (by positivity) hnpos]
        have : 0 ≤ w ^ 6 := by positivity
        nlinarith [mul_nonneg this hnpos.le, mul_nonneg this (by linarith : 0 ≤ n - 1),
          mul_nonneg (mul_nonneg this hnpos.le) (by linarith : 0 ≤ n - 1)]
      linarith
    refine (yo_errfun_small hS0 (by linarith)).trans ?_
    calc Real.sqrt _ ≤ Real.sqrt (ε ^ 2) := by
          apply Real.sqrt_le_sqrt; linarith
      _ = ε := Real.sqrt_sq hε.le
  refine ⟨hL, by linarith, ?_, hE1, hE2⟩
  rw [show Real.sqrt n / 2 = Real.sqrt (n / 4) by
    rw [Real.sqrt_div hnpos.le, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.le_sqrt_of_sq_le
  exact hw2n

theorem yo_chirp_asymp (a : ℝ) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      1 ≤ yoL m ∧ 0 ≤ yoH a m ∧ yoH a m ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 ∧
        yoChirpErr1 m (yoH a m) (yoL m) ≤ ε ∧ yoChirpErr2 m (yoH a m) ≤ ε := by
  set k : ℕ := ⌈6 * a⌉₊ with hk
  set δ : ℝ := min (1 / 4) (ε ^ 2) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  -- `m³ → ∞`, hence `log (m³) → ∞`
  have hn : Tendsto (fun m : ℕ => (m : ℝ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hu : Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3) ^ k / ((m : ℝ) ^ 3)) atTop (nhds 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp hn
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ Real.log ((m : ℝ) ^ 3) ∧
      Real.log ((m : ℝ) ^ 3) ^ k / ((m : ℝ) ^ 3) ≤ δ :=
    (eventually_ge_atTop 1).and ((hlog.eventually_ge_atTop 1).and
      (hu.eventually (ge_mem_nhds hδpos)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨h1, hℓ, hq⟩ := hM m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hn1 : 1 ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hnpos : 0 < (m : ℝ) ^ 3 := by linarith
  have hw : 1 ≤ yoH a m := Real.one_le_rpow hℓ ha
  have hw6 : yoH a m ^ 6 ≤ δ * (m : ℝ) ^ 3 := by
    have e1 : yoH a m ^ 6 = Real.log ((m : ℝ) ^ 3) ^ (a * 6) := by
      unfold yoH
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have e2 : Real.log ((m : ℝ) ^ 3) ^ (a * 6) ≤ Real.log ((m : ℝ) ^ 3) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hℓ (by
        have := Nat.le_ceil (6 * a); rw [hk]; linarith)
    rw [Real.rpow_natCast] at e2
    rw [div_le_iff₀ hnpos] at hq
    linarith
  exact core hε (min_le_left _ _) (min_le_right _ _) hδpos.le hn1 hℓ hw hw6 rfl

end GwExponent.Algebra
