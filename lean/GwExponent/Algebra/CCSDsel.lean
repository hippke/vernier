-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# The number of colours `D = 2^(dSel a m)` (package `CCSDsel`)

For `a > 1/2` there is `N0` such that for all `m ≥ N0` (`L = log(m³)`, `d = dSel a m`, `D = 2^d`):
`4 ≤ d`, `4 L ≤ (2a-1) log L · D`, `D ≤ L`, and `1 ≤ log L`.

Source: CCSPREAD Cor 4 ("D = the least power of 2 that is ≥ max(16, 4L/((2a-1) ln L))"; "D ≤ 8L/((2a-1) ln L)").

Proof plan. Put `X = 4L/((2a-1) log L)`, `M = max 16 ⌈X⌉₊`, so `d = Nat.clog 2 M`.
* `16 ≤ M ≤ 2^d` (`Nat.le_pow_clog (by norm_num) M`, `le_max_left`); `4 ≤ d` from `2^4 = 16 ≤ 2^d`
  (`Nat.pow_le_pow_iff_right` or by contradiction with `Nat.pow_lt_pow_right`).
* `X ≤ ⌈X⌉₊ ≤ M ≤ 2^d` (`Nat.le_ceil`, cast `Nat.cast_le`, `Nat.cast_pow`) gives `4L ≤ (2a-1) log L · 2^d` once
  `(2a-1) log L > 0` (`div_le_iff₀`).
* `2^(d-1) < M` (`Nat.pow_pred_clog_lt_self 2 (by omega : 1 < M)`), so `2^d ≤ 2M`; for large `m`, `X ≥ 16`, so
  `M = ⌈X⌉₊ < X + 1` (`Nat.ceil_lt_add_one`), and `2(X + 1) ≤ L` as soon as `(2a-1) log L ≥ 16` and `L ≥ 4`.
* Asymptotics: `L = 3 log m → ∞` and `log L → ∞` (`Real.tendsto_log_atTop`, `Filter.Tendsto.comp`,
  `tendsto_natCast_atTop_atTop`); `X ≥ 16 ⇔ L ≥ 4(2a-1) log L`, true for large `L` since `log L / L → 0`
  (`Real.tendsto_log_div_self_atTop`-style, or `Real.log_le_sub_one_of_pos` applied to `√L`: `log L ≤ 2(√L - 1) ≤ 2√L`).
  Extract `N0` with `Filter.eventually_atTop` (`Filter.Eventually.and`).
-/

open Finset

namespace GwExponent.Algebra

/-- Core arithmetic of `dSel` for a real `L` with `log L ≥ 1`, `K · log L ≥ 16`, `4 ≤ L` and `4 K log L ≤ L`:
the clog exponent `d` satisfies `4 ≤ d`, `4L ≤ K log L · 2^d` and `2^d ≤ L`. -/
private lemma dSel_core_bounds {K L : ℝ} (hK : 0 < K) (hL1 : 1 ≤ Real.log L) (h16 : 16 ≤ K * Real.log L)
    (hL4 : 4 ≤ L) (hLK : 4 * K * Real.log L ≤ L) :
    4 ≤ Nat.clog 2 (max 16 ⌈4 * L / (K * Real.log L)⌉₊) ∧
      4 * L ≤ K * Real.log L * (2 : ℝ) ^ Nat.clog 2 (max 16 ⌈4 * L / (K * Real.log L)⌉₊) ∧
      (2 : ℝ) ^ Nat.clog 2 (max 16 ⌈4 * L / (K * Real.log L)⌉₊) ≤ L := by
  have hKl : 0 < K * Real.log L := mul_pos hK (by linarith)
  have hL0 : 0 < L := by linarith
  set X : ℝ := 4 * L / (K * Real.log L) with hXdef
  have hX0 : 0 ≤ X := div_nonneg (by linarith) hKl.le
  have hXK : X * (K * Real.log L) = 4 * L := div_mul_cancel₀ _ hKl.ne'
  have hX16 : 16 ≤ X := by
    rw [hXdef, le_div_iff₀ hKl]; linarith
  have hceil16 : (16 : ℕ) ≤ ⌈X⌉₊ := by
    have := Nat.le_ceil X
    exact_mod_cast (le_trans hX16 this)
  rw [max_eq_right hceil16]
  set M : ℕ := ⌈X⌉₊ with hMdef
  have hXM : X ≤ (M : ℝ) := Nat.le_ceil X
  have hMX : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0
  set d : ℕ := Nat.clog 2 M with hddef
  have hMd : M ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) M
  have hd2 : 2 ^ (d - 1) < M := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h4 : 4 ≤ d := by
    by_contra h
    have h3 : d ≤ 3 := by omega
    have h8 : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
    norm_num at h8
    omega
  have hpow : (2 : ℕ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hlt : 2 ^ d < 2 * M := by
    rw [hpow]; omega
  have hdR : (2 : ℝ) ^ d < 2 * (M : ℝ) := by exact_mod_cast hlt
  have hMdR : (M : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hMd
  -- X ≤ L / 4 from X · K log L = 4 L and K log L ≥ 16
  have hXle : 16 * X ≤ 4 * L := by
    have := mul_le_mul_of_nonneg_left h16 hX0
    linarith
  refine ⟨h4, ?_, ?_⟩
  · calc 4 * L = X * (K * Real.log L) := hXK.symm
      _ ≤ (2 : ℝ) ^ d * (K * Real.log L) :=
          mul_le_mul_of_nonneg_right (le_trans hXM hMdR) hKl.le
      _ = K * Real.log L * (2 : ℝ) ^ d := by ring
  · linarith

/-- Real logarithm bound used for the large-`L` regime: `log L ≤ 2 √L`. -/
private lemma log_le_two_sqrt {L : ℝ} (hL0 : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL0)
  rw [Real.log_sqrt hL0.le] at h
  linarith

theorem dSel_bounds {a : ℝ} (ha : 1 / 2 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      4 ≤ dSel a m ∧
      4 * Real.log ((m : ℝ) ^ 3) ≤ (2 * a - 1) * Real.log (Real.log ((m : ℝ) ^ 3)) * (2 : ℝ) ^ dSel a m ∧
      (2 : ℝ) ^ dSel a m ≤ Real.log ((m : ℝ) ^ 3) ∧
      1 ≤ Real.log (Real.log ((m : ℝ) ^ 3)) := by
  have hK : 0 < 2 * a - 1 := by linarith
  -- threshold: log L ≥ c (so that 16 ≤ K log L and 1 ≤ log L), L ≥ 4, and √L ≥ 8K
  set c : ℝ := max 1 (16 / (2 * a - 1)) with hc
  set T : ℝ := max (max (Real.exp c) 4) (64 * (2 * a - 1) ^ 2) with hT
  have hexpT : Real.exp c ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have h4T : 4 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have h64T : 64 * (2 * a - 1) ^ 2 ≤ T := le_max_right _ _
  refine ⟨⌈Real.exp (T / 3)⌉₊ + 1, fun m hm => ?_⟩
  have hmR : Real.exp (T / 3) ≤ (m : ℝ) := by
    have h1 : Real.exp (T / 3) ≤ (⌈Real.exp (T / 3)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (T / 3)⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at h2
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hmR
  have hlogm : T / 3 ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hmR
    rwa [Real.log_exp] at this
  have hL : Real.log ((m : ℝ) ^ 3) = 3 * Real.log (m : ℝ) := by
    rw [Real.log_pow]; norm_num
  have hLT : T ≤ Real.log ((m : ℝ) ^ 3) := by rw [hL]; linarith
  have hL0 : 0 < Real.log ((m : ℝ) ^ 3) := by linarith
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hLdef
  have hL4 : 4 ≤ L := le_trans h4T hLT
  have hlogL : c ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos c) (le_trans hexpT hLT)
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log L := le_trans (le_max_left _ _) hlogL
  have h16 : 16 ≤ (2 * a - 1) * Real.log L := by
    have h1 : 16 / (2 * a - 1) ≤ c := le_max_right _ _
    have h2 : 16 ≤ c * (2 * a - 1) := (div_le_iff₀ hK).1 h1
    have h3 := mul_le_mul_of_nonneg_right hlogL hK.le
    linarith
  have hLK : 4 * (2 * a - 1) * Real.log L ≤ L := by
    have hs := Real.mul_self_sqrt hL0.le
    have hs0 := Real.sqrt_nonneg L
    have h8 : 8 * (2 * a - 1) ≤ Real.sqrt L := by
      by_contra hcon
      have hcon' : Real.sqrt L < 8 * (2 * a - 1) := not_le.mp hcon
      have hsq : Real.sqrt L ^ 2 < (8 * (2 * a - 1)) ^ 2 :=
        pow_lt_pow_left₀ hcon' hs0 (by norm_num)
      nlinarith
    have hl := log_le_two_sqrt hL0
    have h8' := mul_le_mul_of_nonneg_left h8 hs0
    have h9 : 4 * (2 * a - 1) * Real.log L ≤ 4 * (2 * a - 1) * (2 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    nlinarith
  obtain ⟨hA, hB, hC⟩ := dSel_core_bounds hK hL1 h16 hL4 hLK
  refine ⟨?_, ?_, ?_, hL1⟩
  · unfold dSel; exact hA
  · unfold dSel; exact hB
  · unfold dSel; exact hC

end GwExponent.Algebra
