-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXTails
import GwExponent.Algebra.SpXParams

/-!
# The degree window and the high tail for the chirp at `h = L^a` (package `SrTailHigh`)

Source: TREE.md sect. 1 / LOWER Lemma 1.5 (`jhi = ⌊e² h²⌋ + ⌊L⌋`, `|f_j(μ)| ≤ σ h^j/√(j!)`), BLOCKSYS Cor 2
(`j_hi = floor(e^2 h^2) + floor(L)`); discharges hypothesis (U) of TREE Thm B for every cube function. Uses part
`SpX` (`spx_high_tail`, `spx_part_ii`, `spx_jHi_facts`, all proved). `L = log (m³)`, `h = hPow a m = L^a`.

Statements.
* `sr_window`: for `a > 0` there is `N0` with `8 ≤ jHi (hPow a m) m ≤ L^(2a+2)` for `m ≥ N0`.
* `sr_high_tail`: for `c > 0` there is `N0` such that for `m ≥ N0` and EVERY `f`,
  `E_θ ∑_{jhi < j ≤ |ι|} |f_j(μ_θ)| ≤ c σ / 8` with `jhi = jHi (hPow a m) m`.

Proof plan.
* `sr_window`: `L → ∞` as `m → ∞` (`Real.tendsto_log_atTop`, `tendsto_natCast_atTop_atTop`, `pow`), take `m` with
  `L ≥ 9`. Lower: `⌊L⌋₊ ≥ 8` (`Nat.le_floor`). Upper: `spx_jHi_facts` gives `jHi ≤ e² h² + L`; `h² = L^(2a)`
  (`Real.rpow_natCast`, `← Real.rpow_mul`, `L ≥ 0`); `L^(2a+2) - e² L^(2a) = L^(2a) (L² - e²) ≥ L² - e² ≥ L`
  (`Real.one_le_rpow` for `L ≥ 1`, `2a ≥ 0`; `Real.rpow_add`, `Real.exp_two_lt_d9`-type bound `e² < 7.4`, `nlinarith`).
* `sr_high_tail`: `obtain ⟨L2, hL2⟩ := spx_part_ii hc`; choose `N0` with `L ≥ max L2 1` for `m ≥ N0`. Then
  `spx_high_tail m hm (hPow a m) f jhi` bounds the tail by `σ ∑_{j ∈ Ioc jhi |ι|} √(h^{2j}/j!)`, and `hL2` with
  `J = jhi`, `M = |ι|`, `h = hPow a m ≥ 0` (`Real.rpow_nonneg`), `L ≤ jhi + 1` and `e² h² < jhi + 1`
  (`spx_jHi_facts`) gives `≤ c/8`; multiply by `σ ≥ 0` (`mul_le_mul_of_nonneg_left`, `mul_div_assoc`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Bound `e² < 7.4`, from `e < 2.7182818286`. -/
private lemma sr_exp_two_lt : Real.exp 2 < 7.4 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [mul_pos h3 h3]

/-- For every threshold `T` there is `N0` such that for `m ≥ N0`: `1 ≤ m` and `T ≤ log (m³)`. -/
private lemma sr_large_m (T : ℝ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 1 ≤ m ∧ T ≤ Real.log ((m : ℝ) ^ 3) := by
  refine ⟨⌈Real.exp (max T 0 / 3)⌉₊ + 1, fun m hm => ?_⟩
  have hc := Nat.le_ceil (Real.exp (max T 0 / 3))
  have hmN : ⌈Real.exp (max T 0 / 3)⌉₊ ≤ m := by omega
  have hmR : Real.exp (max T 0 / 3) ≤ (m : ℝ) := le_trans hc (by exact_mod_cast hmN)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hmR
  have hx0 : 0 ≤ max T 0 / 3 := div_nonneg (le_max_right _ _) (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := le_trans (Real.one_le_exp hx0) hmR
  have hlog : max T 0 / 3 ≤ Real.log (m : ℝ) := (Real.le_log_iff_exp_le hm0).2 hmR
  refine ⟨by exact_mod_cast hm1, ?_⟩
  rw [Real.log_pow]
  have := le_max_left T 0
  push_cast
  linarith

theorem sr_window {a : ℝ} (ha : 0 < a) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 1 ≤ m ∧ 8 ≤ jHi (hPow a m) m ∧
      (jHi (hPow a m) m : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ (2 * a + 2) := by
  obtain ⟨N0, hN0⟩ := sr_large_m 9
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨hm1, hL9⟩ := hN0 m hm
  have hL1 : (1 : ℝ) ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by linarith
  have hLpos : 0 < Real.log ((m : ℝ) ^ 3) := by linarith
  have hh : 0 ≤ hPow a m := Real.rpow_nonneg hL0 a
  obtain ⟨f1, f2, f3⟩ := spx_jHi_facts (hPow a m) m rfl hh hL0
  refine ⟨hm1, ?_, ?_⟩
  · have hfl : 8 ≤ ⌊Real.log ((m : ℝ) ^ 3)⌋₊ := Nat.le_floor (by push_cast; linarith)
    unfold jHi
    omega
  · -- `h² = L^(2a)`, and `e² L^(2a) + L ≤ L^(2a) L² = L^(2a+2)`
    have hsq : hPow a m ^ 2 = Real.log ((m : ℝ) ^ 3) ^ (2 * a) := by
      unfold hPow
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      congr 1
      push_cast
      ring
    have hrpow : Real.log ((m : ℝ) ^ 3) ^ (2 * a + 2)
        = Real.log ((m : ℝ) ^ 3) ^ (2 * a) * Real.log ((m : ℝ) ^ 3) ^ 2 := by
      rw [Real.rpow_add hLpos, Real.rpow_two]
    have hP : 1 ≤ Real.log ((m : ℝ) ^ 3) ^ (2 * a) :=
      Real.one_le_rpow hL1 (by positivity)
    have hE := sr_exp_two_lt
    have hL2 : Real.log ((m : ℝ) ^ 3) + 7.4 ≤ Real.log ((m : ℝ) ^ 3) ^ 2 := by nlinarith
    have hmul1 : Real.exp 2 * Real.log ((m : ℝ) ^ 3) ^ (2 * a)
        ≤ 7.4 * Real.log ((m : ℝ) ^ 3) ^ (2 * a) :=
      mul_le_mul_of_nonneg_right hE.le (by linarith)
    have hmul2 := mul_le_mul_of_nonneg_left hP
      (show (0 : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ 2 - 7.4 by linarith)
    rw [hrpow]
    have f3' := f3
    rw [hsq] at f3'
    nlinarith [f3', hmul1, hmul2, hL2]

theorem sr_high_tail (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ f : (CIdx m → Bool) → ℝ,
      eθ (fun θ => ∑ j ∈ Ioc (jHi (hPow a m) m) (Fintype.card (CIdx m)),
          |degPart f j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar f) / 8 := by
  obtain ⟨L2, hL2⟩ := spx_part_ii hc
  obtain ⟨N0, hN0⟩ := sr_large_m (max L2 0)
  refine ⟨N0, fun m hm f => ?_⟩
  obtain ⟨hm1, hL⟩ := hN0 m hm
  have hL2le : L2 ≤ Real.log ((m : ℝ) ^ 3) := le_trans (le_max_left _ _) hL
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := le_trans (le_max_right _ _) hL
  have hh : 0 ≤ hPow a m := Real.rpow_nonneg hL0 a
  obtain ⟨f1, f2, -⟩ := spx_jHi_facts (hPow a m) m rfl hh hL0
  have hT := spx_high_tail m hm1 (hPow a m) f (jHi (hPow a m) m)
  have hS := hL2 (hPow a m) (Real.log ((m : ℝ) ^ 3)) (jHi (hPow a m) m)
    (Fintype.card (CIdx m)) hh hL2le (le_of_lt f2) f1
  calc _ ≤ Real.sqrt (nullVar f) * ∑ j ∈ Ioc (jHi (hPow a m) m) (Fintype.card (CIdx m)),
            Real.sqrt (hPow a m ^ (2 * j) / (j.factorial : ℝ)) := hT
    _ ≤ Real.sqrt (nullVar f) * (c / 8) :=
        mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
    _ = c * Real.sqrt (nullVar f) / 8 := by ring

end GwExponent.Algebra
