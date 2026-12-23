-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtDefs

/-!
# Part Yt, package `YtCount`: at most `BT + 1` lattice samples in an interval of length `T`

Source: THEOREM.md sect. 2 (the Cauchy–Schwarz step counts `O(BT)` samples; the exact count is `≤ BT + 1`).

Statement. `yt_card_le`: if `m : Fin n → ℤ` is injective and every `t₀ + m j / B` lies in `[-T/2, T/2]`
(with `B > 0`, `T ≥ 0`), then `n ≤ B T + 1`.

Plan. From `|t₀ + m j / B| ≤ T/2` (`abs_le`) get `a ≤ (m j : ℝ) ≤ b` with `a = B (-T/2 - t₀)`, `b = B (T/2 - t₀)`
(multiply by `B > 0`: `le_div_iff₀`, `div_le_iff₀`). Hence `m j ∈ Finset.Icc ⌈a⌉ ⌊b⌋` (`Int.ceil_le`,
`Int.le_floor`). `Finset.card_le_card_of_injOn` (with `Finset.univ` and `hm.injOn`) gives
`n ≤ (Finset.Icc ⌈a⌉ ⌊b⌋).card = (⌊b⌋ + 1 - ⌈a⌉).toNat` (`Int.card_Icc`). If `n = 0` the claim follows from
`0 ≤ B T + 1` (`hT`, `hB`). Otherwise the interval is nonempty, `(⌊b⌋ + 1 - ⌈a⌉ : ℝ) ≤ b + 1 - a = B T + 1`
(`Int.floor_le`, `Int.le_ceil`), and `Int.toNat_of_nonneg` + casts (`push_cast`, `linarith`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yt_card_le {n : ℕ} {t₀ B T : ℝ} (hB : 0 < B) (hT : 0 ≤ T) (m : Fin n → ℤ)
    (hm : Function.Injective m) (ht : ∀ j, |ytTimes t₀ B m j| ≤ T / 2) :
    (n : ℝ) ≤ B * T + 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = B * (-(T / 2) - t₀) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B * (T / 2 - t₀) := ⟨_, rfl⟩
  have hbounds : ∀ j, a ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ b := by
    intro j
    have h := ht j
    rw [abs_le] at h
    obtain ⟨h1, h2⟩ := h
    simp only [ytTimes] at h1 h2
    have hm1 : -(T / 2) - t₀ ≤ (m j : ℝ) / B := by linarith
    have hm2 : (m j : ℝ) / B ≤ T / 2 - t₀ := by linarith
    have e : (m j : ℝ) = B * ((m j : ℝ) / B) := by field_simp
    constructor
    · rw [ha, e]
      exact mul_le_mul_of_nonneg_left hm1 hB.le
    · rw [hb, e]
      exact mul_le_mul_of_nonneg_left hm2 hB.le
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin n)), m j ∈ Finset.Icc ⌈a⌉ ⌊b⌋ := by
    intro j _
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hbounds j).1, Int.le_floor.mpr (hbounds j).2⟩
  have hcard : n ≤ (Finset.Icc ⌈a⌉ ⌊b⌋).card := by
    have := Finset.card_le_card_of_injOn m hmaps (hm.injOn)
    simpa using this
  rw [Int.card_Icc] at hcard
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]
    push_cast
    nlinarith
  · have hn' : (n : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have hR : (n : ℝ) ≤ ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hn'
    push_cast at hR
    have hf := Int.floor_le b
    have hc := Int.le_ceil a
    have hba : b - a = B * T := by rw [ha, hb]; ring
    linarith

end GwExponent.Algebra
