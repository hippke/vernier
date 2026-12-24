-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxDefs

/-!
# Yx: the guess grid covers the unit cell (package)

For `S ≥ 1` and an offset `δ ∈ [0,1)³` there is a guess block `g < S³` such that every copy `k` of that block
(`k / R = g`) brings `δ` to within sup-distance `1/S` of `0`: `‖δ + guessOff S R k‖ ≤ 1/S`.

Proof plan. `i₁ = ⌊S δ₁⌋₊`, `i₂ = ⌊S δ₂⌋₊`, `i₃ = ⌊S δ₃⌋₊`, each `< S` (`Nat.floor_lt`, `S δ < S` from `δ < 1`), and
`g = i₁ + S i₂ + S² i₃ < S³` (`nlinarith`). For `k / R = g`: `g % S = i₁`, `(g / S) % S = i₂`, `g / S / S = i₃`
(`Nat.add_mul_div_left`, `Nat.add_mul_mod_self_left`, `Nat.mod_eq_of_lt`, `Nat.div_eq_of_lt`). Then
`δ_t - i_t/S ∈ [0, 1/S)` (`Nat.floor_le`, `Nat.lt_floor_add_one`, divide by `S > 0`), and the sup norm on
`ℝ × ℝ × ℝ` is `max |·| (max |·| |·|)` (`Prod.norm_def`, `Real.norm_eq_abs`, `max_le`, `abs_le`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_guess_cover (S R : ℕ) (hS : 1 ≤ S) (δ : ℝ × ℝ × ℝ) (hδ : δ ∈ cell) :
    ∃ g < S ^ 3, ∀ k : ℕ, k / R = g → ‖δ + guessOff S R k‖ ≤ 1 / (S : ℝ) := by
  obtain ⟨d1, d2, d3⟩ := δ
  simp only [cell, Set.mem_prod, Set.mem_Ico] at hδ
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := hδ
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  -- floor index of one coordinate: below S, and the two-sided bounds
  have hlt : ∀ t : ℝ, 0 ≤ t → t < 1 → ⌊(S : ℝ) * t⌋₊ < S := by
    intro t h0 h1
    rw [Nat.floor_lt (mul_nonneg hSpos.le h0)]
    nlinarith [mul_pos hSpos (sub_pos.2 h1)]
  have hfl : ∀ t : ℝ, 0 ≤ t → ((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) ≤ (S : ℝ) * t :=
    fun t h0 => Nat.floor_le (mul_nonneg hSpos.le h0)
  have hcl : ∀ t : ℝ, 0 ≤ t → (S : ℝ) * t < ((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) + 1 :=
    fun t h0 => Nat.lt_floor_add_one _
  -- the coordinate estimate: |t - i/S| ≤ 1/S
  have hcoord : ∀ t : ℝ, 0 ≤ t → t < 1 → |t + -((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by
    intro t h0 h1
    have e1 : ((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) / (S : ℝ) ≤ t := by
      rw [div_le_iff₀ hSpos]; linarith [hfl t h0]
    have e2 : t < (((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) + 1) / (S : ℝ) := by
      rw [lt_div_iff₀ hSpos]; linarith [hcl t h0]
    have e3 : (((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) + 1) / (S : ℝ)
        = ((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) / (S : ℝ) + 1 / (S : ℝ) := by ring
    have eq : t + -((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) / (S : ℝ) = t - ((⌊(S : ℝ) * t⌋₊ : ℕ) : ℝ) / (S : ℝ) := by
      ring
    have hpos : (0 : ℝ) < 1 / (S : ℝ) := by positivity
    rw [eq, abs_le]
    constructor <;> linarith
  -- the grid index
  obtain ⟨i1, hi1⟩ : ∃ i, i = ⌊(S : ℝ) * d1⌋₊ := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ i, i = ⌊(S : ℝ) * d2⌋₊ := ⟨_, rfl⟩
  obtain ⟨i3, hi3⟩ : ∃ i, i = ⌊(S : ℝ) * d3⌋₊ := ⟨_, rfl⟩
  have hi1lt : i1 < S := by rw [hi1]; exact hlt d1 a1 b1
  have hi2lt : i2 < S := by rw [hi2]; exact hlt d2 a2 b2
  have hi3lt : i3 < S := by rw [hi3]; exact hlt d3 a3 b3
  have hc1 : |d1 + -((i1 : ℕ) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by rw [hi1]; exact hcoord d1 a1 b1
  have hc2 : |d2 + -((i2 : ℕ) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by rw [hi2]; exact hcoord d2 a2 b2
  have hc3 : |d3 + -((i3 : ℕ) : ℝ) / (S : ℝ)| ≤ 1 / (S : ℝ) := by rw [hi3]; exact hcoord d3 a3 b3
  -- the guess index g = i1 + S i2 + S² i3 < S³
  have hX : i2 + S * i3 + 1 ≤ S * S := by
    have h3 : i3 + 1 ≤ S := hi3lt
    have := Nat.mul_le_mul_left S h3
    nlinarith
  have hbound : i1 + S * (i2 + S * i3) < S ^ 3 := by
    have := Nat.mul_le_mul_left S hX
    have h3 : S ^ 3 = S * (S * S) := by ring
    rw [h3]
    nlinarith
  -- digits of g
  have hSp : 0 < S := by omega
  have hgS : (i1 + S * (i2 + S * i3)) / S = i2 + S * i3 := by
    rw [Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hi1lt, zero_add]
  have hA : (i1 + S * (i2 + S * i3)) % S = i1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi1lt]
  have hB : (i1 + S * (i2 + S * i3)) / S % S = i2 := by
    rw [hgS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi2lt]
  have hC : (i1 + S * (i2 + S * i3)) / S / S = i3 := by
    rw [hgS, Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hi2lt, zero_add]
  refine ⟨i1 + S * (i2 + S * i3), hbound, fun k hk => ?_⟩
  unfold guessOff
  rw [hk, hC, hB, hA]
  simp only [Prod.mk_add_mk, Prod.norm_def, Real.norm_eq_abs]
  exact max_le hc1 (max_le hc2 hc3)

end GwPaper.Yw
