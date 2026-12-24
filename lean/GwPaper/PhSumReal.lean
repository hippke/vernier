-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhLayerSum

/-!
# Ph: the sum of sup distances of `M` distinct lattice points is at least `M^{4/3}/6 - M/4`

Statement: for `M` distinct lattice points `u i` and any lattice point `x`,
`(M:ℝ)^(4/3) / 6 - M / 4 ≤ ∑ i, (supDistZ (u i) x : ℝ)`.
(Checked numerically for the optimal shell placement, all `M ≤ 2·10⁵`.)

Source: serial light-travel floor `t ∝ m^{4/3}`, the physical-limits notes sect. 2.2 item 4 and Table 3.

Proof plan (~200 lines):
* Case `M ≤ 1`: the left side is `≤ 0` (`M = 0`: `0 - 0`; `M = 1`: `1/6 - 1/4 < 0`, `Real.one_rpow`) and the sum is `≥ 0`.
* Case `M ≥ 2`: put `t := ((M:ℝ)/2)^(1/3)` (`≥ 1` by `Real.one_le_rpow`), `y := (t - 1)/2 ≥ 0`, `K := ⌊y⌋₊`.
  Then `(2K+1 : ℝ) ≤ 2y + 1 = t` (`Nat.floor_le`), so `((2K+1)^3 : ℝ) ≤ t^3 = M/2`
  (`pow_le_pow_left`, `Real.rpow_natCast`, `← Real.rpow_mul`, `(1/3)*3 = 1`).
  Cast `layer_sum_ge u hu x K` to `ℝ` (`Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_sub` using `(2K+1)^3 ≤ M`, `Nat.cast_sum`):
  `∑ d_i ≥ (K+1) (M - (2K+1)^3) ≥ (K+1) · M/2 ≥ y · M/2` (`Nat.lt_floor_add_one`).
* `y · M/2 = (t - 1) M / 4` and `t · M = M^(4/3) / 2^(1/3)` (`Real.div_rpow`, `Real.rpow_add` / `Real.rpow_natCast`,
  `M^(4/3) = M · M^(1/3)`), and `2^(1/3) ≤ 3/2` (cube: `(3/2)^3 = 27/8 ≥ 2`, `Real.rpow_le_rpow_left_iff` or
  `Real.rpow_natCast` + `pow_le_pow_left`), so `t·M/4 ≥ M^(4/3)/6`.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

theorem sum_supDist_ge {M : ℕ} (u : Fin M → Z3) (hu : Function.Injective u) (x : Z3) :
    (M : ℝ) ^ ((4 : ℝ) / 3) / 6 - M / 4 ≤ ∑ i, (supDistZ (u i) x : ℝ) := by
  have hnn : (0 : ℝ) ≤ ∑ i, (supDistZ (u i) x : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  by_cases hM : M ≤ 1
  · interval_cases M
    · simp
    · simp only [Nat.cast_one, Real.one_rpow]
      linarith
  · have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
    set t : ℝ := ((M : ℝ) / 2) ^ ((1 : ℝ) / 3) with ht
    have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
    have ht3 : t ^ 3 = (M : ℝ) / 2 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    set y : ℝ := (t - 1) / 2 with hy
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    set K : ℕ := ⌊y⌋₊ with hK
    have hKy : (K : ℝ) ≤ y := Nat.floor_le hy0
    have hyK : y < K + 1 := Nat.lt_floor_add_one y
    have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ t := by push_cast; rw [hy] at hKy; linarith
    have hcube : (((2 * K + 1) ^ 3 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      rw [Nat.cast_pow, ← ht3]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2K 3
    have hcubeM : (2 * K + 1) ^ 3 ≤ M := by
      have : (((2 * K + 1) ^ 3 : ℕ) : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have hl := layer_sum_ge u hu x K
    have hl' : (((K + 1) * (M - (2 * K + 1) ^ 3) : ℕ) : ℝ) ≤ ∑ i, (supDistZ (u i) x : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hl
      rw [Nat.cast_sum] at this
      exact this
    rw [Nat.cast_mul, Nat.cast_sub hcubeM] at hl'
    push_cast at hl' hcube
    have hK1 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    have h3 : ((K : ℝ) + 1) * ((M : ℝ) / 2) ≤ ((K : ℝ) + 1) * ((M : ℝ) - (2 * (K : ℝ) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hK1
    have h4 : y * ((M : ℝ) / 2) ≤ ((K : ℝ) + 1) * ((M : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hyK.le (by positivity)
    -- relate M^(4/3)
    set s : ℝ := (M : ℝ) ^ ((1 : ℝ) / 3) with hs
    have hs0 : 0 ≤ s := Real.rpow_nonneg hM0 _
    have h43 : (M : ℝ) ^ ((4 : ℝ) / 3) = (M : ℝ) * s := by
      have hMpos : (0 : ℝ) < M := by linarith
      rw [hs, ← Real.rpow_one_add' hM0 (by norm_num)]
      norm_num
    have h2c : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
      by_contra hcon
      push Not at hcon
      have h23 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      rw [h23] at this
      norm_num at this
    have hts : t = s / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [ht, hs, Real.div_rpow hM0 (by norm_num)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hts2 : 2 * s / 3 ≤ t := by
      rw [hts, le_div_iff₀ h2pos]
      nlinarith
    rw [h43]
    have : y = (t - 1) / 2 := hy
    nlinarith [mul_le_mul_of_nonneg_left hts2 hM0]

end GwPaper.Ph
