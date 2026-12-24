-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdCore

/-!
# CdCoreRiemann: `cdCoreB m ≤ cdCoreRS m` (package)

Mathematics: on `[ρ_k, ρ_{k+1}]` (`ρ_k = k h`, `h = rc/500`) `ρ² ≤ ρ_{k+1}²` and `cdP(ρ²) ≤ cdP(ρ_k²)` because `cdP` is
decreasing on `[0, 1/(2q)] = [0, 50/81]` and `rc² = 0.6084 ≤ 50/81 = 0.6173`; `cdP > 0` (`cd_P_pos`), so
`ρ² cdP(ρ²)^m ≤ ρ_{k+1}² cdP(ρ_k²)^m` and the integral over the cell is at most `h` times that.

Plan. `intervalIntegral.sum_integral_adjacent_intervals` (split `[0, rc]` at `k h`), `intervalIntegral.integral_mono_on`
with the constant bound, `intervalIntegral.integral_const`; monotonicity of `cdP` on `[0, 50/81]`: `cdP u - cdP v =
(u - v)(q (u + v) - 1) ≤ 0` for `v ≤ u ≤ 50/81` (`nlinarith`); `pow_le_pow_left`. Multiply by `4π cdD0 > 0`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_coreB_le_RS (m : ℕ) : cdCoreB m ≤ cdCoreRS m := by
  set h : ℝ := cdRc / cdNR with hh
  have hRc : cdRc = 39 / 50 := rfl
  have hNR : (cdNR : ℝ) = 500 := by unfold cdNR; norm_num
  have hhpos : 0 < h := by rw [hh, hRc, hNR]; norm_num
  have hh500 : (500 : ℝ) * h = cdRc := by rw [hh, hNR]; field_simp
  have hcell : ∀ k ∈ Finset.range cdNR,
      ∫ ρ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), ρ ^ 2 * cdP (ρ ^ 2) ^ m
        ≤ h * (((k : ℝ) + 1) * h) ^ 2 * cdP (((k : ℝ) * h) ^ 2) ^ m := by
    intro k hk
    have hk' : k < 500 := by have := Finset.mem_range.mp hk; simpa [cdNR] using this
    have hk1 : (k : ℝ) + 1 ≤ 500 := by
      have : (k + 1 : ℕ) ≤ 500 := hk'
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hab : (k : ℝ) * h ≤ (((k + 1 : ℕ) : ℝ) * h) := by
      push_cast; nlinarith
    have hb : (((k + 1 : ℕ) : ℝ) * h) = ((k : ℝ) + 1) * h := by push_cast; ring
    have hmono : ∀ ρ ∈ Set.uIcc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h),
        ρ ^ 2 * cdP (ρ ^ 2) ^ m ≤ (((k : ℝ) + 1) * h) ^ 2 * cdP (((k : ℝ) * h) ^ 2) ^ m := by
      intro ρ hρ
      rw [Set.uIcc_of_le hab] at hρ
      obtain ⟨h1, h2⟩ := hρ
      rw [hb] at h2
      have ha0 : 0 ≤ (k : ℝ) * h := by positivity
      have hρ0 : 0 ≤ ρ := le_trans ha0 h1
      have hρ2 : ρ ^ 2 ≤ (((k : ℝ) + 1) * h) ^ 2 := by nlinarith
      have hrc : ((k : ℝ) + 1) * h ≤ cdRc := by rw [← hh500]; nlinarith
      have hrc2 : ρ ^ 2 ≤ 50 / 81 := by
        have : ρ ≤ 39 / 50 := by rw [hRc] at hrc; linarith
        nlinarith
      have ha2 : ((k : ℝ) * h) ^ 2 ≤ ρ ^ 2 := by nlinarith
      have ha2' : 0 ≤ ((k : ℝ) * h) ^ 2 := sq_nonneg _
      have hp : cdP (ρ ^ 2) ≤ cdP (((k : ℝ) * h) ^ 2) := by
        unfold cdP cdQ
        nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 (show ρ ^ 2 + ((k : ℝ) * h) ^ 2 ≤ 100 / 81 by linarith)),
          mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hrc2)]
      have hp0 := cd_P_pos (ρ ^ 2)
      have hpm : cdP (ρ ^ 2) ^ m ≤ cdP (((k : ℝ) * h) ^ 2) ^ m := pow_le_pow_left₀ hp0.le hp m
      exact mul_le_mul hρ2 hpm (pow_nonneg hp0.le m) (sq_nonneg _)
    have hcont : Continuous (fun ρ : ℝ => ρ ^ 2 * cdP (ρ ^ 2) ^ m) := by
      unfold cdP cdQ; fun_prop
    have := intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (((k : ℝ) + 1) * h) ^ 2 * cdP (((k : ℝ) * h) ^ 2) ^ m))
      (fun ρ hρ => hmono ρ (by rwa [Set.uIcc_of_le hab]))
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, hb]
    simp only [smul_eq_mul]
    ring
  have hsplit : (∫ ρ in (0 : ℝ)..cdRc, ρ ^ 2 * cdP (ρ ^ 2) ^ m) =
      ∑ k ∈ Finset.range cdNR, ∫ ρ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), ρ ^ 2 * cdP (ρ ^ 2) ^ m := by
    have hcont : Continuous (fun ρ : ℝ => ρ ^ 2 * cdP (ρ ^ 2) ^ m) := by
      unfold cdP cdQ; fun_prop
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h)
      (μ := MeasureTheory.volume) (f := fun ρ : ℝ => ρ ^ 2 * cdP (ρ ^ 2) ^ m) (n := cdNR)
      (fun k _ => hcont.intervalIntegrable _ _)
    rw [this]
    simp only [Nat.cast_zero, zero_mul, hNR, hh500]
  have hpos : 0 ≤ 4 * π * cdD0 := by unfold cdD0; positivity
  unfold cdCoreB cdCoreRS
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) hpos

end GwPaper.Cr
