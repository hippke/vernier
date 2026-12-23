-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDefs

/-!
# Yg package: the log loss is absorbed by `D^η` in the growing-span regime `T ≤ D^b`

Statement `yg_growth`: for `C ≥ 0`, `a ∈ ℕ`, `b, κmax ∈ ℝ`, `η > 0` there is `D₀ ≥ 2` with
`C (1 + log T)^a κ⁶ D^{-12} ≤ D^{-12+η}` for all `D ≥ D₀`, `2 ≤ T ≤ D^b`, `0 ≤ κ ≤ κmax`.
Source:, plan item 5. Difficulty: easy-medium. (`b ≤ 0` is allowed: then no `T` qualifies.)

Proof plan. `δ := η / (2 (a + 1))` (`> 0`), `K := C · κmax⁶ · (1 + |b| / δ)^a ≥ 0`, `D₀ := max 2 ((K + 1) ^ (2 / η))`.
For `D ≥ D₀` (`D ≥ 2`, `log D ≥ 0`), `2 ≤ T ≤ D^b`, `0 ≤ κ ≤ κmax`:
1. `log T ≤ b log D ≤ |b| log D` (`Real.log_le_log (by linarith) hTD`, `Real.log_rpow (by linarith)`, `le_abs_self`,
   `mul_le_mul_of_nonneg_right`); `log D ≤ D^δ / δ` (`Real.log_le_rpow_div`), `1 ≤ D^δ` (`Real.one_le_rpow`), so
   `0 ≤ 1 + log T ≤ (1 + |b|/δ) D^δ` (`log T ≥ 0` from `T ≥ 2`).
2. `(1 + log T)^a ≤ (1 + |b|/δ)^a · D^{aδ}` (`pow_le_pow_left₀`, `mul_pow`, `← Real.rpow_natCast`, `← Real.rpow_mul`) and
   `D^{aδ} ≤ D^{η/2}` (`Real.rpow_le_rpow_of_exponent_le`, `a δ ≤ η/2` since `a/(a+1) ≤ 1`).
3. `κ⁶ ≤ κmax⁶` (`pow_le_pow_left₀ hκ hκm 6`); so `C (1+log T)^a κ⁶ ≤ K D^{η/2}` (`mul_le_mul`, nonnegativity).
4. `K + 1 ≤ D^{η/2}`: `((K+1)^(2/η))^(η/2) = K + 1` (`← Real.rpow_mul`, `field_simp`) and `Real.rpow_le_rpow` from
   `(K+1)^(2/η) ≤ D`. Hence `K D^{η/2} ≤ D^{η/2} D^{η/2} = D^η` (`← Real.rpow_add`).
5. Multiply by `D^{-12} > 0` and `D^{-12} D^η = D^{-12+η}` (`← Real.rpow_add`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Polylogarithmic factors in `T ≤ D^b` are absorbed by any power `D^η`. -/
theorem yg_growth (C : ℝ) (hC : 0 ≤ C) (a : ℕ) (b κmax η : ℝ) (hη : 0 < η) :
    ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ T : ℝ, 2 ≤ T → T ≤ D ^ b → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κmax →
      C * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ) ≤ D ^ (-12 + η) := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η / (2 * ((a : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hη' : η ≠ 0 := hη.ne'
  have hA : 0 ≤ 1 + |b| / δ := by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C * κmax ^ 6 * (1 + |b| / δ) ^ a := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (pow_nonneg hA a)
  refine ⟨max 2 ((K + 1) ^ (2 / η)), le_max_left _ _, ?_⟩
  intro D hD T hT2 hTD κ hκ0 hκm
  have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := by linarith
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  -- Step 1: log T ≤ |b| log D and 1 + log T ≤ (1 + |b|/δ) D^δ
  have hlogT : Real.log T ≤ |b| * Real.log D := by
    have h1 : Real.log T ≤ Real.log (D ^ b) :=
      Real.log_le_log (by linarith) hTD
    rw [Real.log_rpow hDpos] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self b) hlogD)
  have hlogD_le : Real.log D ≤ D ^ δ / δ := Real.log_le_rpow_div hDpos.le hδ
  have hDδ1 : 1 ≤ D ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hkey1 : 1 + Real.log T ≤ (1 + |b| / δ) * D ^ δ := by
    have h2 : |b| * Real.log D ≤ |b| * (D ^ δ / δ) :=
      mul_le_mul_of_nonneg_left hlogD_le (abs_nonneg b)
    have h3 : |b| * (D ^ δ / δ) = |b| / δ * D ^ δ := by ring
    rw [add_mul, one_mul]
    linarith
  -- Step 2: (1 + log T)^a ≤ (1 + |b|/δ)^a D^(η/2)
  have hexp : δ * a ≤ η / 2 := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h4 : δ * ((a : ℝ) + 1) = η / 2 := by
      rw [hδdef, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have h5 : δ * ((a : ℝ) + 1) = δ * a + δ := by ring
    linarith
  have hDa : (D ^ δ) ^ a = D ^ (δ * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
  have hpowA : (1 + Real.log T) ^ a ≤ (1 + |b| / δ) ^ a * D ^ (η / 2) := by
    calc (1 + Real.log T) ^ a ≤ ((1 + |b| / δ) * D ^ δ) ^ a :=
          pow_le_pow_left₀ (by linarith) hkey1 a
      _ = (1 + |b| / δ) ^ a * D ^ (δ * a) := by rw [mul_pow, hDa]
      _ ≤ (1 + |b| / δ) ^ a * D ^ (η / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (pow_nonneg hA a)
  -- Step 3: C (1 + log T)^a κ^6 ≤ K D^(η/2)
  have hstep3 : C * (1 + Real.log T) ^ a * κ ^ 6 ≤ K * D ^ (η / 2) := by
    have hκ6 : κ ^ 6 ≤ κmax ^ 6 := pow_le_pow_left₀ hκ0 hκm 6
    have hDh : 0 ≤ D ^ (η / 2) := Real.rpow_nonneg hDpos.le _
    have hκm0 : 0 ≤ κmax ^ 6 := le_trans (pow_nonneg hκ0 6) hκ6
    have h1 : C * (1 + Real.log T) ^ a * κ ^ 6 ≤
        C * ((1 + |b| / δ) ^ a * D ^ (η / 2)) * κmax ^ 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpowA hC) hκ6 (pow_nonneg hκ0 6)
        (mul_nonneg hC (mul_nonneg (pow_nonneg hA a) hDh))
    have h2 : C * ((1 + |b| / δ) ^ a * D ^ (η / 2)) * κmax ^ 6 = K * D ^ (η / 2) := by
      rw [hKdef]; ring
    linarith
  -- Step 4: K + 1 ≤ D^(η/2), hence K D^(η/2) ≤ D^η
  have hK1 : K + 1 ≤ D ^ (η / 2) := by
    have hD0 : (K + 1) ^ (2 / η) ≤ D := le_trans (le_max_right _ _) hD
    have h6 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hD0
      (by positivity : (0 : ℝ) ≤ η / 2)
    rw [← Real.rpow_mul (by linarith), show 2 / η * (η / 2) = 1 by field_simp,
      Real.rpow_one] at h6
    exact h6
  have hKD : K * D ^ (η / 2) ≤ D ^ η := by
    have hpos : 0 ≤ D ^ (η / 2) := Real.rpow_nonneg hDpos.le _
    have hKle : K ≤ D ^ (η / 2) := by linarith
    calc K * D ^ (η / 2) ≤ D ^ (η / 2) * D ^ (η / 2) :=
          mul_le_mul_of_nonneg_right hKle hpos
      _ = D ^ η := by rw [← Real.rpow_add hDpos, add_halves]
  -- Step 5: multiply by D^(-12)
  have hm : 0 ≤ D ^ (-12 : ℝ) := Real.rpow_nonneg hDpos.le _
  calc C * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ)
      ≤ (K * D ^ (η / 2)) * D ^ (-12 : ℝ) := mul_le_mul_of_nonneg_right hstep3 hm
    _ ≤ D ^ η * D ^ (-12 : ℝ) := mul_le_mul_of_nonneg_right hKD hm
    _ = D ^ (-12 + η) := by rw [Real.rpow_add hDpos]; ring

end GwExponent.Algebra
