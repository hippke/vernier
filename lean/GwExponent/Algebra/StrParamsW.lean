-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs

/-!
# Low-degree tail factor at the window start 8 (package `StrParamsW`)

`winErr m h 8 = ∑_{1 ≤ j < 8} √(260 h^{2j} / (m j!)) ≤ 7 √260 h⁷ / √m` for `h ≥ 1` (the box-8 part is empty).

Proof plan. `unfold winErr`; `min 8 8 = 8`; `Finset.Ico_self`, `Finset.sum_empty`; each of the 7 terms:
`h^{2j} ≤ h^{14}` (`pow_le_pow_right₀`, `h ≥ 1`), `j! ≥ 1`, `Real.sqrt_le_sqrt`, `Real.sqrt_div`, `Real.sqrt_mul`,
`Real.sqrt (h^14) = h^7` (`Real.sqrt_sq` after `pow_mul`); `Finset.sum_le_card_nsmul`, `Finset.card_Ico` = 7.
(The same computation is the first half of CircBTail's `winErr_le`, which needs `j0 ≥ 9`.)
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `√(h^14) = h^7` for `h ≥ 0`. -/
private lemma sqrt_pow_fourteen {h : ℝ} (hh : 0 ≤ h) : Real.sqrt (h ^ 14) = h ^ 7 := by
  rw [show h ^ 14 = (h ^ 7) ^ 2 by ring]
  exact Real.sqrt_sq (pow_nonneg hh 7)

/-- Each term `√(260 h^{2j} / (m j!))` with `1 ≤ j < 8` is at most `√260 h^7 / √m`, for `h ≥ 1`. -/
private lemma term_le_box {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) {j : ℕ} (hj : j ∈ Ico 1 8) :
    Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) ≤
      Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
  rw [Finset.mem_Ico] at hj
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ h := by linarith
  have hpow : h ^ (2 * j) ≤ h ^ 14 := pow_le_pow_right₀ hh (by omega)
  have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h1 : 260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)) ≤ 260 * h ^ 14 / (m : ℝ) := by
    calc 260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))
        ≤ 260 * h ^ (2 * j) / (m : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm' (le_mul_of_one_le_right hm'.le hfac)
      _ ≤ 260 * h ^ 14 / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hm'.le
  calc Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
      ≤ Real.sqrt (260 * h ^ 14 / (m : ℝ)) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), sqrt_pow_fourteen h0]

theorem winErr_eight_le (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) :
    winErr m h 8 ≤ 7 * Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
  unfold winErr
  rw [min_self, Finset.Ico_self, Finset.sum_empty, add_zero]
  calc ∑ j ∈ Ico 1 8, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
      ≤ (Ico 1 8).card • (Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_card_nsmul _ _ _ (fun j hj => term_le_box hm hh hj)
    _ = 7 * Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
        rw [Nat.card_Ico, nsmul_eq_mul]
        norm_num
        ring

end GwExponent.Algebra
