-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRound

/-!
# Nv: repeated squaring of `exp` bounds

From `L/q ≤ exp y` (resp. `exp y ≤ U/q`) the `k`-fold rounded squaring bounds `exp (2^k y)`.

Proof plan.
* `sqLo_succ`, `sqHi_succ`: `sqLo q (k+1) L = sqLo q k (L*L/q)` by `rfl` (same for `sqHi`).
* `sqLo_le`: induction on `k` generalizing `L y`. Step: `(L*L/q : ℕ)/q ≤ (L/q)^2 ≤ exp(y)^2 = exp(2y)`
  (`natDiv_le`, `field_simp`, `mul_le_mul` with `L/q ≥ 0`, `← Real.exp_add`, `two_mul`); then the
  induction hypothesis at `2y`, and `2^(k+1) * y = 2^k * (2*y)` (`pow_succ`, `ring`).
* `le_sqHi`: same with `le_natDiv_succ`, `mul_le_mul` (needs `0 ≤ exp y`, `exp_pos`).
-/

open Real

namespace GwPaper.Nv

theorem sqLo_le {q : ℕ} (hq : 0 < q) : ∀ (k L : ℕ) (y : ℝ), (L : ℝ) / q ≤ Real.exp y →
    (sqLo q k L : ℝ) / q ≤ Real.exp (2 ^ k * y) := by
  intro k
  induction k with
  | zero =>
    intro L y h
    show (L : ℝ) / q ≤ Real.exp (2 ^ 0 * y)
    rw [pow_zero, one_mul]
    exact h
  | succ k ih =>
    intro L y h
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have h0 : (0 : ℝ) ≤ (L : ℝ) / q := by positivity
    have hstep : ((L * L / q : ℕ) : ℝ) / q ≤ Real.exp (2 * y) := by
      have h1 : ((L * L / q : ℕ) : ℝ) ≤ (L : ℝ) * L / q := by
        have := natDiv_le (L * L) q
        push_cast at this
        exact this
      have h2 : ((L * L / q : ℕ) : ℝ) / q ≤ (L : ℝ) * L / q / q := by
        gcongr
      have h3 : (L : ℝ) * L / q / q = ((L : ℝ) / q) ^ 2 := by ring
      have h4 : ((L : ℝ) / q) ^ 2 ≤ Real.exp y ^ 2 := pow_le_pow_left₀ h0 h 2
      have h5 : Real.exp y ^ 2 = Real.exp (2 * y) := by
        rw [two_mul, Real.exp_add, sq]
      linarith
    have hih := ih (L * L / q) (2 * y) hstep
    have e : (2 : ℝ) ^ (k + 1) * y = 2 ^ k * (2 * y) := by ring
    rw [e]
    exact hih

theorem le_sqHi {q : ℕ} (hq : 0 < q) : ∀ (k U : ℕ) (y : ℝ), Real.exp y ≤ (U : ℝ) / q →
    Real.exp (2 ^ k * y) ≤ (sqHi q k U : ℝ) / q := by
  intro k
  induction k with
  | zero =>
    intro U y h
    show Real.exp (2 ^ 0 * y) ≤ (U : ℝ) / q
    rw [pow_zero, one_mul]
    exact h
  | succ k ih =>
    intro U y h
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have h0 : (0 : ℝ) ≤ Real.exp y := (Real.exp_pos y).le
    have hX : (U : ℝ) * U / q ≤ ((U * U / q + 1 : ℕ) : ℝ) := by
      have := le_natDiv_succ (U * U) hq
      push_cast at this ⊢
      linarith
    have hstep : Real.exp (2 * y) ≤ ((U * U / q + 1 : ℕ) : ℝ) / q := by
      have h4 : Real.exp y ^ 2 ≤ ((U : ℝ) / q) ^ 2 := pow_le_pow_left₀ h0 h 2
      have h3 : ((U : ℝ) / q) ^ 2 = (U : ℝ) * U / q / q := by ring
      have h2 : (U : ℝ) * U / q / q ≤ ((U * U / q + 1 : ℕ) : ℝ) / q := by
        gcongr
      have h5 : Real.exp y ^ 2 = Real.exp (2 * y) := by
        rw [two_mul, Real.exp_add, sq]
      linarith
    have hih := ih (U * U / q + 1) (2 * y) hstep
    have e : (2 : ℝ) ^ (k + 1) * y = 2 ^ k * (2 * y) := by ring
    rw [e]
    exact hih

end GwPaper.Nv
