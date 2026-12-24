-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the simulated per-sample law `qS` (package)

For `|a| ≤ 1/2` and `|g i| ≤ 1`: `qS ≥ 2^{-B}/4 > 0`, `∑ qS = 1`, and `qS` at `a = 0` is uniform `2^{-(B+1)}`.

Proof plan. `|sgn s · a · g| ≤ 1/2` (`abs_mul`, `sgn` is `±1`), so the numerator is `≥ 1/2`. Sum: split
`Bool × Fin (2^B)` (`Fintype.sum_prod_type`, `Fintype.sum_bool`): the `±` terms cancel, `∑_k 1/2^B = 1`
(`Finset.sum_const`, `Finset.card_fin`). `a = 0`: `simp [qS]; ring`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_qS_pos (B t : ℕ) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) {a : ℝ} (ha : |a| ≤ 1 / 2)
    (d : Bool × Fin (2 ^ B)) : 1 / (4 * 2 ^ B) ≤ qS B t g a d := by
  have hs : |sgn d.1| = 1 := by
    cases d.1 <;> simp [sgn]
  have key : |sgn d.1 * a * g (topBits B t d.2.val)| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, hs, one_mul]
    calc |a| * |g (topBits B t d.2.val)| ≤ (1 / 2) * 1 :=
          mul_le_mul ha (hg _) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hlo : -(1 / 2) ≤ sgn d.1 * a * g (topBits B t d.2.val) := (abs_le.mp key).1
  have hpos : (0 : ℝ) < 2 ^ B := by positivity
  have h3 : (1 / 4 : ℝ) ≤ (1 + sgn d.1 * a * g (topBits B t d.2.val)) / 2 := by linarith
  have h4 := div_le_div_of_nonneg_right h3 hpos.le
  have e : (1 : ℝ) / (4 * 2 ^ B) = (1 / 4) / 2 ^ B := by rw [div_div]
  unfold qS
  rw [e]
  exact h4

theorem yw_qS_sum (B t : ℕ) (g : ℕ → ℝ) (a : ℝ) : ∑ d, qS B t g a d = 1 := by
  have h : ∀ k : Fin (2 ^ B), qS B t g a (true, k) + qS B t g a (false, k) = 1 / 2 ^ B := by
    intro k
    unfold qS
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    have hpos : (2 : ℝ) ^ B ≠ 0 := by positivity
    field_simp
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

theorem yw_qS_zero (B t : ℕ) (g : ℕ → ℝ) (d : Bool × Fin (2 ^ B)) : qS B t g 0 d = 1 / 2 ^ (B + 1) := by
  unfold qS
  simp only [mul_zero, zero_mul, add_zero]
  rw [pow_succ]
  ring

end GwPaper.Yw
