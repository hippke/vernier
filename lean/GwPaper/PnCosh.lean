-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnCosh: elementary bounds for the second moment and for fourth-power sums

Statements.
* `pn_one_le_prod_cosh`: `1 ≤ Π_j cosh(a_j²)`.
* `pn_prod_cosh_le`: `Π_j cosh(a_j²) ≤ exp((Σ_j a_j⁴)/2)`.
* `pn_sum_pow_four_le`: if `a_j² ≤ c` for all `j`, then `Σ_j a_j⁴ ≤ c · Σ_j a_j²`.
* `pn_spread_sum_sq`, `pn_spread_sum_pow_four`: for `Λ ≥ 0` and `k ≥ 1`, the spread vector `(√(Λ/k))_j` has
  `Σ_j (√(Λ/k))² = Λ` and `Σ_j (√(Λ/k))⁴ = Λ²/k`.

Proof plan.
* `pn_one_le_prod_cosh`: `Finset.one_le_prod'`-type lemma for ordered comm monoids does not apply to `ℝ` directly; use
  `Finset.prod_le_prod` against the constant `1` (`Finset.prod_const_one`) with `Real.one_le_cosh`.
* `pn_prod_cosh_le`: `Finset.prod_le_prod (fun j _ => (Real.cosh_pos _).le) (fun j _ => Real.cosh_le_exp_half_sq (a j ^ 2))`,
  then `(a_j²)² = a_j⁴` (`← pow_mul`), `← Real.exp_sum`, `Finset.sum_div`.
* `pn_sum_pow_four_le`: `Finset.mul_sum`, `Finset.sum_le_sum`; `a⁴ = a² · a² ≤ c · a²` (`mul_le_mul_of_nonneg_right`, `sq_nonneg`).
* spread: `Real.sq_sqrt (div_nonneg hΛ k.cast_nonneg)`; `(√x)⁴ = x²` (`pow_mul`/`show 4 = 2*2`); `Finset.sum_const`,
  `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`; `field_simp` with `(k:ℝ) ≠ 0`.

Helper lemmas: `private` or prefix `pnCosh_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_one_le_prod_cosh {k : ℕ} (a : Fin k → ℝ) : 1 ≤ ∏ j, Real.cosh (a j ^ 2) := by
  exact Finset.one_le_prod₀ fun j _ => Real.one_le_cosh _

theorem pn_prod_cosh_le {k : ℕ} (a : Fin k → ℝ) :
    ∏ j, Real.cosh (a j ^ 2) ≤ Real.exp ((∑ j, a j ^ 4) / 2) := by
  calc ∏ j, Real.cosh (a j ^ 2) ≤ ∏ j, Real.exp (a j ^ 4 / 2) := by
        refine Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le) (fun j _ => ?_)
        have h := Real.cosh_le_exp_half_sq (a j ^ 2)
        have e : (a j ^ 2) ^ 2 / 2 = a j ^ 4 / 2 := by ring
        rw [e] at h
        exact h
    _ = Real.exp (∑ j, a j ^ 4 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp ((∑ j, a j ^ 4) / 2) := by rw [Finset.sum_div]

theorem pn_sum_pow_four_le {k : ℕ} (a : Fin k → ℝ) (c : ℝ) (hc : ∀ j, a j ^ 2 ≤ c) :
    ∑ j, a j ^ 4 ≤ c * ∑ j, a j ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : a j ^ 4 = a j ^ 2 * a j ^ 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

theorem pn_spread_sum_sq (k : ℕ) (hk : 1 ≤ k) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∑ _j : Fin k, √(Λ / k) ^ 2 = Λ := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ j : Fin k, √(Λ / k) ^ 2 = Λ / k := fun j =>
    Real.sq_sqrt (div_nonneg hΛ (Nat.cast_nonneg k))
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem pn_spread_sum_pow_four (k : ℕ) (hk : 1 ≤ k) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∑ _j : Fin k, √(Λ / k) ^ 4 = Λ ^ 2 / k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ j : Fin k, √(Λ / k) ^ 4 = (Λ / k) ^ 2 := fun j => by
    rw [show √(Λ / k) ^ 4 = (√(Λ / k) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg hΛ (Nat.cast_nonneg k))]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

end GwPaper.Pm
