-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegCoeff
import GwExponent.Algebra.NegNorm

/-!
# Part `Neg`, package 5: the identity and the norms of Thm CE (a), (b)

Source: `LSH3.md` sect. 1, Thm CE (a), (b).
(a) `P₁ + P₂ + P₃ = η s e (v + w)`, so `‖P₁ + P₂ + P₃‖ = √2 η s`; (b) `‖P₁‖, ‖P₂‖ ≥ 1` (the `g u` coefficient is `±1`), `‖P₃‖ = √2 s`.
Each `P_t` is a term along `π_t`.

Plan.
* `neg_sum_eq`, `neg_P3_eq`: rewrite the right side with `neg_monomial_eq` (NegMon); unfold `negP1 negP2 negP3 qtLin`,
  `Fin.sum_univ_five`, `Matrix.cons_val_*` (`simp`), then `ring`.
* `negP1_along` etc.: `⟨_, _, ?_, ?_, rfl⟩`; each side condition: `intro y hy; fin_cases y <;> simp_all [negPi1]` (or `decide`).
* `negNorm_sum`: `neg_sum_eq`, `negNormSq_two negMon_13_ne_14`, then `√((ηs)² + (ηs)²) = √2 · ηs`:
  `Real.sqrt_mul_self`-style: rewrite as `√(2 · (ηs)²) = √2 · √((ηs)²) = √2 · |ηs|`, `abs_of_nonneg (mul_nonneg hη hs)`.
* `one_le_negNorm_P1`: `negNormSq_ge_fin` with `r = 1`, `m = fun _ => negMon 0 2` (injective on `Fin 1`: `Subsingleton`),
  coefficient `= 1 * 1 + 0 * 0 = 1` by `neg_coeff_qtLin_mul` (with `(0 : Fin 5) ≠ 2` by `decide`); so `1 ≤ negNormSq`, then
  `Real.one_le_sqrt`/`Real.le_sqrt` (`1 = √1`). `P₂`: coefficient `1 · (-1) = -1`, square `1`.
* `negNorm_P3`: `neg_P3_eq`, `negNormSq_two negMon_03_ne_04`, `(-s)² + (-s)² = 2 s²`, as for `negNorm_sum`.
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- The three terms add up to `η s e (v + w)`, the `g`-parts of `P₁ + P₂` cancelling against `P₃`. -/
theorem neg_sum_eq (η s : ℝ) :
    negP1 η s + negP2 η s + negP3 s = monomial (negMon 1 3) (η * s) + monomial (negMon 1 4) (η * s) := by
  rw [neg_monomial_eq, neg_monomial_eq]
  simp only [negP1, negP2, negP3, qtLin, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, map_mul, map_neg, map_one, map_zero]
  ring

/-- `P₃ = (-s g)(v + w)`, written as two monomials. -/
theorem neg_P3_eq (s : ℝ) :
    negP3 s = monomial (negMon 0 3) (-s) + monomial (negMon 0 4) (-s) := by
  rw [neg_monomial_eq, neg_monomial_eq]
  simp only [negP3, qtLin, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, map_neg, map_one, map_zero]
  ring

theorem negP1_along (η s : ℝ) : NegAlong negPi1 (negP1 η s) := by
  refine ⟨![1, η, 0, 0, 0], ![0, 0, 1, s, 0], ?_, ?_, rfl⟩
  · intro y hy
    fin_cases y <;> simp_all [negPi1]
  · intro y hy
    fin_cases y <;> simp_all [negPi1]

theorem negP2_along (η s : ℝ) : NegAlong negPi2 (negP2 η s) := by
  refine ⟨![1, η, 0, 0, 0], ![0, 0, -1, 0, s], ?_, ?_, rfl⟩
  · intro y hy
    fin_cases y <;> simp_all [negPi2]
  · intro y hy
    fin_cases y <;> simp_all [negPi2]

theorem negP3_along (s : ℝ) : NegAlong negPi3 (negP3 s) := by
  refine ⟨![-s, 0, 0, 0, 0], ![0, 0, 0, 1, 1], ?_, ?_, rfl⟩
  · intro y hy
    fin_cases y <;> simp_all [negPi3]
  · intro y hy
    fin_cases y <;> simp_all [negPi3]

/-- `‖P₁ + P₂ + P₃‖ = √2 η s`: two monomials with coefficients `η s`. -/
theorem negNorm_sum {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) :
    negNorm (negP1 η s + negP2 η s + negP3 s) = Real.sqrt 2 * (η * s) := by
  rw [neg_sum_eq, negNorm, negNormSq_two negMon_13_ne_14]
  have h : (η * s) ^ 2 + (η * s) ^ 2 = 2 * (η * s) ^ 2 := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq (mul_nonneg hη hs)]

/-- The coefficient of `g u` in `P₁` is `1`, so `‖P₁‖² ≥ 1`. -/
theorem one_le_negNorm_P1 (η s : ℝ) : 1 ≤ negNorm (negP1 η s) := by
  have hc : (negP1 η s).coeff (negMon 0 2) = 1 := by
    unfold negP1
    rw [neg_coeff_qtLin_mul _ _ (show (0 : Fin 5) ≠ 2 by decide)]
    simp
  have hsq : 1 ≤ negNormSq (negP1 η s) := by
    have := negNormSq_ge_fin (negP1 η s) (fun _ : Fin 1 => negMon 0 2) (fun x y _ => Subsingleton.elim x y)
    simpa [hc] using this
  unfold negNorm
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (negNormSq (negP1 η s)) := Real.sqrt_le_sqrt hsq

/-- The coefficient of `g u` in `P₂` is `-1`, so `‖P₂‖² ≥ 1`. -/
theorem one_le_negNorm_P2 (η s : ℝ) : 1 ≤ negNorm (negP2 η s) := by
  have hc : (negP2 η s).coeff (negMon 0 2) = -1 := by
    unfold negP2
    rw [neg_coeff_qtLin_mul _ _ (show (0 : Fin 5) ≠ 2 by decide)]
    simp
  have hsq : 1 ≤ negNormSq (negP2 η s) := by
    have := negNormSq_ge_fin (negP2 η s) (fun _ : Fin 1 => negMon 0 2) (fun x y _ => Subsingleton.elim x y)
    simpa [hc] using this
  unfold negNorm
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (negNormSq (negP2 η s)) := Real.sqrt_le_sqrt hsq

/-- `‖P₃‖ = √2 s`: two monomials with coefficients `-s`. -/
theorem negNorm_P3 {s : ℝ} (hs : 0 ≤ s) : negNorm (negP3 s) = Real.sqrt 2 * s := by
  rw [neg_P3_eq, negNorm, negNormSq_two negMon_03_ne_04]
  have h : (-s) ^ 2 + (-s) ^ 2 = 2 * s ^ 2 := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hs]

end GwExponent.Algebra
