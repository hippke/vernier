-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Monic

/-!
# CcLagComb: the alternating binomial sums behind Laguerre orthogonality (package)

Statements, with `S(m, j) = Σ_{k=0}^m (-1)^k C(m+1, m-k) (k+j+1)!/k!`:
* `cc_lag_comb_lt`: `S(m, j) = 0` for `j < m`;
* `cc_lag_comb_eq`: `S(m, m) = (-1)^m (m+1)!`.
(`S(m, j) = ∫ L_m(x) x^j · x e^{-x} dx`, see CcLagOrth.) Checked in exact rationals for `m ≤ 30`.

## Proof plan (finite differences, Mathlib `Mathlib/Algebra/Group/ForwardDiff.lean`)
1. `(k+j+1)!/k! = Q(k+1)` with `Q(i) = i (i+1) ⋯ (i+j) = Π_{l ∈ range (j+1)} (i + l)` (`Nat.factorial_mul_ascFactorial`
   or induction on `j` with `Nat.factorial_succ`); as reals `((k+j+1)! : ℝ)/(k! : ℝ) = Q(k+1)` (`Nat.cast_prod`,
   `div_eq_iff` with `Nat.factorial_ne_zero`).
2. Reindex `i = k + 1` (`Finset.sum_range_succ'` backwards / `Finset.sum_bij`) and `C(m+1, m-k) = C(m+1, k+1)`
   (`Nat.choose_symm_of_eq_add` / `Nat.choose_symm` with `k ≤ m`): `S(m,j) = Σ_{i=1}^{m+1} (-1)^{i-1} C(m+1, i) Q(i)`.
   Add the `i = 0` term, which is `0` because `Q(0) = 0` (factor `l = 0`): `S(m,j) = -Σ_{i=0}^{m+1} (-1)^i C(m+1,i) Q(i)`.
3. `fwdDiff_iter_eq_sum_shift` (step `h = 1`, base point `0`): `Δ^[m+1] Q 0 = Σ_i (-1)^(m+1-i) C(m+1,i) Q(i)`, so
   `S(m,j) = (-1)^m Δ^[m+1] Q 0` (sign bookkeeping: `(-1)^(m+1-i) = (-1)^(m+1) (-1)^i`, `pow_sub`/parity).
4. `Q` is the evaluation of the polynomial `P = Π_{l<j+1} (X + C l) ∈ ℝ[X]`, monic of `natDegree = j+1`
   (`Polynomial.natDegree_prod_of_monic`, `Polynomial.monic_X_add_C`). For `j < m`: `natDegree P = j+1 < m+1`,
   `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` gives `Δ^[m+1] P.eval = 0`.
   For `j = m`: `Polynomial.fwdDiff_iter_degree_eq_factorial` gives `Δ^[m+1] P.eval = (m+1)! • leadingCoeff = (m+1)!`.
5. Alternative if the polynomial API is awkward: `fwdDiff_iter_sum_mul_pow_eq_zero` / `fwdDiff_iter_pow_eq_zero_of_lt`
   after expanding `Q` in powers of `i` (Stirling numbers are not needed: only the degree and the top coefficient).
-/

open Finset

noncomputable section

namespace GwPaper.Cr

/-- The rising-factorial polynomial `Π_{l<j+1} (X + l)`. -/
private def cclcP (j : ℕ) : Polynomial ℝ := ∏ l ∈ Finset.range (j + 1), (Polynomial.X + Polynomial.C (l : ℝ))

private lemma cclcP_monic (j : ℕ) : (cclcP j).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun l _ => Polynomial.monic_X_add_C (l : ℝ))

private lemma cclcP_natDegree (j : ℕ) : (cclcP j).natDegree = j + 1 := by
  have := Polynomial.natDegree_prod_of_monic (Finset.range (j + 1))
    (fun l : ℕ => (Polynomial.X + Polynomial.C (l : ℝ)))
    (fun l _ => Polynomial.monic_X_add_C (l : ℝ))
  unfold cclcP
  rw [this]
  have h2 : ∀ l ∈ Finset.range (j + 1), (Polynomial.X + Polynomial.C (l : ℝ)).natDegree = 1 :=
    fun l _ => Polynomial.natDegree_X_add_C (l : ℝ)
  rw [Finset.sum_congr rfl h2]
  simp

private lemma cclcP_eval_zero (j : ℕ) : (cclcP j).eval 0 = 0 := by
  unfold cclcP
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos j)) (by simp)

private lemma cclcP_eval (j k : ℕ) :
    (cclcP j).eval ((k : ℝ) + 1) = ((k + j + 1).factorial : ℝ) / (k.factorial : ℝ) := by
  have h : ∀ j : ℕ, (cclcP j).eval ((k : ℝ) + 1) * (k.factorial : ℝ) = ((k + j + 1).factorial : ℝ) := by
    intro j
    induction j with
    | zero => simp [cclcP, Nat.factorial_succ]
    | succ j ih =>
      have : cclcP (j + 1) = cclcP j * (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) := by
        unfold cclcP; rw [Finset.prod_range_succ]
      rw [this, Polynomial.eval_mul, mul_right_comm, ih]
      have e : k + (j + 1) + 1 = (k + j + 1) + 1 := by ring
      rw [e, Nat.factorial_succ (k + j + 1)]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast; ring
  rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)]
  exact h j

private lemma cclc_main (m j : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) *
      ((k + j + 1).factorial : ℝ) / (k.factorial : ℝ) =
    (-1 : ℝ) ^ m * (fwdDiff 1)^[m + 1] (cclcP j).eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ' _ (m + 1), mul_add, Finset.mul_sum]
  have h0 : ((-1 : ℤ) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℕ)) • (cclcP j).eval (0 + (0 : ℕ) • (1 : ℝ)) = 0 := by
    simp [cclcP_eval_zero]
  rw [h0, mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (m + 1).choose (m - k) = (m + 1).choose (k + 1) := by
    rw [← Nat.choose_symm_of_eq_add]; omega
  have hp : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) = (-1) ^ k := by
    rw [← pow_add,
      show m + (m - k) = 2 * (m - k) + k by omega, pow_add, pow_mul]
    simp
  have hev : (cclcP j).eval (0 + (k + 1 : ℕ) • (1 : ℝ)) = ((k + j + 1).factorial : ℝ) / (k.factorial : ℝ) := by
    rw [← cclcP_eval]; congr 1; simp
  rw [zsmul_eq_mul, hev, hc, Nat.add_sub_add_right]
  push_cast
  rw [← hp]; ring

theorem cc_lag_comb_lt {m j : ℕ} (hj : j < m) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) *
      ((k + j + 1).factorial : ℝ) / (k.factorial : ℝ) = 0 := by
  rw [cclc_main, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by rw [cclcP_natDegree]; omega)]
  simp

theorem cc_lag_comb_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) *
      ((k + m + 1).factorial : ℝ) / (k.factorial : ℝ) = (-1 : ℝ) ^ m * ((m + 1).factorial : ℝ) := by
  rw [cclc_main]
  have := Polynomial.fwdDiff_iter_degree_eq_factorial (cclcP m)
  rw [cclcP_natDegree, (cclcP_monic m).leadingCoeff] at this
  rw [this]
  simp

end GwPaper.Cr
