-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcLagBasic
import GwPaper.CcLagComb

/-!
# CcLagOrth: orthogonality of the Laguerre polynomials `L_m^{(1)}` (package)

Statements (`w(x) = x e^{-x}` on `(0, ∞)`):
* `cc_integral_lag_pow`: `∫ L_m x^j w = Σ_k (-1)^k C(m+1, m-k) (k+j+1)!/k!`;
* `cc_integral_lag_pow_lt`: `∫ L_m x^j w = 0` for `j < m`;
* `cc_lag_orth`: `∫ L_m L_n w = δ_{mn} (m+1)`.

Source: the U5 correlated-field notes, Lemma I2/I4 ("orthogonal Laguerre polynomials, norm m+1").

## Proof plan
1. `cc_integral_lag_pow`: unfold `lagL`, `Finset.sum_mul`, `integral_finsetSum` (each term integrable by
   `CcGamma.cc_integrableOn_pow_exp_w` with `c = 0`), pull constants out (`integral_const_mul`), and
   `CcGamma.cc_integral_pow_w (k + j)`: `∫ x^k x^j w = (k+j+1)!` (`pow_add`; `setIntegral_congr_fun` to fix the shape).
2. `cc_integral_lag_pow_lt`: step 1 and `CcLagComb.cc_lag_comb_lt`.
3. `cc_lag_orth`: WLOG `n ≤ m` (symmetry by `mul_comm`, `if` symmetric). Expand `L_n` (the second factor) as
   `Σ_{j ≤ n} a_{n,j} x^j` with `a_{n,j} = (-1)^j C(n+1, n-j)/j!`; `integral_finsetSum` (integrability from
   CcLagBasic) gives `∫ L_m L_n w = Σ_{j ≤ n} a_{n,j} ∫ L_m x^j w`.
   * `n < m`: every `j ≤ n < m`, all terms vanish by step 2.
   * `n = m`: terms `j < m` vanish; the `j = m` term is `a_{m,m} S(m,m) = ((-1)^m/m!) (-1)^m (m+1)! = m+1`
     (`CcLagComb.cc_lag_comb_eq`, `Nat.choose_self`/`Nat.sub_self`, `Nat.factorial_succ`, `field_simp`, `(-1)^m * (-1)^m = 1`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cclo_term_int (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * (x * Real.exp (-x))) (Ioi 0) := by
  have h := cc_integrableOn_pow_exp_w n (c := 0) (by norm_num)
  simpa using h

private theorem cclo_expand (m j : ℕ) (x : ℝ) :
    lagL m x * x ^ j * x * Real.exp (-x) =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
          (x ^ (k + j) * (x * Real.exp (-x))) := by
  unfold lagL
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [pow_add]
  ring

private theorem cclo_int (m j : ℕ) :
    IntegrableOn (fun x : ℝ => lagL m x * x ^ j * x * Real.exp (-x)) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) / (k.factorial : ℝ)) *
          (x ^ (k + j) * (x * Real.exp (-x)))) (Ioi 0) :=
    integrable_finsetSum _ (fun k _ => (cclo_term_int (k + j)).const_mul _)
  exact h.congr_fun (fun x _ => (cclo_expand m j x).symm) measurableSet_Ioi

theorem cc_integral_lag_pow (m j : ℕ) :
    ∫ x in Ioi (0 : ℝ), lagL m x * x ^ j * x * Real.exp (-x) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) *
        ((k + j + 1).factorial : ℝ) / (k.factorial : ℝ) := by
  simp_rw [cclo_expand]
  rw [integral_finsetSum _ (fun k _ => (cclo_term_int (k + j)).const_mul _)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul, cc_integral_pow_w (k + j)]
  ring

theorem cc_integral_lag_pow_lt {m j : ℕ} (hj : j < m) :
    ∫ x in Ioi (0 : ℝ), lagL m x * x ^ j * x * Real.exp (-x) = 0 := by
  rw [cc_integral_lag_pow]
  exact cc_lag_comb_lt hj

private theorem cclo_orth_le {n m : ℕ} (h : n ≤ m) :
    ∫ x in Ioi (0 : ℝ), lagL m x * lagL n x * x * Real.exp (-x) = if m = n then (m : ℝ) + 1 else 0 := by
  have hexp : ∀ x : ℝ, lagL m x * lagL n x * x * Real.exp (-x) =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ j * ((n + 1).choose (n - j) : ℝ) / (j.factorial : ℝ)) *
          (lagL m x * x ^ j * x * Real.exp (-x)) := by
    intro x
    have hn : lagL n x = ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * ((n + 1).choose (n - j) : ℝ) * x ^ j / (j.factorial : ℝ) := rfl
    rw [hn, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun j _ => (cclo_int m j).const_mul _)]
  simp_rw [integral_const_mul]
  rcases h.lt_or_eq with hlt | heq
  · rw [if_neg (by omega : ¬ m = n)]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have : j < m := by have := Finset.mem_range.mp hj; omega
    rw [cc_integral_lag_pow_lt this, mul_zero]
  · subst heq
    rw [Finset.sum_range_succ, if_pos rfl]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [cc_integral_lag_pow_lt (Finset.mem_range.mp hj), mul_zero]), zero_add,
      cc_integral_lag_pow, Nat.sub_self, Nat.choose_zero_right]
    have hc := cc_lag_comb_eq n
    have hm : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [hc, Nat.factorial_succ]
    push_cast
    have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    field_simp
    rw [sq]
    exact this

theorem cc_lag_orth (m n : ℕ) :
    ∫ x in Ioi (0 : ℝ), lagL m x * lagL n x * x * Real.exp (-x) = if m = n then (m : ℝ) + 1 else 0 := by
  rcases le_total n m with h | h
  · exact cclo_orth_le h
  · have := cclo_orth_le h
    have e : ∀ x : ℝ, lagL m x * lagL n x * x * Real.exp (-x) = lagL n x * lagL m x * x * Real.exp (-x) := by
      intro x; ring
    simp_rw [e]
    rw [this]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [if_neg hmn, if_neg (Ne.symm hmn)]

end GwPaper.Cr
