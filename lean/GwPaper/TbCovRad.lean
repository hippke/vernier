-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbCovRad`: the covering radius of `truncOct` is `√5/2`

Statements:
* `tb_cov_core` (proved here): `0 ≤ c ≤ b ≤ a ≤ 1`, `a + b + c ≤ 3/2` → `a² + b² + c² ≤ 5/4`;
* `tb_abs_sum_le`: `x ∈ truncOct` → `|x 0| + |x 1| + |x 2| ≤ 3/2`;
* `tb_cov_rad`: `x ∈ truncOct` → `sqn x ≤ 5/4` (equality at the vertices, the permutations of `(±1, ±1/2, 0)`).

Proof plan.
1. `tb_abs_sum_le`: `|x0| + |x1| + |x2|` equals `|x0 + s1 x1 + s2 x2|` for the signs making all terms
   nonnegative; do the 8 sign cases with `abs_cases`/`le_total 0 (x i)` and use the matching conjunct of
   `hx` (`|x0 + x1 + x2|`, `|x0 + x1 - x2|`, `|x0 - x1 + x2|`, `|x0 - x1 - x2|`, each `≤ 3/2`, via `abs_le.1`);
   `simp only [abs_of_nonneg, abs_of_nonpos]` then `linarith`.
2. `tb_cov_rad`: set `a = |x 0|` etc. (`sq_abs`: `x i ^ 2 = |x i| ^ 2`), `0 ≤ |x i| ≤ 1` from `hx.1 i`, sum bound from
   1; sort the three numbers: `rcases le_total |x 0| |x 1|` etc. (6 orders) and apply `tb_cov_core` with the
   arguments permuted (`linarith` to match the sum and the squares). `rw [tb_sqn_eq]` first.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cov_core (a b c : ℝ) (hc : 0 ≤ c) (hab : b ≤ a) (hbc : c ≤ b) (ha1 : a ≤ 1)
    (h : a + b + c ≤ 3 / 2) : a ^ 2 + b ^ 2 + c ^ 2 ≤ 5 / 4 := by
  nlinarith [mul_nonneg hc (sub_nonneg.2 hbc), mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hab),
    mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hbc), mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 h),
    mul_nonneg (sub_nonneg.2 h) (le_trans hc hbc), mul_nonneg (sub_nonneg.2 ha1) (le_trans hc hbc)]

theorem tb_abs_sum_le (x : Fin 3 → ℝ) (hx : x ∈ truncOct) : |x 0| + |x 1| + |x 2| ≤ 3 / 2 := by
  simp only [truncOct, Set.mem_ofPred_eq] at hx
  obtain ⟨-, h1, h2, h3, h4⟩ := hx
  obtain ⟨e1a, e1b⟩ := abs_le.1 h1
  obtain ⟨e2a, e2b⟩ := abs_le.1 h2
  obtain ⟨e3a, e3b⟩ := abs_le.1 h3
  obtain ⟨e4a, e4b⟩ := abs_le.1 h4
  rcases abs_cases (x 0) with ⟨g0, -⟩ | ⟨g0, -⟩ <;>
    rcases abs_cases (x 1) with ⟨g1, -⟩ | ⟨g1, -⟩ <;>
    rcases abs_cases (x 2) with ⟨g2, -⟩ | ⟨g2, -⟩ <;>
    linarith

/-- Sorted form of the covering bound: `r ≤ q ≤ p ≤ 1`, `0 ≤ r`. -/
theorem tb_cov_sorted (p q r : ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    (hs : p + q + r ≤ 3 / 2) : p ^ 2 + q ^ 2 + r ^ 2 ≤ 5 / 4 :=
  tb_cov_core p q r hr hqp hrq hp hs

/-- Symmetric form of the covering bound: three nonnegative numbers `≤ 1` with sum `≤ 3/2`. -/
theorem tb_cov_sym (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hc1 : c ≤ 1) (h : a + b + c ≤ 3 / 2) : a ^ 2 + b ^ 2 + c ^ 2 ≤ 5 / 4 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | linarith [tb_cov_sorted a b c hc (by linarith) (by linarith) ha1 (by linarith)]
    | linarith [tb_cov_sorted a c b hb (by linarith) (by linarith) ha1 (by linarith)]
    | linarith [tb_cov_sorted b a c hc (by linarith) (by linarith) hb1 (by linarith)]
    | linarith [tb_cov_sorted b c a ha (by linarith) (by linarith) hb1 (by linarith)]
    | linarith [tb_cov_sorted c a b hb (by linarith) (by linarith) hc1 (by linarith)]
    | linarith [tb_cov_sorted c b a ha (by linarith) (by linarith) hc1 (by linarith)]

theorem tb_cov_rad (x : Fin 3 → ℝ) (hx : x ∈ truncOct) : sqn x ≤ 5 / 4 := by
  have hs := tb_abs_sum_le x hx
  have hb : ∀ i, |x i| ≤ 1 := by
    have hx' := hx
    simp only [truncOct, Set.mem_ofPred_eq] at hx'
    exact hx'.1
  have key := tb_cov_sym |x 0| |x 1| |x 2| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb 0) (hb 1)
    (hb 2) hs
  simp only [sq_abs] at key
  rw [tb_sqn_eq]
  linarith

end GwPaper.Ct
