-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbDefs

/-!
# IbCSq: `0 ≤ cSq n ≤ 4^{n+1}/(n!(n+2)!)` (package)

`cSq n = Σ_{j ≤ n} 1/(j!(j+1)!(n-j)!(n-j+1)!)`. For `j ≤ n` the summand is `C(n,j) C(n+2,j+1)/(n!(n+2)!)`
(`(n+2) - (j+1) = n - j + 1`), and `Σ_j C(n,j) = 2ⁿ`, `C(n+2,j+1) ≤ 2^{n+2}`, so `cSq n ≤ 2ⁿ 2^{n+2}/(n!(n+2)!)`.
(Exact value `C(2n+2,n+1)/(n!(n+2)!)` by Vandermonde; not needed.)
* `ib_cSq_term`, `ib_cSq_nonneg`, `ib_cSq_le`.

## Proof plan
1. `ib_cSq_term` (`j ≤ n`): from `Nat.choose_mul_factorial_mul_factorial hj : n.choose j * j ! * (n-j)! = n!` and the same for
   `(n+2).choose (j+1)` with `(n+2) - (j+1) = n - j + 1` (`omega`), cast to `ℝ` (`Nat.cast_mul`, `exact_mod_cast`);
   then `rw [div_eq_div_iff (by positivity) (by positivity)]` and `nlinarith`/`linear_combination` of the two identities
   (or substitute `n! = …`, `(n+2)! = …` and `field_simp`; `ring`).
2. `ib_cSq_nonneg`: `Finset.sum_nonneg`, `positivity`.
3. `ib_cSq_le`: `unfold cSq`; `Finset.sum_congr` with `ib_cSq_term` (`Finset.mem_range`, `Nat.lt_succ_iff`);
   `← Finset.sum_div`; `div_le_div_of_nonneg_right _ (by positivity)`;
   `Σ_j C(n,j) C(n+2,j+1) ≤ Σ_j C(n,j) 2^{n+2} = 2ⁿ 2^{n+2} = 4^{n+1}`:
   `Finset.sum_le_sum` with `Nat.choose_le_two_pow (n+2) (j+1)` (cast: `exact_mod_cast`), `← Finset.sum_mul`,
   `Nat.sum_range_choose n` (cast with `Nat.cast_sum`), `pow_add`, `show (4:ℝ)^(n+1) = 2^n * 2^(n+2)` by
   `rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; ring_nf`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_cSq_term {n j : ℕ} (hj : j ≤ n) :
    1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n - j).factorial : ℝ) * ((n - j + 1).factorial : ℝ)) =
      ((n.choose j : ℕ) : ℝ) * (((n + 2).choose (j + 1) : ℕ) : ℝ) /
        ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by
  have h1 : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h2 : ((n + 2).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * ((n - j + 1).factorial : ℝ)
      = ((n + 2).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := n + 2) (k := j + 1) (by omega)
    rw [show n + 2 - (j + 1) = n - j + 1 by omega] at this
    exact_mod_cast this
  rw [← h1, ← h2]
  have a : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have b : (0:ℝ) < (j+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have c : (0:ℝ) < (n-j).factorial := by exact_mod_cast Nat.factorial_pos _
  have d : (0:ℝ) < (n-j+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have e : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have f : (0:ℝ) < (n+2).choose (j+1) := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp

theorem ib_cSq_nonneg (n : ℕ) : 0 ≤ cSq n := by
  unfold cSq
  exact Finset.sum_nonneg (fun j _ => by positivity)

theorem ib_cSq_le (n : ℕ) :
    cSq n ≤ (4 : ℝ) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by
  unfold cSq
  have hs : ∑ j ∈ Finset.range (n + 1),
      1 / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n - j).factorial : ℝ) * ((n - j + 1).factorial : ℝ))
      = (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (((n + 2).choose (j + 1) : ℕ) : ℝ)) /
        ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact ib_cSq_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (((n + 2).choose (j + 1) : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * (2:ℝ) ^ (n + 2) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast Nat.choose_le_two_pow (n + 2) (j + 1)
    _ = (4:ℝ) ^ (n + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) = (2:ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this, ← pow_add, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring

end GwPaper.Ik
