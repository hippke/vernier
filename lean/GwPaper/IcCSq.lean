-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: closed form of `cSq` and the recursion of the second-moment coefficients `icT`

Package `IcCSq`.
* `ic_cSq_closed`: `cSq n = (2n+2)! / (n! ((n+1)!)² (n+2)!)` (the coefficients of `₀F₁(;2;z)² = I₁(2√z)²/z`).
* `ic_T_zero`, `ic_T_succ`: `icT λ 0 = 1`, `icT λ (n+1) = icT λ n · λ(2n+3)/((n+1)(n+3))`
  (`icT λ n = cSq n (λ/2)^n (n+1)!`).
* `ic_T_nonneg`: `0 ≤ icT λ n` for `λ ≥ 0`.

## Proof plan
* `ic_cSq_closed` (Vandermonde). Multiply each term of `cSq n` by `n! (n+2)!`:
  `n! (n+2)! / (j! (j+1)! (n-j)! (n-j+1)!) = C(n, j) · C(n+2, j+1)` for `j ≤ n`
  (`Nat.choose_mul_factorial_mul_factorial` twice: `C(n,j) j! (n-j)! = n!`, `C(n+2,j+1) (j+1)! (n+1-j)! = (n+2)!`,
  note `n + 2 - (j+1) = n - j + 1`). So `cSq n · n! (n+2)! = Σ_{j ≤ n} C(n,j) C(n+2, n+1-j)`
  (`Nat.choose_symm_of_eq_add`), which is `C(2n+2, n+1)` by `Nat.add_choose_eq` (`(n + (n+2)).choose (n+1) =
  Σ_{(i,l) ∈ antidiagonal (n+1)} C(n,i) C(n+2,l)`; the term `i = n+1` vanishes, `Nat.choose_eq_zero_of_lt`;
  `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`). Finally `C(2n+2, n+1) = (2n+2)!/((n+1)!)²`
  (`Nat.choose_mul_factorial_mul_factorial`, `two_mul`). Work in `ℕ` for the identity
  `(Σ_j C(n,j) C(n+2,j+1)) = C(2n+2,n+1)`, then cast and `field_simp` (all factorials are positive:
  `Nat.factorial_pos`).
* `ic_T_zero`: `cSq 0 = 1` by `simp [cSq]`; `pow_zero`, `Nat.factorial`.
* `ic_T_succ`: rewrite both `cSq` by `ic_cSq_closed`; `Nat.factorial_succ` for `(2n+4)! = (2n+4)(2n+3)(2n+2)!`,
  `(n+1)! = (n+1) n!`, `(n+2)! = (n+2)(n+1)!`, `(n+3)! = (n+3)(n+2)!`; `push_cast`; `field_simp`; `ring`.
* `ic_T_nonneg`: `cSq n ≥ 0` (sum of nonnegative terms, `Finset.sum_nonneg`, `positivity`), then `positivity`.
-/

open Real Finset

namespace GwPaper.Ik

private theorem iccsq_vand (n : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * (n + 2).choose (j + 1) = (2 * n + 2).choose (n + 1) := by
  have h := Nat.add_choose_eq n (n + 2) (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e : n + (n + 2) = 2 * n + 2 := by ring
  rw [e] at h
  rw [h, Finset.sum_range_succ _ (n + 1)]
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  congr 1
  apply Nat.choose_symm_of_eq_add
  omega

private theorem iccsq_term (n j : ℕ) (hj : j ≤ n) :
    (1 : ℝ) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ) * ((n - j).factorial : ℝ) *
      ((n - j + 1).factorial : ℝ)) * ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) =
    ((n.choose j * (n + 2).choose (j + 1) : ℕ) : ℝ) := by
  have h1 : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h2 : ((n + 2).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * ((n + 2 - (j + 1)).factorial : ℝ)
      = (n + 2).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ n + 2)
  have e : n + 2 - (j + 1) = n - j + 1 := by omega
  rw [e] at h2
  have p1 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
  have p2 : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have p3 : (0 : ℝ) < (n - j).factorial := by exact_mod_cast Nat.factorial_pos _
  have p4 : (0 : ℝ) < (n - j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [← h1, ← h2]
  push_cast
  field_simp

theorem ic_cSq_closed (n : ℕ) :
    cSq n = ((2 * n + 2).factorial : ℝ) /
      ((n.factorial : ℝ) * ((n + 1).factorial : ℝ) ^ 2 * ((n + 2).factorial : ℝ)) := by
  have hn : (0 : ℝ) < (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
    have := Nat.factorial_pos n
    have := Nat.factorial_pos (n + 2)
    positivity
  have key : cSq n * ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) =
      (((2 * n + 2).choose (n + 1) : ℕ) : ℝ) := by
    rw [← iccsq_vand n]
    unfold cSq
    rw [Finset.sum_mul]
    push_cast [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have := iccsq_term n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    push_cast at this
    exact this
  have hc : ((2 * n + 2).choose (n + 1) : ℝ) * ((n + 1).factorial : ℝ) * ((n + 1).factorial : ℝ)
      = (2 * n + 2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ 2 * n + 2)
    have e : 2 * n + 2 - (n + 1) = n + 1 := by omega
    rw [e] at this
    exact_mod_cast this
  have p1 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have : cSq n = (((2 * n + 2).choose (n + 1) : ℕ) : ℝ) / ((n.factorial : ℝ) * ((n + 2).factorial : ℝ)) := by
    rw [eq_div_iff hn.ne']; exact key
  rw [this, ← hc]
  have := Nat.factorial_pos n
  have := Nat.factorial_pos (n + 2)
  field_simp

theorem ic_T_zero (lam : ℝ) : icT lam 0 = 1 := by
  simp [icT, cSq]

theorem ic_T_succ (lam : ℝ) (n : ℕ) :
    icT lam (n + 1) = icT lam n * (lam * (2 * (n : ℝ) + 3)) / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  unfold icT
  rw [ic_cSq_closed (n + 1), ic_cSq_closed n]
  have e1 : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by ring
  have f1 : ((2 * n + 2 + 1 + 1).factorial : ℝ) =
      ((2 * (n : ℝ) + 4) * (2 * n + 3)) * ((2 * n + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (2 * n + 2 + 1), Nat.factorial_succ (2 * n + 2)]; push_cast; ring
  have f2 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring
  have f3 : ((n + 1 + 2).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [show n + 1 + 2 = n + 2 + 1 from rfl, Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1),
      Nat.factorial_succ n]; push_cast; ring
  have f4 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ n]; push_cast; ring
  have f5 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring
  have f6 : ((n + 1 + 1).factorial : ℝ) = ((n + 2).factorial : ℝ) := rfl
  have p1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e2 : 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 := by ring
  rw [e2, f1, f3, f4, f5, f2] at *
  field_simp
  ring

theorem ic_T_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) : 0 ≤ icT lam n := by
  unfold icT
  have : 0 ≤ cSq n := by
    unfold cSq
    exact Finset.sum_nonneg (fun j _ => by positivity)
  positivity

end GwPaper.Ik
