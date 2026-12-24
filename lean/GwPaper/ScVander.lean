-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScVander`: the energy coefficients `scCE k = 2(2k+4)!/((k+2)! k! (k+4)!)`

* Cauchy coefficient of `(Σ_j z^j/(j!(j+2)!))²`:
  `Σ_{i+j=k} 1/(i!(i+2)! j!(j+2)!) = scCE k / (2 (k+2)!) = C(2k+4, k+2)/(k! (k+4)!)`
  (Vandermonde `Σ_i C(k,i) C(k+4, k+2-i) = C(2k+4, k+2)` and `1/(i!(i+2)!j!(j+2)!) =
  C(k,i) C(k+4,i+2)/(k!(k+4)!)` for `i+j = k`).
* recursion `scCE (k+1) = scCE k · (2k+6)(2k+5)/((k+3)(k+1)(k+5))`, `scCE 0 = 1`, `scCE k > 0`.

Source: the S2 certificate verifier step 4 (`ck` recursion), re-derived in `ScDefs.lean` header;
checked numerically against direct quadrature of `capE`.

## Proof plan
* `sc_antidiag_coef`: `Nat.add_choose_eq` (Vandermonde: `(m+n).choose k = Σ_{ij ∈ antidiagonal k}
  m.choose ij.1 * n.choose ij.2`) with `m = k`, `n = k+4`, index `k+2`; the terms with `ij.1 > k` vanish
  (`Nat.choose_eq_zero_of_lt`), reindex `antidiagonal (k+2)` ↔ `antidiagonal k` via `j ↦ j+2`
  (`Finset.Nat.antidiagonal_eq_map` / `Finset.sum_bij`), and cast the factorial identities
  (`Nat.choose_mul_factorial_mul_factorial`, `Nat.cast_choose`). Alternative: prove both sides equal
  `C(2k+4,k+2)/(k!(k+4)!)` by `Nat.cast_choose` and `field_simp`.
* `sc_cE_succ`: unfold `scCE`, `Nat.factorial_succ` three times (`2(k+1)+4 = (2k+4)+2`), `push_cast`,
  `field_simp`, `ring`.
* `sc_cE_zero`: `norm_num [scCE, Nat.factorial]`; `sc_cE_pos`: `positivity` after unfolding.
-/

open Real Finset

namespace GwPaper.Sg

private theorem scv_vander_nat (k : ℕ) :
    ∑ ij ∈ antidiagonal k, k.choose ij.1 * (k + 4).choose (ij.1 + 2) = (2 * k + 4).choose (k + 2) := by
  have h := Nat.add_choose_eq k (k + 4) (k + 2)
  have e : k + (k + 4) = 2 * k + 4 := by ring
  rw [e] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ _ (k + 1),
    Nat.choose_eq_zero_of_lt (show k < k + 1 by omega),
    Nat.choose_eq_zero_of_lt (show k < k + 2 by omega)]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  congr 1
  rw [← Nat.choose_symm_of_eq_add (n := k + 4) (a := i + 2) (b := k + 2 - i) (by omega)]

theorem sc_antidiag_coef (k : ℕ) :
    ∑ ij ∈ antidiagonal k, (1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + 2).factorial : ℝ) *
      (ij.2.factorial : ℝ) * ((ij.2 + 2).factorial : ℝ)) = scCE k / (2 * ((k + 2).factorial : ℝ)) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk4 : ((k + 4).factorial : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  have step : ∀ ij ∈ antidiagonal k, (1 : ℝ) / ((ij.1.factorial : ℝ) * ((ij.1 + 2).factorial : ℝ) *
      (ij.2.factorial : ℝ) * ((ij.2 + 2).factorial : ℝ)) =
      ((k.choose ij.1 * (k + 4).choose (ij.1 + 2) : ℕ) : ℝ) / ((k.factorial : ℝ) * ((k + 4).factorial : ℝ)) := by
    intro ij hij
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨i, j⟩ := ij
    simp only at hij ⊢
    subst hij
    have h1 := Nat.add_choose_mul_factorial_mul_factorial i j
    have h2 := Nat.add_choose_mul_factorial_mul_factorial (i + 2) (j + 2)
    have e : i + 2 + (j + 2) = i + j + 4 := by ring
    have h2s := Nat.choose_symm_add (a := i + 2) (b := j + 2)
    rw [e] at h2 h2s
    rw [← h2s] at h2
    rw [← Nat.choose_symm_add (a := i) (b := j)] at h1
    have h1' : ((i + j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = ((i + j).factorial : ℝ) := by
      exact_mod_cast h1
    have h2' : ((i + j + 4).choose (i + 2) : ℝ) * ((i + 2).factorial : ℝ) * ((j + 2).factorial : ℝ)
        = ((i + j + 4).factorial : ℝ) := by exact_mod_cast h2
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    have hi2 : ((i + 2).factorial : ℝ) ≠ 0 := by positivity
    have hj2 : ((j + 2).factorial : ℝ) ≠ 0 := by positivity
    have hc1 : ((i + j).choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc2 : ((i + j + 4).choose (i + 2) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    push_cast
    rw [← h1', ← h2']
    field_simp
  rw [Finset.sum_congr rfl step, ← Finset.sum_div, ← Nat.cast_sum, scv_vander_nat]
  have h3 := Nat.add_choose_mul_factorial_mul_factorial (k + 2) (k + 2)
  have e : k + 2 + (k + 2) = 2 * k + 4 := by ring
  rw [e] at h3
  have h3' : ((2 * k + 4).choose (k + 2) : ℝ) * ((k + 2).factorial : ℝ) * ((k + 2).factorial : ℝ)
      = ((2 * k + 4).factorial : ℝ) := by exact_mod_cast h3
  unfold scCE
  rw [← h3']
  field_simp

theorem sc_cE_succ (k : ℕ) :
    scCE (k + 1) = scCE k * (((2 * k + 6 : ℕ) : ℝ) * ((2 * k + 5 : ℕ) : ℝ)) /
      (((k + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + 5 : ℕ) : ℝ)) := by
  unfold scCE
  have e1 : 2 * (k + 1) + 4 = (2 * k + 4) + 2 := by ring
  have e2 : k + 1 + 2 = (k + 2) + 1 := by ring
  have e3 : k + 1 + 4 = (k + 4) + 1 := by ring
  rw [e1, e2, e3, Nat.factorial_succ (2 * k + 4 + 1), Nat.factorial_succ (2 * k + 4),
    Nat.factorial_succ (k + 2), Nat.factorial_succ k, Nat.factorial_succ (k + 4)]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk4 : ((k + 4).factorial : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem sc_cE_zero : scCE 0 = 1 := by
  norm_num [scCE, Nat.factorial]

theorem sc_cE_pos (k : ℕ) : 0 < scCE k := by
  unfold scCE
  positivity

end GwPaper.Sg
