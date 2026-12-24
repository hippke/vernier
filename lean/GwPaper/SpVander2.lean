-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScVander

/-!
# SpVander2

Coefficient identities (Vandermonde) and ratios of `spA`, `spCE2`.
Plan: copy of `ScVander` (`Nat.add_choose_eq`/`Finset.Nat.antidiagonal` sum of `choose k i * choose (k+2) (i+1)`,
`Nat.add_pow`-free form `Σ_i C(k,i) C(k+2,k+1-i) = C(2k+2,k+1)`; `Σ_i C(k,i)² = C(2k,k)`); ratios by
`Nat.factorial_succ` and `field_simp; ring`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_antidiag_A (k : ℕ) :
    ∑ ij ∈ antidiagonal k, (1 : ℝ) / (((ij.1.factorial : ℝ) * (ij.1 + 0).factorial) *
      ((ij.2.factorial : ℝ) * (ij.2 + 0).factorial)) = spA k / (k.factorial : ℝ) := by
  have step : ∀ ij ∈ antidiagonal k, (1 : ℝ) / (((ij.1.factorial : ℝ) * (ij.1 + 0).factorial) *
      ((ij.2.factorial : ℝ) * (ij.2 + 0).factorial)) =
      ((k.choose ij.1 * k.choose ij.2 : ℕ) : ℝ) / ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
    intro ij hij
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨i, j⟩ := ij
    dsimp only at hij ⊢
    simp only [add_zero]
    have h2 : k.choose j = k.choose i := by
      rw [← hij]
      exact (Nat.choose_symm_add).symm
    have h1n : k.choose i * i.factorial * j.factorial = k.factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial i j
      rw [hij, h2] at this
      exact this
    have h1 : (k.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast h1n
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    have hc : (k.choose i : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [h2]
    push_cast
    rw [← h1]
    field_simp
  rw [Finset.sum_congr rfl step, ← Finset.sum_div, ← Nat.cast_sum]
  have hV := Nat.add_choose_eq k k k
  rw [← hV]
  have h3 : ((k + k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ)
      = ((k + k).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k k
  have e : k + k = 2 * k := by ring
  rw [e] at h3 ⊢
  unfold spA
  rw [← h3]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem sp_antidiag_E (k : ℕ) :
    ∑ ij ∈ antidiagonal k, (1 : ℝ) / (((ij.1.factorial : ℝ) * (ij.1 + 1).factorial) *
      ((ij.2.factorial : ℝ) * (ij.2 + 1).factorial)) = spCE2 k / (2 * ((k + 1).factorial : ℝ)) := by
  have step : ∀ ij ∈ antidiagonal k, (1 : ℝ) / (((ij.1.factorial : ℝ) * (ij.1 + 1).factorial) *
      ((ij.2.factorial : ℝ) * (ij.2 + 1).factorial)) =
      ((k.choose ij.1 * (k + 2).choose (ij.2 + 1) : ℕ) : ℝ) /
        ((k.factorial : ℝ) * ((k + 2).factorial : ℝ)) := by
    intro ij hij
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨i, j⟩ := ij
    dsimp only at hij ⊢
    have hs0 : k.choose i = k.choose j := by
      rw [← hij]
      exact Nat.choose_symm_add
    have h1 : (k.choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = (k.factorial : ℝ) := by
      have := Nat.add_choose_mul_factorial_mul_factorial i j
      rw [hij, ← hs0] at this
      exact_mod_cast this
    have hs : (k + 2).choose (i + 1) = (k + 2).choose (j + 1) := by
      rw [show k + 2 = (i + 1) + (j + 1) by omega]
      exact Nat.choose_symm_add
    have h2 : (k + 2).choose (j + 1) * (j + 1).factorial * (i + 1).factorial = (k + 2).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial (j + 1) (i + 1)
      have e : j + 1 + (i + 1) = k + 2 := by omega
      rw [e, hs] at this
      exact this
    have h2' : ((k + 2).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) * ((i + 1).factorial : ℝ)
        = ((k + 2).factorial : ℝ) := by
      exact_mod_cast h2
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    have hc1 : (k.choose i : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc2 : ((k + 2).choose (j + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    push_cast
    rw [← h1, ← h2']
    field_simp
  rw [Finset.sum_congr rfl step, ← Finset.sum_div, ← Nat.cast_sum]
  have hV := Nat.add_choose_eq k (k + 2) (k + 1)
  rw [Finset.Nat.sum_antidiagonal_succ'] at hV
  dsimp only at hV
  rw [Nat.choose_eq_zero_of_lt (show k < k + 1 by omega), zero_mul, zero_add] at hV
  rw [show k + (k + 2) = 2 * k + 2 by ring] at hV
  rw [← hV]
  have h3 : ((2 * k + 2).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)
      = ((2 * k + 2).factorial : ℝ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial (k + 1) (k + 1)
    rw [show k + 1 + (k + 1) = 2 * k + 2 by ring] at this
    exact_mod_cast this
  unfold spCE2
  rw [← h3]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem sp_A_zero : spA 0 = 1 := by
  norm_num [spA]

theorem sp_A_one : spA 1 = 2 := by
  norm_num [spA, Nat.factorial]

theorem sp_A_succ (k : ℕ) : spA (k + 1) = spA k * (2 * (2 * k + 1)) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold spA
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ (2 * k + 1),
    Nat.factorial_succ (2 * k), Nat.factorial_succ k]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem sp_CE2_zero : spCE2 0 = 2 := by
  norm_num [spCE2, Nat.factorial]

theorem sp_CE2_succ (k : ℕ) :
    spCE2 (k + 1) = spCE2 k * (((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) /
      (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
  unfold spCE2
  have e1 : (2 * (k + 1) + 2).factorial = (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial := by
    rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, Nat.factorial_succ (2 * k + 3),
      show 2 * k + 3 = (2 * k + 2) + 1 by ring, Nat.factorial_succ (2 * k + 2)]
    ring
  have f1 : (k + 1 + 1).factorial = (k + 1 + 1) * (k + 1).factorial := Nat.factorial_succ _
  have f2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  have f3 : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
  have f4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  rw [e1, f1, f3, f2, f4]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp

theorem sp_A_pos (k : ℕ) : 0 < spA k := by
  unfold spA
  positivity

theorem sp_CE2_pos (k : ℕ) : 0 < spCE2 k := by
  unfold spCE2
  positivity

end GwPaper.Sp
