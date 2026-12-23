-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircDefs

/-!
# The critical degree `J_crit` (package `CircJcrit`)

LOWER sect. 0: `λ_j = h^{2j}/(j! n²)`, `J_crit = min {j : λ_j ≥ 1}`. Facts used by Thm 3.2:
`λ_{j+1} = λ_j h²/(j+1)`; `λ_j < 1` below `J_crit`; above `J_crit - 1` the growth is at most geometric with ratio
`h²/J_crit` (LOWER Thm 3.2 proof: `λ_{J+t} ≤ (h²/J)^{t+1}`; here with the corrected window start `J - 1`);
and `(h²/J)^{J-1} ≤ n²` (from `λ_{J-1} < 1` and `(J-1)! ≤ J^{J-1}`).

Proof plan.
1. `lamJ_nonneg`: unfold; `h^(2j) = (h^2)^j ≥ 0` (`pow_mul`, `sq_nonneg`), `positivity`.
2. `lamJ_succ`: unfold `lamJ`; `Nat.factorial_succ`, `pow_succ`, `pow_mul`; `field_simp`; `ring`
   (needs `m ≥ 1` for `m⁶ ≠ 0`; with `m = 0` both sides are `0` by `div_zero` — the statement takes `1 ≤ m`).
3. `lamJ_lt_one_of_lt`: `Nat.not_mem_of_lt_sInf` (`j ∉ {j | 1 ≤ lamJ m h j}`), `not_le`.
4. `one_le_lamJ_Jcrit`: `Nat.sInf_mem hex`.
5. `lamJ_le_geom`: induction on `j` from `J - 1` (`Nat.le_induction`): base `λ_{J-1} < 1 = (·)^0` (step 3, `J - 1 < J`
   as `1 ≤ J`; exponent `J - 1 + 1 - J = 0`). Step: step 2, `h²/(j+1) ≤ h²/J` (`div_le_div_of_nonneg_left`, `J ≤ j+1`),
   nonnegativity (step 1), exponent `j + 2 - J = (j + 1 - J) + 1` (`omega`), `pow_succ`, `mul_le_mul`.
6. `geom_pow_le`: step 3 at `J - 1`: `h^{2(J-1)} < (J-1)! m⁶`; `(J-1)! ≤ (J-1)^{J-1} ≤ J^{J-1}` (`Nat.factorial_le_pow`,
   `Nat.pow_le_pow_left`); `div_pow`, `div_le_iff₀` (`J^{J-1} > 0`).
-/

open Finset

namespace GwExponent.Algebra

theorem lamJ_nonneg (m : ℕ) (h : ℝ) (j : ℕ) : 0 ≤ lamJ m h j := by
  unfold lamJ
  apply div_nonneg
  · rw [pow_mul]
    exact pow_nonneg (sq_nonneg h) j
  · positivity

theorem lamJ_succ {m : ℕ} (hm : 1 ≤ m) (h : ℝ) (j : ℕ) :
    lamJ m h (j + 1) = lamJ m h j * (h ^ 2 / ((j : ℝ) + 1)) := by
  unfold lamJ
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem lamJ_lt_one_of_lt {m : ℕ} {h : ℝ} {j : ℕ} (hj : j < Jcrit m h) : lamJ m h j < 1 := by
  unfold Jcrit at hj
  have hnot := Nat.notMem_of_lt_sInf hj
  simpa using hnot

theorem one_le_lamJ_Jcrit {m : ℕ} {h : ℝ} (hex : ∃ j, 1 ≤ lamJ m h j) : 1 ≤ lamJ m h (Jcrit m h) := by
  unfold Jcrit
  obtain ⟨j, hj⟩ := hex
  exact Nat.sInf_mem (s := {j : ℕ | 1 ≤ lamJ m h j}) ⟨j, hj⟩

theorem lamJ_le_geom {m : ℕ} (hm : 1 ≤ m) (h : ℝ) (hJ : 1 ≤ Jcrit m h) {j : ℕ} (hj : Jcrit m h - 1 ≤ j) :
    lamJ m h j ≤ (h ^ 2 / (Jcrit m h : ℝ)) ^ (j + 1 - Jcrit m h) := by
  have hJr : (1 : ℝ) ≤ (Jcrit m h : ℝ) := by exact_mod_cast hJ
  induction j, hj using Nat.le_induction with
  | base =>
    have hlt := lamJ_lt_one_of_lt (m := m) (h := h) (j := Jcrit m h - 1) (by omega)
    rw [show Jcrit m h - 1 + 1 - Jcrit m h = 0 by omega, pow_zero]
    exact hlt.le
  | succ j hj ih =>
    have hdiv : h ^ 2 / ((j : ℝ) + 1) ≤ h ^ 2 / (Jcrit m h : ℝ) := by
      have hJle : (Jcrit m h : ℝ) ≤ (j : ℝ) + 1 := by
        have : Jcrit m h ≤ j + 1 := by omega
        exact_mod_cast this
      exact div_le_div_of_nonneg_left (sq_nonneg h) (by linarith) hJle
    have hnn : 0 ≤ h ^ 2 / (Jcrit m h : ℝ) := by positivity
    calc lamJ m h (j + 1) = lamJ m h j * (h ^ 2 / ((j : ℝ) + 1)) := lamJ_succ hm h j
      _ ≤ lamJ m h j * (h ^ 2 / (Jcrit m h : ℝ)) := mul_le_mul_of_nonneg_left hdiv (lamJ_nonneg _ _ _)
      _ ≤ (h ^ 2 / (Jcrit m h : ℝ)) ^ (j + 1 - Jcrit m h) * (h ^ 2 / (Jcrit m h : ℝ)) :=
          mul_le_mul_of_nonneg_right ih hnn
      _ = (h ^ 2 / (Jcrit m h : ℝ)) ^ (j + 1 + 1 - Jcrit m h) := by
          rw [← pow_succ]
          congr 1
          omega

theorem geom_pow_le {m : ℕ} (hm : 1 ≤ m) (h : ℝ) (hJ : 1 ≤ Jcrit m h) :
    (h ^ 2 / (Jcrit m h : ℝ)) ^ (Jcrit m h - 1) ≤ (m : ℝ) ^ 6 := by
  have hJ0 : 0 < Jcrit m h := by omega
  have hlt := lamJ_lt_one_of_lt (m := m) (h := h) (j := Jcrit m h - 1) (by omega)
  unfold lamJ at hlt
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfpos : (0 : ℝ) < ((Jcrit m h - 1).factorial : ℝ) * (m : ℝ) ^ 6 := by positivity
  rw [div_lt_one hfpos] at hlt
  have hJreal : (0 : ℝ) < (Jcrit m h : ℝ) := by exact_mod_cast hJ0
  have hnat : (Jcrit m h - 1).factorial ≤ Jcrit m h ^ (Jcrit m h - 1) :=
    le_trans (Nat.factorial_le_pow _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hreal : ((Jcrit m h - 1).factorial : ℝ) ≤ (Jcrit m h : ℝ) ^ (Jcrit m h - 1) := by
    exact_mod_cast hnat
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  rw [div_pow, ← pow_mul, div_le_iff₀ (pow_pos hJreal _)]
  calc h ^ (2 * (Jcrit m h - 1)) ≤ ((Jcrit m h - 1).factorial : ℝ) * (m : ℝ) ^ 6 := hlt.le
    _ ≤ (Jcrit m h : ℝ) ^ (Jcrit m h - 1) * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hreal hm6
    _ = (m : ℝ) ^ 6 * (Jcrit m h : ℝ) ^ (Jcrit m h - 1) := mul_comm _ _

end GwExponent.Algebra
