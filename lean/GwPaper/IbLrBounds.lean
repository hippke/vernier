-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbLrSeries
import GwPaper.IbGeomTail

/-!
# IbLrBounds: truncation bounds `lrLo ≤ Λ(t) ≤ lrUp` (package)

With `z = λt/4 ≥ 0` and `Λ(t) = e^{-λ/2} Σ_j ibA z j` (`ib_lrSeries_eq`):
* `ib_ibA_succ`: `ibA z (j+1) = ibA z j · z/((j+1)(j+2))`;
* `ib_ibA_ratio`: for `n ≥ J`, `ibA z (n+1) ≤ ρ · ibA z n` with `ρ = z/((J+1)(J+2))`;
* `ib_lrLo_le'`: `lrLo λ t J ≤ Λ(t)` (partial sum of a nonnegative series);
* `ib_le_lrUp`: `Λ(t) ≤ lrUp λ t J` when `z < (J+1)(J+2)` (geometric tail, `ρ < 1`).

## Proof plan
1. `ib_ibA_succ`: `unfold ibA`; `pow_succ`, `Nat.factorial_succ` twice (`(j+1)! = (j+1) j!`, `(j+2)! = (j+2)(j+1)!`),
   `push_cast`, `field_simp`, `ring`.
2. `ib_ibA_ratio`: `rw [ib_ibA_succ, mul_comm]`; `mul_le_mul_of_nonneg_right _ (ib_ibA_nonneg hz n)`;
   `div_le_div_of_nonneg_left hz (by positivity)` with `(J+1)(J+2) ≤ (n+1)(n+2)` (`Nat.cast_le.2 hn`, `gcongr`/`nlinarith`).
3. `ib_lrLo_le'`: `rw [ib_lrLo_eq, ib_lrSeries_eq lam ht]`; `mul_le_mul_of_nonneg_left _ (exp_pos _).le`;
   `ib_sum_le_tsum (ib_ibA_nonneg hz) (ib_summable_ibA hz) J` with `hz : 0 ≤ (lam:ℝ) * t / 4` (`positivity`).
4. `ib_le_lrUp`: `rw [ib_lrUp_eq, ib_lrSeries_eq lam ht]`; `mul_le_mul_of_nonneg_left _ (exp_pos _).le`;
   `ib_tsum_le_of_ratio (ib_ibA_nonneg hz) hρ0 hρ1 (ib_ibA_ratio hz)` with `hρ0 : 0 ≤ z/((J+1)(J+2))` (`positivity`) and
   `hρ1 : z/((J+1)(J+2)) < 1` from `hJ` (`div_lt_one (by positivity)`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ib_ibA_succ (z : ℝ) (j : ℕ) :
    ibA z (j + 1) = ibA z j * (z / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  unfold ibA
  rw [pow_succ, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h3 : ((j : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem ib_ibA_ratio {z : ℝ} (hz : 0 ≤ z) (J : ℕ) :
    ∀ n, J ≤ n → ibA z (n + 1) ≤ z / (((J : ℝ) + 1) * ((J : ℝ) + 2)) * ibA z n := by
  intro n hn
  rw [ib_ibA_succ, mul_comm (ibA z n)]
  apply mul_le_mul_of_nonneg_right _ (ib_ibA_nonneg hz n)
  have hJn : (J : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  have hc : (0 : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 2) := by positivity
  exact div_le_div_of_nonneg_left hz hc (by nlinarith)

theorem ib_lrLo_le' (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (J : ℕ) :
    lrLo lam t J ≤ GwQ1.ncx2LR lam t := by
  have hz : (0 : ℝ) ≤ (lam : ℝ) * t / 4 := by positivity
  rw [ib_lrLo_eq, ib_lrSeries_eq lam ht]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact ib_sum_le_tsum (ib_ibA_nonneg hz) (ib_summable_ibA hz) J

theorem ib_le_lrUp (lam : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (J : ℕ)
    (hJ : (lam : ℝ) * t / 4 < ((J : ℝ) + 1) * ((J : ℝ) + 2)) :
    GwQ1.ncx2LR lam t ≤ lrUp lam t J := by
  have hz : (0 : ℝ) ≤ (lam : ℝ) * t / 4 := by positivity
  rw [ib_lrUp_eq, ib_lrSeries_eq lam ht]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hc : (0 : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 2) := by positivity
  have hρ0 : (0 : ℝ) ≤ (lam : ℝ) * t / 4 / (((J : ℝ) + 1) * ((J : ℝ) + 2)) := by positivity
  have hρ1 : (lam : ℝ) * t / 4 / (((J : ℝ) + 1) * ((J : ℝ) + 2)) < 1 :=
    (div_lt_one hc).2 hJ
  have h := ib_tsum_le_of_ratio (ib_ibA_nonneg hz) hρ0 hρ1 (ib_ibA_ratio hz J)
  linarith

end GwPaper.Ik
