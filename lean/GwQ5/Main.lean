-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ5.Parts

/-!
# Q5: Q1 at D = 145.26 with the power inequality checked by the Lean kernel

`q1_certified_kernel`: the maximum-statistic test over `N = 41177·10^18` independent chi-square(4) cells with
threshold `tThr = 2·60.7963` has size `≤ 1/100` (exact law of the maximum) and population-averaged power
`≥ 9/10` at depth `D = 7263/50 = 145.26`. No hypothesis: the power inequality
`9/10 ≤ (1/M) Σ_{k<M} Bnd J tThr (lamOf D (k/M))` (`M = 20000`, `J = 110`) is `hpow_kernel`, proved from the
kernel-evaluated block checks `part0 … part19` and the soundness theorems of `Sound.lean` / `Node.lean`.
-/

open Real Finset GwQ1 MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048

namespace GwQ5

/-- Sum of the 20 block bounds. -/
def Ltot : ℕ := 1127329924609745108304038954571946176363651081353701447389320588407006165699677036988482132095101080596867683437259894065297068223175226898673148034894512847904703968611057864533904995743964602331803308602

lemma Ltot_eq : ∑ i ∈ range 20, (Lpart i : ℝ) = Ltot := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Lpart, Ltot]
  norm_num

theorem nodes_ge : (Ltot : ℝ) ≤ ∑ k ∈ range 20000, (nodeVal 20000 110 k : ℝ) := by
  have hb := sum_blocks (fun k => (nodeVal 20000 110 k : ℝ)) 1000 20
  rw [show 1000 * 20 = 20000 from rfl] at hb
  rw [← Ltot_eq, hb]
  refine sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (parts_ok i (mem_range.1 hi))
  rw [sumR_eq] at h
  exact_mod_cast h

/-- **The power inequality of Q1 at D = 145.26, proved (kernel evaluation + soundness).** -/
theorem hpow_kernel :
    (9 / 10 : ℝ) ≤ (∑ k ∈ Finset.range 20000, Bnd 110 tThr (lamOf Dk (k / (20000 : ℕ)))) / (20000 : ℕ) := by
  set S : ℝ := (sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ) with hSdef
  set l : ℝ := (Lfix : ℝ) / 2 ^ 128 with hl
  have hB : ∀ k ∈ range 20000, l * (617963 / 10000 + (nodeVal 20000 110 k : ℝ) / S) ≤
      Bnd 110 tThr (lamOf Dk ((k : ℝ) / ((20000 : ℕ) : ℝ))) :=
    fun k _ => Bnd_lower 20000 110 k (by norm_num)
  have hsum := sum_le_sum hB
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul] at hsum
  have hS : (0 : ℝ) < S := by
    have := sP_pos
    rw [hSdef]; positivity
  have hl0 : (0 : ℝ) ≤ l := by rw [hl]; positivity
  have hnum : (9 / 10 : ℝ) * ((20000 : ℕ) : ℝ) ≤
      l * (((20000 : ℕ) : ℝ) * (617963 / 10000) + (Ltot : ℝ) / S) := by
    rw [hl, hSdef, sP_eq]; unfold Lfix Ltot; norm_num
  have h3 : l * (((20000 : ℕ) : ℝ) * (617963 / 10000) + (Ltot : ℝ) / S) ≤
      l * (((20000 : ℕ) : ℝ) * (617963 / 10000) +
        (∑ k ∈ range 20000, (nodeVal 20000 110 k : ℝ)) / S) :=
    mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right nodes_ge hS.le]) hl0
  rw [le_div_iff₀ (by norm_num)]
  exact hnum.trans (h3.trans hsum)

/-- **Q1 at D = 145.26, hypothesis-free.** At depth `D = 145.26`, the maximum-statistic test over
`N = 4.1177e22` independent chi-square(4) cells with threshold `tThr = 121.5926` has size `≤ 0.01` and
population-averaged power `≥ 0.9`. -/
theorem q1_certified_kernel :
    nullLaw Ncells (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPower Ncells (7263 / 50) (maxTest Ncells tThr) :=
  maxTest_achieves_exact Ncells 110 20000 (by norm_num) Dk tThr (1 / 100) (9 / 10) tThr_nonneg
    (by norm_num) size_cert_exact hpow_kernel

end GwQ5
