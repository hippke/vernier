-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiPopNode
import GwPaper.CiPopK0
import GwPaper.CiPopK1
import GwPaper.CiPopK2
import GwPaper.CiPopK3

/-!
# CiPopSum: the left Riemann sum of the zero-mismatch power bound at `D = 140`, `t = 130.73` is at least 0.9
(package of part Ci)

`ci_hpow`: `9/10 ≤ (1/1000) Σ_{k<1000} Bnd 120 130.73 (λ(140, k/1000))`
(true value 0.900418828, certified lower bound 0.900418824).

## Proof plan
Port of `GwQ5.hpow_kernel` (GwQ5/Main.lean):
1. `ci_parts_ok : ∀ i < 4, Nat.ble (ciLpart i) (GwQ5.sumR (ciNode 1000 120) (250 * i) 250) = true` by
   `match i` with `ci_part0 … ci_part3`.
2. `ciLtot_eq : ∑ i ∈ range 4, (ciLpart i : ℝ) = ciLtot` (`simp only [Finset.sum_range_succ, ciLpart, ciLtot]; norm_num`).
3. `nodes_ge : (ciLtot : ℝ) ≤ ∑ k ∈ range 1000, (ciNode 1000 120 k : ℝ)` from `GwQ5.sum_blocks _ 250 4`,
   `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq`, `exact_mod_cast`.
4. Per node `ci_Bnd_lower 1000 120 k (by norm_num)`; sum (`Finset.sum_le_sum`, `Finset.mul_sum`,
   `Finset.sum_add_distrib`, `Finset.sum_const`, `card_range`).
5. Final numeric inequality `9/10 · 1000 ≤ (ciLfix/2^128) (1000 · 13273/200 + ciLtot/(sP·2^64))`:
   `rw [GwQ5.sP_eq]; unfold ciLfix ciLtot; norm_num`; then `le_div_iff₀`.

-/

open Real Finset

set_option exponentiation.threshold 2048

noncomputable section

namespace GwPaper.Cr

/-- The four kernel-checked blocks, as one statement over `i < 4`. -/
lemma ci_parts_ok : ∀ i < 4, Nat.ble (ciLpart i) (GwQ5.sumR (ciNode 1000 120) (250 * i) 250) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact ci_part0
  | 1, _ => exact ci_part1
  | 2, _ => exact ci_part2
  | 3, _ => exact ci_part3

lemma ci_Ltot_eq : ∑ i ∈ range 4, (ciLpart i : ℝ) = (ciLtot : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ciLpart, ciLtot]
  norm_num

lemma ci_nodes_ge : (ciLtot : ℝ) ≤ ∑ k ∈ range 1000, (ciNode 1000 120 k : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (ciNode 1000 120 k : ℝ)) 250 4
  rw [show 250 * 4 = 1000 from rfl] at hb
  rw [← ci_Ltot_eq, hb]
  refine sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (ci_parts_ok i (mem_range.1 hi))
  rw [GwQ5.sumR_eq] at h
  exact_mod_cast h

theorem ci_hpow :
    (9 / 10 : ℝ) ≤ (∑ k ∈ Finset.range 1000,
      GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 ((k : ℝ) / ((1000 : ℕ) : ℝ)))) / ((1000 : ℕ) : ℝ) := by
  set S : ℝ := (GwQ5.sP : ℝ) * ((2 ^ 64 : ℕ) : ℝ) with hSdef
  set l : ℝ := (ciLfix : ℝ) / 2 ^ 128 with hl
  have hB : ∀ k ∈ range 1000, l * (13273 / 200 + (ciNode 1000 120 k : ℝ) / S) ≤
      GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 ((k : ℝ) / ((1000 : ℕ) : ℝ))) :=
    fun k _ => ci_Bnd_lower 1000 120 k (by norm_num)
  have hsum := sum_le_sum hB
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul] at hsum
  have hS : (0 : ℝ) < S := by
    have := GwQ5.sP_pos
    rw [hSdef]; positivity
  have hl0 : (0 : ℝ) ≤ l := by rw [hl]; positivity
  have hnum : (9 / 10 : ℝ) * ((1000 : ℕ) : ℝ) ≤
      l * (((1000 : ℕ) : ℝ) * (13273 / 200) + (ciLtot : ℝ) / S) := by
    rw [hl, hSdef, GwQ5.sP_eq]; unfold ciLfix ciLtot; norm_num
  have h3 : l * (((1000 : ℕ) : ℝ) * (13273 / 200) + (ciLtot : ℝ) / S) ≤
      l * (((1000 : ℕ) : ℝ) * (13273 / 200) +
        (∑ k ∈ range 1000, (ciNode 1000 120 k : ℝ)) / S) :=
    mul_le_mul_of_nonneg_left (by linarith [div_le_div_of_nonneg_right ci_nodes_ge hS.le]) hl0
  rw [le_div_iff₀ (by norm_num)]
  exact hnum.trans (h3.trans hsum)

end GwPaper.Cr
