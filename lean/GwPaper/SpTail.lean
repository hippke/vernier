-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.ScEnTail

/-!
# SpTail

Generic geometric tail bound.
Plan: `f (j + K) ≤ f K (1/2)^j` by induction; `Summable.of_nonneg_of_le` with `summable_geometric_two`;
`tsum_le_tsum` and `tsum_geometric_two` (as `ScEnTail.sc_enTail_le`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_geom_tail {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {K : ℕ} (hr : ∀ k, K ≤ k → f (k + 1) ≤ f k / 2) :
    Summable f ∧ ∑' j : ℕ, f (j + K) ≤ 2 * f K := by
  have hbound : ∀ j : ℕ, f (j + K) ≤ f K * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ n ih =>
      have h := hr (n + K) (by omega)
      have e : n + 1 + K = n + K + 1 := by omega
      rw [e, pow_succ]
      calc f (n + K + 1) ≤ f (n + K) / 2 := h
        _ ≤ (f K * (1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = f K * ((1 / 2 : ℝ) ^ n * (1 / 2)) := by ring
  have hg : Summable (fun j : ℕ => f K * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left _
  have hS : Summable (fun j : ℕ => f (j + K)) :=
    Summable.of_nonneg_of_le (fun j => hf (j + K)) hbound hg
  refine ⟨(summable_nat_add_iff K).mp hS, ?_⟩
  calc ∑' j : ℕ, f (j + K) ≤ ∑' j : ℕ, f K * (1 / 2 : ℝ) ^ j :=
        hS.tsum_le_tsum hbound hg
    _ = 2 * f K := by rw [tsum_mul_left, tsum_geometric_two]; ring

end GwPaper.Sp
