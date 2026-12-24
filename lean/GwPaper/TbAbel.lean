-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbAbel`: Abel summation for the atom weights

Statements (all real, finite):
* `tb_abel_id`: `Σ_{j<n} (h_j - h_{j-1}) μ_j = h_{n-1} μ_{n-1} - Σ_{j<n-1} h_j (μ_{j+1} - μ_j)` with `h_{-1} := 0`
  (written `if j = 0 then 0 else h (j - 1)`), for `n ≥ 1`;
* `tb_abel`: if `g_{n-1} = f_{n-1}`, `f_j ≤ g_j` for `j < n`, and `μ` is nondecreasing on `0..n-1`, then
  `Σ_{j<n} (g_j - g_{j-1}) μ_j ≤ Σ_{j<n} (f_j - f_{j-1}) μ_j` (a stochastically larger law, i.e. a smaller CDF, gives
  a larger mean of a nondecreasing function).

Proof plan.
1. `tb_abel_id`: induction on `n` starting at 1 (`Nat.le_induction`). Base `n = 1`: `simp` (`range 1 = {0}`,
   `range 0 = ∅`). Step `n → n+1` (`n ≥ 1`): `Finset.sum_range_succ` on both sums (`n + 1 - 1 = n`,
   `n - 1 + 1 = n`: `Nat.sub_add_cancel hn`, `Nat.add_sub_cancel`); the new term is `(h n - h (n-1)) μ n`
   (`if_neg (by omega)`); then `ring`.
2. `tb_abel`: rewrite both sides with 1; the leading terms agree by `hlast`; it remains
   `Σ_{j<n-1} f_j Δμ_j ≤ Σ_{j<n-1} g_j Δμ_j`: `Finset.sum_le_sum` with `mul_le_mul_of_nonneg_right (hle j (by omega))
   (sub_nonneg.2 (hμ j (by omega)))` (`Finset.mem_range`); `linarith`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_abel_id (n : ℕ) (hn : 1 ≤ n) (h μ : ℕ → ℝ) :
    ∑ j ∈ range n, (h j - (if j = 0 then 0 else h (j - 1))) * μ j =
      h (n - 1) * μ (n - 1) - ∑ j ∈ range (n - 1), h j * (μ (j + 1) - μ j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  clear hn
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih, Finset.sum_range_succ _ k]
    have hite : (if k + 1 = 0 then (0 : ℝ) else h (k + 1 - 1)) = h k := by simp
    rw [hite]
    ring

theorem tb_abel (n : ℕ) (hn : 1 ≤ n) (g f μ : ℕ → ℝ) (hlast : g (n - 1) = f (n - 1))
    (hle : ∀ j < n, f j ≤ g j) (hμ : ∀ j, j + 1 < n → μ j ≤ μ (j + 1)) :
    ∑ j ∈ range n, (g j - (if j = 0 then 0 else g (j - 1))) * μ j ≤
      ∑ j ∈ range n, (f j - (if j = 0 then 0 else f (j - 1))) * μ j := by
  rw [tb_abel_id n hn g μ, tb_abel_id n hn f μ, hlast]
  have hs : ∑ j ∈ range (n - 1), f j * (μ (j + 1) - μ j) ≤
      ∑ j ∈ range (n - 1), g j * (μ (j + 1) - μ j) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    exact mul_le_mul_of_nonneg_right (hle j (by omega)) (sub_nonneg.2 (hμ j (by omega)))
  linarith

end GwPaper.Ct
