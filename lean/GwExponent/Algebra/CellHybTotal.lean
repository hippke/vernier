-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybStep

/-!
# All hybrid steps (package `CellHybTotal`)

Source: CELL.md Thm 6.1 proof (hybrids `E_0 → E_K`, triangle inequality), for one product law.

`cell_hyb_total`: `|E_μ[acc] - Σ_u coinW u · E_μ[hybAcc K u]| ≤ Σ_b (1/2) ρ_b |α| √(|Ι| |Lf|) (∏_{i∈row b}(1 + μ_i²))^{1/2}`.

Proof plan. `D n = Σ_u coinW u · E_μ[hybAcc n u]`. `D 0 = E_μ[acc]` (`cell_hybAcc_zero`, `cell_coinW_sum`, linearity of
`expect`). For `j < K`: `D (j+1) = Σ_u coinW u Σ_t hybW j t E_μ[hybAcc (j+1) (update u j t)]` (`cell_coinW_resample`),
so `|D j - D (j+1)| ≤ Σ_u coinW u · bound_j = bound_j` (`cell_hyb_step`, `Finset.abs_sum_le_sum_abs`, `cell_coinW_nonneg`,
`cell_coinW_sum`). Telescoping: `Finset.sum_range_sub` (`|D 0 - D K| ≤ Σ_{j<K} |D j - D (j+1)|`,
`Finset.abs_sum_le_sum_abs`), reindex `range K` ↔ `Fin K` (`Fin.sum_univ_eq_sum_range`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
  {K : ℕ}

namespace TwoLayer

theorem cell_hyb_total [Nonempty κ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) (ρ : Fin K → ℝ) (hρ0 : ∀ b, 0 ≤ ρ b)
    (hρ : ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) (ρ b))
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1)
    (μ : ι → ℝ) (hμ : ∀ i, |μ i| ≤ 1) :
    |expect (prodLaw μ) (T.acc g) - ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g K u)| ≤
      ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.sqrt (∏ i ∈ T.rowSet b, (1 + μ i ^ 2)) := by
  -- coin-averaged acceptance of hybrid `n`, kept abstract so that the telescoping is a statement about `D`
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g n u) :=
    ⟨_, fun n => rfl⟩
  -- hybrid `0` is the original acceptance, and the coin weights sum to one
  have h0 : ∀ u, T.hybAcc part g 0 u = T.acc g := fun u => funext fun x => cell_hybAcc_zero T part g u x
  have hD0 : D 0 = expect (prodLaw μ) (T.acc g) := by
    rw [hD]
    simp only [h0]
    rw [← Finset.sum_mul, cell_coinW_sum, one_mul]
  -- one hybrid step, averaged over the coin tables with their weights
  have hstep : ∀ j : Fin K,
      |D j - D ((j : ℕ) + 1)| ≤
        1 / 2 * ρ j * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
          Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2)) := by
    intro j
    simp only [hD]
    -- resampling row `j` of the coins turns the second average into a sum over the new coin `t`
    have hsplit : ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) u) =
        ∑ u, T.coinW part u * ∑ t, T.hybW part j t *
          expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t)) :=
      (cell_coinW_resample T part j (fun v => expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) v))).symm
    have hdiff : ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g (j : ℕ) u) -
        ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) u) =
        ∑ u, T.coinW part u * (expect (prodLaw μ) (T.hybAcc part g (j : ℕ) u) -
          ∑ t, T.hybW part j t *
            expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t))) := by
      rw [hsplit, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hdiff]
    -- each coin table contributes at most the one-step bound, weighted by its nonnegative coin weight
    have hterm : ∀ u, |T.coinW part u * (expect (prodLaw μ) (T.hybAcc part g (j : ℕ) u) -
          ∑ t, T.hybW part j t *
            expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t)))| ≤
        T.coinW part u * (1 / 2 * ρ j * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
          Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2))) := by
      intro u
      rw [abs_mul, abs_of_nonneg (cell_coinW_nonneg T part u)]
      exact mul_le_mul_of_nonneg_left
        (cell_hyb_step T hT part hpart ρ hρ0 hρ g hg μ hμ j u) (cell_coinW_nonneg T part u)
    calc |∑ u, T.coinW part u * (expect (prodLaw μ) (T.hybAcc part g (j : ℕ) u) -
          ∑ t, T.hybW part j t *
            expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t)))|
        ≤ ∑ u, |T.coinW part u * (expect (prodLaw μ) (T.hybAcc part g (j : ℕ) u) -
          ∑ t, T.hybW part j t *
            expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, T.coinW part u * (1 / 2 * ρ j * Fintype.card α *
            Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
            Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2))) :=
          Finset.sum_le_sum fun u _ => hterm u
      _ = 1 / 2 * ρ j * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
            Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2)) := by
          rw [← Finset.sum_mul, cell_coinW_sum, one_mul]
  -- telescoping over the `K` steps, then reindex `range K` as `Fin K`
  have htel : D 0 - D K = ∑ j ∈ range K, (D j - D (j + 1)) := (Finset.sum_range_sub' D K).symm
  have hgoal : expect (prodLaw μ) (T.acc g) - ∑ u, T.coinW part u * expect (prodLaw μ) (T.hybAcc part g K u) =
      D 0 - D K := by
    rw [hD0, hD K]
  rw [hgoal, htel]
  calc |∑ j ∈ range K, (D j - D (j + 1))| ≤ ∑ j ∈ range K, |D j - D (j + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, |D j - D ((j : ℕ) + 1)| :=
        (Fin.sum_univ_eq_sum_range (fun j => |D j - D (j + 1)|) K).symm
    _ ≤ ∑ j : Fin K, 1 / 2 * ρ j * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
            Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2)) :=
        Finset.sum_le_sum fun j _ => hstep j

end TwoLayer

end GwExponent.Algebra
