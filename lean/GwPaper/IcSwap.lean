-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: the Abel swap of the truncated second-moment sum

Package `IcSwap`. For any sequence `T` and `J ≥ 1`
`Σ_{n<J} T_n (1 - chiSf (n+1) t) = (Σ_{n<J} T_n)(1 - chiSf J t) + e^{-t/2} Σ_{i<J-1} (t/2)^{i+2}/(i+2)! Σ_{n≤i} T_n`.
(Each `1 - chiSf (n+1) t` is written as `1 - chiSf J t` plus the Poisson weights `e^{-t/2}(t/2)^i/i!`,
`n+2 ≤ i ≤ J`, and the order of summation is exchanged.) This avoids the cancellation in `1 - chiSf (n+1) t`:
the evaluator only adds positive terms.

## Proof plan
Induction on `J ≥ 1` (`Nat.le_induction`).
* `J = 1`: `range 1` sums (`Finset.sum_range_one`), `range 0` is empty (`J - 1 = 0`), `ring`.
* `J → J+1` (`J ≥ 1`, so `J + 1 - 1 = (J - 1) + 1`): `Finset.sum_range_succ` on the left (new term
  `T_J (1 - chiSf (J+1) t)`), on `Σ_{n<J+1} T_n` and on the outer sum of the right side (new term
  `i = J - 1`: `(t/2)^{J+1}/(J+1)! · Σ_{n<J} T_n`, using `J - 1 + 2 = J + 1`, `J - 1 + 1 = J`).
  Use `GwQ1.chiSf_succ_sub J t : chiSf (J+1) t - chiSf J t = e^{-t/2} ((t/2)^{J+1}/(J+1)!)` to eliminate
  `chiSf J t`, then `ring` (after `rw [ih]`).
-/

open Real Finset

namespace GwPaper.Ik

/-- Induction step form: the statement at `J = m + 1`, with no subtraction in the index. -/
theorem ic_swap_aux (T : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    ∑ n ∈ range (m + 1), T n * (1 - GwQ1.chiSf (n + 1) t) =
      (∑ n ∈ range (m + 1), T n) * (1 - GwQ1.chiSf (m + 1) t) +
        Real.exp (-(t / 2)) * ∑ i ∈ range m,
          (t / 2) ^ (i + 2) / ((i + 2).factorial : ℝ) * ∑ n ∈ range (i + 1), T n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h' : GwQ1.chiSf (m + 1 + 1) t - GwQ1.chiSf (m + 1) t =
        Real.exp (-(t / 2)) * ((t / 2) ^ (m + 2) / ((m + 2).factorial : ℝ)) :=
      GwQ1.chiSf_succ_sub (m + 1) t
    have e1 : ∑ n ∈ range (m + 1 + 1), T n * (1 - GwQ1.chiSf (n + 1) t) =
        ∑ n ∈ range (m + 1), T n * (1 - GwQ1.chiSf (n + 1) t) +
          T (m + 1) * (1 - GwQ1.chiSf (m + 1 + 1) t) :=
      Finset.sum_range_succ _ _
    have e2 : ∑ n ∈ range (m + 1 + 1), T n = ∑ n ∈ range (m + 1), T n + T (m + 1) :=
      Finset.sum_range_succ _ _
    have e3 : ∑ i ∈ range (m + 1), (t / 2) ^ (i + 2) / ((i + 2).factorial : ℝ) *
          ∑ n ∈ range (i + 1), T n =
        ∑ i ∈ range m, (t / 2) ^ (i + 2) / ((i + 2).factorial : ℝ) *
            ∑ n ∈ range (i + 1), T n +
          (t / 2) ^ (m + 2) / ((m + 2).factorial : ℝ) * ∑ n ∈ range (m + 1), T n :=
      Finset.sum_range_succ _ _
    rw [e1, e2, e3, ih]
    linear_combination (∑ n ∈ range (m + 1), T n) * h'

theorem ic_swap (T : ℕ → ℝ) (t : ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    ∑ n ∈ range J, T n * (1 - GwQ1.chiSf (n + 1) t) =
      (∑ n ∈ range J, T n) * (1 - GwQ1.chiSf J t) +
        Real.exp (-(t / 2)) * ∑ i ∈ range (J - 1),
          (t / 2) ^ (i + 2) / ((i + 2).factorial : ℝ) * ∑ n ∈ range (i + 1), T n := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ic_swap_aux T t m

end GwPaper.Ik
