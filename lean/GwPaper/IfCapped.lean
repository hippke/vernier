-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaMain
import GwPaper.IbMain
import GwPaper.IcMain

/-!
# If (group Ik), package IfCapped: the capped bound at every depth `D ≥ 145.8` with an explicit constant `B < 0.9`

Paper, Sect. 4.1 (Eq. (capped), "optimising τ per orientation",
"excludes D90 > 145.78"); Table 1 row 3. Proved form: `D90 < 145.8` (float crossing `145.7815`, see
the design notes of part Ik items 1-2).

## Mathematical content
With `K, t, J` from `ic_capped_nodes` put
`B = (1/K) Σ_{k<K} min 1 (capUpper N 0.01 λ(145.8, (k+1)/K) (t k) (J k))`; Ic gives `B < 0.9`.
At `D = 145.8` every test of size `≤ 0.01` has population power
`≤ (1/K) Σ_k min 1 (capBound N 0.01 λ_k (t k))` (`ia_pop_capped`) `≤ B` (`ib_capBound_le` termwise).
Garbling (`GwQ6.power_bound_mono`) carries the bound `≤ B` to every `D' ≥ 145.8`.

## Proof plan (the statement and the first steps were type-checked)
* `if_lamNN_coe`: `rfl` (`lamNN D c = ⟨lamOf D c, _⟩`).
* `if_capped_at` : `intro ψ hψ hs`;
  `have h1 := ia_pop_capped (n := nCells) (by norm_num) (D := 729/5) (by norm_num) hK (α := 1/100) (by norm_num)
  (by norm_num) t hψ hs`; then `h1.trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) hKr.le)` with
  `hKr : (0:ℝ) < K := by exact_mod_cast hK`; the term goal is
  `min 1 (capBound nCells (1/100) (lamNN (729/5) ((k+1)/K)) (t k)) ≤ min 1 (capUpper nCells (1/100)
  (GwQ1.lamOf (729/5) ((k+1)/K)) (t k) (J k))`, which is `ib_capBound_le (by norm_num) (by norm_num) (by norm_num)
  (lamNN _ _) (t k) (J k)` (the coercion `↑(lamNN D c)` is `lamOf D c` by `if_lamNN_coe`; `exact` should accept it
  up to `rfl`, otherwise `simpa only [if_lamNN_coe] using …`).
* `if_capped_le`: `obtain ⟨K, hK, t, J, hsum⟩ := ic_capped_nodes`; `refine ⟨B, ?_, ?_⟩` with `B` as above;
  `B < 9/10`: `rw [div_lt_iff₀ hKr]; exact hsum`; the bound: `intro D' hD'; exact GwQ6.power_bound_mono
  (D := 729/5) (by norm_num) hD' (if_capped_at hK t J)`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- The orientation node as a real number. -/
theorem if_lamNN_coe (D c : ℝ) : ((lamNN D c : ℝ≥0) : ℝ) = GwQ1.lamOf D c := by
  rfl

/-- At `D = 145.8`: for any node data `K, t, J`, every test of size `≤ 0.01` has population power at most the
averaged explicit capped bound. -/
theorem if_capped_at {K : ℕ} (hK : 0 < K) (t : ℕ → ℝ) (J : ℕ → ℕ) :
    ∀ ψ : (Fin nCells → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw nCells GwQ2.chi4 ≤ 1 / 100 →
        ∫ x, ψ x ∂GwQ2.altLaw nCells GwQ2.chi4 (GwQ6.Qpop (729 / 5)) ≤
          (∑ k ∈ range K,
            min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / K)) (t k) (J k))) / K := by
  intro ψ hψ hs
  have h1 := ia_pop_capped (n := nCells) (by norm_num) (D := 729 / 5) (by norm_num) hK (α := 1 / 100)
    (by norm_num) (by norm_num) t hψ hs
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine h1.trans ?_
  apply div_le_div_of_nonneg_right _ hKr.le
  apply Finset.sum_le_sum
  intro k _
  exact ib_capBound_le (by norm_num) (by norm_num) (by norm_num) (lamNN _ _) (t k) (J k)

/-- **Capped bound with an explicit constant**: there is `B < 0.9` bounding the population power of every test of
size `≤ 0.01` at every depth `D' ≥ 145.8`. -/
theorem if_capped_le : ∃ B : ℝ, B < 9 / 10 ∧ ∀ D' : ℝ, 729 / 5 ≤ D' →
    ∀ ψ : (Fin nCells → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw nCells GwQ2.chi4 ≤ 1 / 100 →
        ∫ x, ψ x ∂GwQ2.altLaw nCells GwQ2.chi4 (GwQ6.Qpop D') ≤ B := by
  obtain ⟨K, hK, t, J, hsum⟩ := ic_capped_nodes
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(∑ k ∈ range K,
            min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / K)) (t k) (J k))) / K,
    ?_, ?_⟩
  · rw [div_lt_iff₀ hKr]
    exact hsum
  · intro D' hD'
    exact GwQ6.power_bound_mono (D := 729 / 5) (by norm_num) hD' (if_capped_at hK t J)

end GwPaper.Ik
