-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnCore

/-!
# PnSquares: tests that use only the squared data components (any statistic of the segment powers)

Statements.
* `pn_flipInv_squares`, `pn_measurableSet_squares`: for measurable `B ⊆ ℝ^k`, `E_B = {y | (y_j²)_j ∈ B}` is measurable and
  flip-invariant. `pn_flipInv_sumSq`, `pn_measurableSet_sumSq`: the same for `{y | Σ_j y_j² ∈ B}`, `B ⊆ ℝ`.
* `pn_squares_power_le`: a test `(y_j²)_j ∈ B` of level `α` has power `≤ α + √((exp(Σ a_j⁴/2) - 1) α)` at signal `a`.
* `pn_squares_power_le_cap`: if moreover `a_j² ≤ c` for all `j` and `Σ_j a_j² ≤ Λ` (`c ≥ 0`), the power is
  `≤ α + √((exp(c Λ/2) - 1) α)`.

Proof plan.
* flip invariance: `(ε_j y_j)² = ε_j² y_j² = y_j²` because `ε_j² = 1` (case split on `hε j`, `ring`/`simp`); so the defining
  vectors agree (`funext`) and the iff is `Iff.rfl` after rewriting. Measurability: `hB.preimage (by fun_prop)` with
  `measurable_pi_lambda`, and for the sum `hB.preimage (by fun_prop)` (`Finset.measurable_sum`).
* `pn_squares_power_le`: `{x | (fun j => (x j + a j)^2) ∈ B} = {x | x + a ∈ E_B}` (`rfl`/`Set.ext` + `Pi.add_apply`), and
  `gaussPi E_B` is the level (`{x | (fun j => x j ^ 2) ∈ B} = E_B` by `rfl`); apply `PnCore.pn_flipInv_power_le`.
* `pn_squares_power_le_cap`: `PnCosh.pn_sum_pow_four_le` gives `Σ a⁴ ≤ c Σ a² ≤ c Λ`; monotonicity of `exp`, `√` and
  multiplication by `α ≥ 0`; `ENNReal.ofReal_le_ofReal`, `le_trans`.

Helper lemmas: `private` or prefix `pnSquares_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

/-- A sign flip leaves every squared component unchanged. -/
private lemma pnSquares_sq_flip {k : ℕ} (ε : Fin k → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) (y : Fin k → ℝ) :
    (fun j => (ε j * y j) ^ 2) = (fun j => y j ^ 2) := by
  funext j
  rcases hε j with h | h <;> simp [h]

theorem pn_flipInv_squares {k : ℕ} (B : Set (Fin k → ℝ)) : IsFlipInv {y : Fin k → ℝ | (fun j => y j ^ 2) ∈ B} := by
  intro ε hε y
  show (fun j => (ε j * y j) ^ 2) ∈ B ↔ (fun j => y j ^ 2) ∈ B
  rw [pnSquares_sq_flip ε hε y]

theorem pn_measurableSet_squares {k : ℕ} (B : Set (Fin k → ℝ)) (hB : MeasurableSet B) :
    MeasurableSet {y : Fin k → ℝ | (fun j => y j ^ 2) ∈ B} := by
  have hf : Measurable (fun y : Fin k → ℝ => fun j => y j ^ 2) :=
    Measurable.of_eval (fun j => (measurable_pi_apply j).pow_const 2)
  exact hB.preimage hf

theorem pn_flipInv_sumSq {k : ℕ} (B : Set ℝ) : IsFlipInv {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} := by
  intro ε hε y
  show ∑ j, (ε j * y j) ^ 2 ∈ B ↔ ∑ j, y j ^ 2 ∈ B
  have h : ∑ j, (ε j * y j) ^ 2 = ∑ j, y j ^ 2 :=
    Finset.sum_congr rfl (fun j _ => by rcases hε j with h | h <;> simp [h])
  rw [h]

theorem pn_measurableSet_sumSq {k : ℕ} (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} := by
  have hf : Measurable (fun y : Fin k → ℝ => ∑ j, y j ^ 2) :=
    Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).pow_const 2)
  exact hB.preimage hf

theorem pn_squares_power_le {k : ℕ} (a : Fin k → ℝ) (B : Set (Fin k → ℝ)) (hB : MeasurableSet B) (α : ℝ)
    (hα : 0 ≤ α) (hlev : gaussPi k {x | (fun j => x j ^ 2) ∈ B} ≤ ENNReal.ofReal α) :
    gaussPi k {x | (fun j => (x j + a j) ^ 2) ∈ B} ≤
      ENNReal.ofReal (α + √((Real.exp ((∑ j, a j ^ 4) / 2) - 1) * α)) := by
  have hE : MeasurableSet {y : Fin k → ℝ | (fun j => y j ^ 2) ∈ B} := pn_measurableSet_squares B hB
  have hinv : IsFlipInv {y : Fin k → ℝ | (fun j => y j ^ 2) ∈ B} := pn_flipInv_squares B
  have hset : {x : Fin k → ℝ | (fun j => (x j + a j) ^ 2) ∈ B} =
      {x : Fin k → ℝ | x + a ∈ {y : Fin k → ℝ | (fun j => y j ^ 2) ∈ B}} := rfl
  rw [hset]
  exact pn_flipInv_power_le a _ hE hinv α hα hlev

theorem pn_squares_power_le_cap {k : ℕ} (a : Fin k → ℝ) (c Λ : ℝ) (hc : 0 ≤ c) (hcap : ∀ j, a j ^ 2 ≤ c)
    (hΛ : ∑ j, a j ^ 2 ≤ Λ) (B : Set (Fin k → ℝ)) (hB : MeasurableSet B) (α : ℝ) (hα : 0 ≤ α)
    (hlev : gaussPi k {x | (fun j => x j ^ 2) ∈ B} ≤ ENNReal.ofReal α) :
    gaussPi k {x | (fun j => (x j + a j) ^ 2) ∈ B} ≤
      ENNReal.ofReal (α + √((Real.exp (c * Λ / 2) - 1) * α)) := by
  refine (pn_squares_power_le a B hB α hα hlev).trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : ∑ j, a j ^ 4 ≤ c * Λ :=
    (pn_sum_pow_four_le a c hcap).trans (mul_le_mul_of_nonneg_left hΛ hc)
  have he : Real.exp ((∑ j, a j ^ 4) / 2) ≤ Real.exp (c * Λ / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hm : (Real.exp ((∑ j, a j ^ 4) / 2) - 1) * α ≤ (Real.exp (c * Λ / 2) - 1) * α :=
    mul_le_mul_of_nonneg_right (by linarith) hα
  have hs := Real.sqrt_le_sqrt hm
  linarith

end GwPaper.Pm
