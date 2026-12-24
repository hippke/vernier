-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnMixAlg: the sign-pattern average of the Gaussian shift densities is `flipDens`

Statements.
* `pn_card_signPats`: `#{±1}^k = 2^k`.
* `pn_mem_signPats`: `ε ∈ signPats k ↔ ∀ j, ε j = 1 ∨ ε j = -1`.
* `pn_sum_signPats_prod`: `Σ_{ε ∈ {±1}^k} Π_j e^{(ε_j a_j) y_j - (ε_j a_j)²/2} = 2^k · flipDens a y`.

Proof plan.
* `pn_card_signPats`: `unfold signPats; rw [Fintype.card_piFinset]`, `Finset.card_pair (by norm_num : (1:ℝ) ≠ -1)`,
  `Finset.prod_const, Finset.card_univ, Fintype.card_fin`.
* `pn_mem_signPats`: `unfold signPats; simp [Fintype.mem_piFinset]`.
* `pn_sum_signPats_prod`: `unfold signPats flipDens`; `← Finset.prod_univ_sum` (`∏ i, ∑ j ∈ t i, f i j =
  ∑ x ∈ Fintype.piFinset t, ∏ i, f i (x i)`); each factor
  `Σ_{s ∈ {1,-1}} e^{s a y - (s a)²/2} = e^{a y - a²/2} + e^{-a y - a²/2} = 2 cosh(a y) e^{-a²/2}`
  (`Finset.sum_pair (by norm_num : (1:ℝ) ≠ -1)`, `Real.cosh_eq`, `Real.exp_add`/`Real.exp_sub`, `ring_nf`); then
  `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`.

Helper lemmas: `private` or prefix `pnMixAlg_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_card_signPats (k : ℕ) : (signPats k).card = 2 ^ k := by
  unfold signPats
  rw [Fintype.card_piFinset]
  simp [Finset.card_pair (by norm_num : (1:ℝ) ≠ -1)]

theorem pn_mem_signPats {k : ℕ} (ε : Fin k → ℝ) : ε ∈ signPats k ↔ ∀ j, ε j = 1 ∨ ε j = -1 := by
  unfold signPats
  simp [Fintype.mem_piFinset]

/-- One factor of the sign-pattern sum: `Σ_{s = ±1} e^{s a y - (s a)²/2} = 2 cosh(a y) e^{-a²/2}`. -/
private theorem pnMixAlg_factor (a y : ℝ) :
    ∑ s ∈ ({1, -1} : Finset ℝ), Real.exp (s * a * y - (s * a) ^ 2 / 2)
      = 2 * (Real.cosh (a * y) * Real.exp (-(a) ^ 2 / 2)) := by
  rw [Finset.sum_pair (by norm_num : (1:ℝ) ≠ -1)]
  have h1 : Real.exp (1 * a * y - (1 * a) ^ 2 / 2)
      = Real.exp (a * y) * Real.exp (-(a) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((-1) * a * y - ((-1) * a) ^ 2 / 2)
      = Real.exp (-(a * y)) * Real.exp (-(a) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, Real.cosh_eq]
  ring

theorem pn_sum_signPats_prod {k : ℕ} (a y : Fin k → ℝ) :
    ∑ ε ∈ signPats k, ∏ j, Real.exp (ε j * a j * y j - (ε j * a j) ^ 2 / 2) = 2 ^ k * flipDens a y := by
  have key : ∑ ε ∈ signPats k, ∏ j, Real.exp (ε j * a j * y j - (ε j * a j) ^ 2 / 2)
      = ∏ j, ∑ s ∈ ({1, -1} : Finset ℝ), Real.exp (s * a j * y j - (s * a j) ^ 2 / 2) := by
    rw [Finset.prod_univ_sum]
    unfold signPats
    rfl
  rw [key]
  unfold flipDens
  rw [Finset.prod_congr rfl (fun j _ => pnMixAlg_factor (a j) (y j))]
  simp [Finset.prod_mul_distrib, Finset.prod_const]

end GwPaper.Pm
