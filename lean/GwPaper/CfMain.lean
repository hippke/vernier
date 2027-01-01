-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CfUpper
import GwPaper.CfMuAnti

/-!
# Cf: numbers of the upper bound at D = 143 (frozen interface)

Source: the U9 population-mixture notes, Sect. 1.2,
U5 Lemma I4 (closed-form Laguerre spectrum).
(population bound 0.89829 at D = 143 with these `muHat`, truncation `y* = 130.90`, `J = 900`, `M1 = 200`, arb).

## Proof plan (statements unchanged, only the two imports were added)
* `cf_muHat_anti := cf_muHat_anti_aux` (CfMuAnti).
* `cf_upper_numbers := ⟨130, cfWhat, 100, cfWhat_nonneg, fun j hj => cfWhat_le j hj, cf_upper⟩`
  (CfWeights, CfUpper). Chosen certificate: `y* = 130`, `J = 100`, weights on the grid `i/2000`; exact integer
  mirror value 0.898440.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

/-- The overlap-moment table is non-increasing where `varBound` needs it. -/
theorem cf_muHat_anti : ∀ m ∈ Finset.Icc 1 200, muHat 201 ≤ muHat m := by
  exact cf_muHat_anti_aux

/-- A truncation with lower Poisson weights whose capped second-moment bound is below 0.9 at `D = 143`. -/
theorem cf_upper_numbers :
    ∃ (ystar : ℝ) (what : ℕ → ℝ) (J : ℕ), (∀ j, 0 ≤ what j) ∧ (∀ j < J, what j ≤ popWeight 143 j) ∧
      capBound (1 / 100) (radMean (htr ystar what J)) (varBound (htr ystar what J) 200 muHat) < 9 / 10 := by
  exact ⟨130, cfWhat, 100, cfWhat_nonneg, fun j hj => cfWhat_le j hj, cf_upper⟩

end GwPaper.Cr
