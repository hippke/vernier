-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDouble
import GwExponent.Algebra.YhMain

/-!
# Yg package: sampled estimates for the balanced fourth order (every pattern of net sign 0)

Statements:
* `yg_cont_bal4`: `yh_ext_balanced` in the notation `ygContEst 4 yeEps4 L C a` (exponents `3 = 12/4`, `3/2 = 6/4`).
* `yg_disc_bal4`: `∃ C ≥ 0, ∃ a, ∀ ε : Fin 4 → Bool, yeNet ε = 0 → ygDiscEst 4 ε L C a`.
Source:, plan items 1 and 3. Difficulty: easy.

Proof plan.
* `yg_cont_bal4`: `obtain ⟨C, hC, a, h⟩ := yh_ext_balanced L hL; refine ⟨C, hC, a, ?_⟩`;
  `intro T' hT' f hf1 hf2 hsupp`; `have e1 : (12 : ℝ) / ((4 : ℕ) : ℝ) = 3 := by norm_num` and
  `have e2 : (6 : ℝ) / ((4 : ℕ) : ℝ) = 3 / 2 := by norm_num`; `rw [e1, e2]` (after `unfold ygContEst` or `show`);
  `exact h T' hT' f hf1 hf2 hsupp`.
* `yg_disc_bal4`: `obtain ⟨C, hC, a, h⟩ := yg_cont_bal4 L hL`;
  `obtain ⟨C', hC', h'⟩ := yg_transfer_est 4 (by norm_num) (by norm_num) yeEps4 L hL a C hC h`;
  `refine ⟨C', hC', a, fun ε hε => ?_⟩`; `obtain ⟨σ, hσ⟩ := yg_perm_exists4 ε hε`;
  `exact yg_disc_of_perm σ ε (hσ ▸ h')` (or `rw [← hσ] at h'`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The balanced continuous estimate in the notation of this part. -/
theorem yg_cont_bal4 (L : ℝ) (hL : 1 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ygContEst 4 yeEps4 L C a := by
  obtain ⟨C, hC, a, h⟩ := yh_ext_balanced L hL
  refine ⟨C, hC, a, ?_⟩
  unfold ygContEst
  intro T' hT' f hf1 hf2 hsupp
  have e1 : (12 : ℝ) / ((4 : ℕ) : ℝ) = 3 := by norm_num
  have e2 : (6 : ℝ) / ((4 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rw [e1, e2]
  exact h T' hT' f hf1 hf2 hsupp

/-- Sampled estimates for every balanced pattern of order 4. -/
theorem yg_disc_bal4 (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ ε : Fin 4 → Bool, yeNet ε = 0 → ygDiscEst 4 ε L C a := by
  obtain ⟨C, hC, a, h⟩ := yg_cont_bal4 L hL
  obtain ⟨C', hC', h'⟩ := yg_transfer_est 4 (by norm_num) (by norm_num) yeEps4 L hL a C hC h
  refine ⟨C', hC', a, fun ε hε => ?_⟩
  obtain ⟨σ, hσ⟩ := yg_perm_exists4 ε hε
  rw [← hσ] at h'
  exact yg_disc_of_perm σ ε h'

end GwExponent.Algebra
