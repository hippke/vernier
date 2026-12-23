-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgEst
import GwExponent.Algebra.YcMain

/-!
# Yg package: sampled estimates for orders 3, 4, 5 with nonzero net sign

Statement `yg_disc_nonbal`: `∀ L ≥ 1, ∃ C ≥ 0, ∃ a, ∀ k ∈ [3, 5], ∀ ε` with `yeNet ε ≠ 0`, `ygDiscEst k ε L C a`.
Source:, plan item 3 (`yc_ext_nonbalanced` + `yf_transfer`). Difficulty: easy.

Proof plan. `obtain ⟨Cc, hCc, ac, hc⟩ := yc_ext_nonbalanced L hL`. For each `k ∈ {3,4,5}` and `ε` with net `≠ 0`,
`hc k hk3 hk5 ε hε : ygContEst k ε L Cc ac` (definitional: `exact hc k hk3 hk5 ε hε`), so
`yg_transfer_est k (by omega) hk5 ε L hL ac Cc hCc …` gives a constant for `(k, ε)`. Make it uniform in `ε` with
`yg_disc_unif (P := fun ε => yeNet ε ≠ 0)` for `k = 3`, `4`, `5` separately (`C₃, C₄, C₅`), and take
`C = C₃ + C₄ + C₅`, `a = ac`; for a given `k` do `interval_cases k` and use `yg_disc_mono` (`C_k ≤ C₃ + C₄ + C₅` by
`linarith` from the nonnegativity of the three constants, `le_rfl` for `a`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- For one order `1 ≤ k ≤ 5`: a single constant for all patterns with nonzero net sign, given the
continuous bound for those patterns (transfer by `yg_transfer_est`, uniformity by `yg_disc_unif`). -/
private theorem yg_disc_nonbal_order (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (L : ℝ) (hL : 1 ≤ L)
    (Cc : ℝ) (hCc : 0 ≤ Cc) (ac : ℕ)
    (hc : ∀ ε : Fin k → Bool, yeNet ε ≠ 0 → ygContEst k ε L Cc ac) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : Fin k → Bool, yeNet ε ≠ 0 → ygDiscEst k ε L C ac :=
  yg_disc_unif (L := L) (a := ac) (fun ε => yeNet ε ≠ 0)
    (fun ε hε => yg_transfer_est k hk1 hk5 ε L hL ac Cc hCc (hc ε hε))

/-- Sampled estimates for `k = 3, 4, 5` and nonzero net sign. -/
theorem yg_disc_nonbal (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ k : ℕ, 3 ≤ k → k ≤ 5 → ∀ ε : Fin k → Bool, yeNet ε ≠ 0 →
      ygDiscEst k ε L C a := by
  obtain ⟨Cc, hCc, ac, hc⟩ := yc_ext_nonbalanced L hL
  obtain ⟨C3, hC3, h3⟩ := yg_disc_nonbal_order 3 (by norm_num) (by norm_num) L hL Cc hCc ac
    (fun ε hε => hc 3 (by norm_num) (by norm_num) ε hε)
  obtain ⟨C4, hC4, h4⟩ := yg_disc_nonbal_order 4 (by norm_num) (by norm_num) L hL Cc hCc ac
    (fun ε hε => hc 4 (by norm_num) (by norm_num) ε hε)
  obtain ⟨C5, hC5, h5⟩ := yg_disc_nonbal_order 5 (by norm_num) (by norm_num) L hL Cc hCc ac
    (fun ε hε => hc 5 (by norm_num) (by norm_num) ε hε)
  refine ⟨C3 + C4 + C5, by linarith, ac, fun k hk3 hk5 ε hε => ?_⟩
  interval_cases k
  · exact yg_disc_mono (h3 ε hε) hC3 (by linarith) le_rfl
  · exact yg_disc_mono (h4 ε hε) hC4 (by linarith) le_rfl
  · exact yg_disc_mono (h5 ε hε) hC5 (by linarith) le_rfl

end GwExponent.Algebra
