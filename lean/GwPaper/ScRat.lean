-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScRat`: casts between the rational data and the real bound functions

Source: `ScDefs.lean` (`scQN`, `scIobsLoQ`, `scIobsHiQ`, `scIobsLoR`, `scIobsHiR`).

## Proof plan
* `sc_qN_cast`: `Rat.num_div_den r`, `Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)`, `push_cast`
  (`Rat.cast_def`).
* `sc_iobsLoQ_cast`, `sc_iobsHiQ_cast`: `unfold`; `push_cast; ring` (`Rat.cast_div`, `Rat.cast_pow`, ...).
* nonnegativity for `t > 0`: `unfold; positivity`.
-/

open Real

namespace GwPaper.Sg

theorem sc_qN_cast {r : ℚ} (hr : 0 ≤ r) : ((scQN r : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := by
  have h1 : ((scQN r : ℕ) : ℤ) = r.num := by
    unfold scQN
    exact Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)
  have h2 : ((scQN r : ℕ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast h1
  rw [h2, Rat.cast_def]

theorem sc_iobsLoQ_cast (t : ℚ) : ((scIobsLoQ t : ℚ) : ℝ) = scIobsLoR t := by
  unfold scIobsLoQ scIobsLoR
  push_cast
  ring

theorem sc_iobsHiQ_cast (t : ℚ) : ((scIobsHiQ t : ℚ) : ℝ) = scIobsHiR t := by
  unfold scIobsHiQ scIobsHiR
  push_cast
  ring

theorem sc_iobsLoR_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ scIobsLoR t := by
  unfold scIobsLoR
  positivity

theorem sc_iobsHiR_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ scIobsHiR t := by
  unfold scIobsHiR
  positivity

end GwPaper.Sg
