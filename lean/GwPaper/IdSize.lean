-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs

/-!
# IdSize (sub-part Id, group Ik): the exact size of the max test and its monotonicity in the threshold

Source: the design notes of part Id ("Mathematics", first bullet); `GwQ1.maxTest_size_exact`.

`maxSize n t = (nullLaw n).real (maxTest n t)` (`IkDefs`). Statements:
* `idz_maxSize_eq`: `maxSize n t = 1 - (1 - chiSf 1 t)^n` for `t ≥ 0`;
* `id_maxSize_antitoneOn`: `maxSize n` is antitone on `[0, ∞)`;
* `id_maxSize_le_of_pow`: `1 - α ≤ (1 - chiSf 1 t)^n → maxSize n t ≤ α`;
* `id_lt_maxSize_of_pow`: `¬ (1 - α ≤ (1 - chiSf 1 t)^n) → α < maxSize n t` (the hypothesis is written with `¬ ≤`
  because `x ^ nCells < y` on `ℝ` hits `maximum recursion depth` in the elaborator, see `IdNumTools`).

## Proof plan
* `idz_maxSize_eq`: `unfold maxSize; rw [Measure.real, GwQ1.maxTest_size_exact n ht]` (or `measureReal_def`).
  Let `q := (1 - chiSf 1 t)^n`; `0 ≤ q ≤ 1` from `GwQ1.chiSf_nonneg 1 ht`, `GwQ1.chiSf_le_one 1 ht`
  (`pow_nonneg`, `pow_le_one₀`). Then `(1 - ENNReal.ofReal q).toReal = 1 - q`:
  `ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hq1) ENNReal.one_ne_top`, `ENNReal.toReal_one`,
  `ENNReal.toReal_ofReal hq0`.
* `id_maxSize_antitoneOn`: for `0 ≤ a ≤ b`, rewrite both sides by `idz_maxSize_eq`; it suffices
  `(1 - chiSf 1 a)^n ≤ (1 - chiSf 1 b)^n`: `pow_le_pow_left₀ (h0 : 0 ≤ 1 - chiSf 1 a) (h : 1 - chiSf 1 a ≤ 1 - chiSf 1 b) n`
  with `GwQ1.chiSf_antitoneOn 1 ha hb hab` and `GwQ1.chiSf_le_one 1 ha`; then `linarith`.
* the last two: rewrite by `idz_maxSize_eq` and `linarith` (last one: `have := not_le.1 h`, `n` is a variable here).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- Exact size of the max test. -/
theorem idz_maxSize_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : maxSize n t = 1 - (1 - GwQ1.chiSf 1 t) ^ n := by
  have hS0 : 0 ≤ GwQ1.chiSf 1 t := GwQ1.chiSf_nonneg 1 ht
  have hS1 : GwQ1.chiSf 1 t ≤ 1 := GwQ1.chiSf_le_one 1 ht
  have hq0 : 0 ≤ (1 - GwQ1.chiSf 1 t) ^ n := pow_nonneg (by linarith) n
  have hq1 : (1 - GwQ1.chiSf 1 t) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold maxSize
  rw [Measure.real, GwQ1.maxTest_size_exact n ht,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hq1) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq0]

/-- The size of the max test decreases with the threshold. -/
theorem id_maxSize_antitoneOn (n : ℕ) : AntitoneOn (maxSize n) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  rw [idz_maxSize_eq n ha', idz_maxSize_eq n hb']
  have h0 : 0 ≤ 1 - GwQ1.chiSf 1 a := by linarith [GwQ1.chiSf_le_one 1 ha']
  have hle : 1 - GwQ1.chiSf 1 a ≤ 1 - GwQ1.chiSf 1 b := by
    have := GwQ1.chiSf_antitoneOn 1 ha hb hab
    linarith
  have hp : (1 - GwQ1.chiSf 1 a) ^ n ≤ (1 - GwQ1.chiSf 1 b) ^ n := pow_le_pow_left₀ h0 hle n
  linarith

/-- Size `≤ α` from the power inequality. -/
theorem id_maxSize_le_of_pow {n : ℕ} {t α : ℝ} (ht : 0 ≤ t)
    (h : 1 - α ≤ (1 - GwQ1.chiSf 1 t) ^ n) : maxSize n t ≤ α := by
  rw [idz_maxSize_eq n ht]
  linarith

/-- Size `> α` from the strict reverse power inequality. -/
theorem id_lt_maxSize_of_pow {n : ℕ} {t α : ℝ} (ht : 0 ≤ t)
    (h : ¬ (1 - α ≤ (1 - GwQ1.chiSf 1 t) ^ n)) : α < maxSize n t := by
  rw [idz_maxSize_eq n ht]
  have h' := not_le.1 h
  linarith

end GwPaper.Ik
