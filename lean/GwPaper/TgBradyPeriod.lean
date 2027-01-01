-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: periodicity of the Brady path in the drift index (R9 Lemma FDMT-1 item 1)

Sub-part Tg (group Ct), package `TgBradyPeriod`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma FDMT-1 item 1 (`p_{cM + Delta0}(s) = c s + p_{Delta0}(s)`); checked exactly (L = 1..8, all d < 4M + 3: 0 failures).

## Statement
`bradyPath L (c 2^L + d) s = c s + bradyPath L d s` for `s < 2^L` and every `d` (not only `d < 2^L`).

## Proof plan
Induction on `L` generalising `c d s`. Step `L + 1`: `(c 2^{L+1} + d)/2 = c 2^L + d/2`, `% 2 = d % 2`
(`Nat.add_mul_div_left`, `Nat.add_mul_mod_self_left`, `pow_succ`, `omega`-friendly rewriting); case `s < 2^L`: IH;
case `s ≥ 2^L`: IH at `s - 2^L` and `c 2^L + c (s - 2^L) = c s` (`Nat.mul_sub`, `Nat.add_sub_cancel'`, `ring`/`omega`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_brady_period (L c d s : ℕ) (hs : s < 2 ^ L) :
    bradyPath L (c * 2 ^ L + d) s = c * s + bradyPath L d s := by
  induction L generalizing c d s with
  | zero =>
    have h0 : s = 0 := by simpa using hs
    subst h0
    simp [bradyPath]
  | succ L ih =>
    have h1 : c * 2 ^ (L + 1) + d = 2 * (c * 2 ^ L) + d := by
      rw [pow_succ]; ring
    have hdiv : (c * 2 ^ (L + 1) + d) / 2 = c * 2 ^ L + d / 2 := by
      rw [h1]; generalize c * 2 ^ L = k; omega
    have hmod : (c * 2 ^ (L + 1) + d) % 2 = d % 2 := by
      rw [h1]; generalize c * 2 ^ L = k; omega
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    by_cases hlt : s < 2 ^ L
    · simp only [bradyPath, hlt, ite_true]
      rw [hdiv, ih c (d / 2) s hlt]
    · obtain ⟨t, rfl⟩ : ∃ t, s = 2 ^ L + t := ⟨s - 2 ^ L, by omega⟩
      have ht : t < 2 ^ L := by omega
      have hnlt : ¬ (2 ^ L + t < 2 ^ L) := by omega
      simp only [bradyPath, hnlt, ite_false, Nat.add_sub_cancel_left]
      rw [hdiv, hmod, ih c (d / 2) t ht]
      ring

end GwPaper.Ct
