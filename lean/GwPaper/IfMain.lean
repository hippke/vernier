-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IaMain
import GwPaper.IbMain
import GwPaper.IcMain
import GwQ5.Main
import GwPaper.IfBridge
import GwPaper.IfCapped

/-!
# If (group Ik): headline theorems of the independent-cell ceiling (Sect. 4.1, Table 1 rows 1-3)

No hypothesis of any kind (model: GwQ2/GwQ6's `nullLaw nCells chi4`, `altLaw nCells chi4 (Qpop D)`,
`N = 4.1177·10^22`, size `0.01`, population power `0.9`).
* `if_capped_headline`: no test of size `≤ 0.01` reaches population power `0.9` at any depth `D ≥ 145.8`
  (per-orientation capped bound, Eq. (capped) in its sharp form; replaces "145.78 (Lean 4 + arb)" by a fully
  kernel-checked `145.8`; the float crossing of the exact per-orientation optimum is `145.7815`).
* `if_bestPower_lt`, `if_bestPower_ge`: `bestPower N 145.26 0.01 ≥ 0.9 > bestPower N D 0.01` for `D ≥ 145.8`.
* `if_npDepth_bracket`: the Neyman-Pearson-optimal `D90` of the independent-cell model lies in `[145.26, 145.8]`
  (the paper's "145.3 ± 0.3" is a Monte-Carlo estimate; this is the proved bracket; `145.43` remains
  `GwQ6.q2_D90_lt_dft` with arb hypotheses).

Packages (see the design notes of part If): `IfBridge` (GwQ1 max test in GwQ2's model),
`IfCapped` (`if_capped_le`: explicit `B < 0.9` bounding every size-`0.01` test at every `D' ≥ 145.8`), this file.

## Proof plan (statements frozen in the Ik design)
* `if_capped_headline`: `obtain ⟨B, hB, h⟩ := if_capped_le`; `intro D' hD' ψ hψ hs`;
  `exact (h D' hD' ψ hψ hs).trans_lt hB`.
* `if_bestPower_lt`: `obtain ⟨B, hB, h⟩ := if_capped_le`; `intro D' hD'`; `refine lt_of_le_of_lt ?_ hB`;
  `apply csSup_le` (pattern: end of `GwQ6.q2_D90_lt`, `GwQ6/Corollary.lean`):
  nonempty by the zero test `⟨_, fun _ => 0, TauCeti.IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩, by simp, rfl⟩`
  (size goal `∫ 0 ≤ 1/100`: `simp; norm_num` or `by simp`); upper bound
  `rintro β ⟨ψ, hψ, hsize, rfl⟩; exact h D' hD' ψ hψ hsize`.
* `if_bestPower_ge`: `obtain ⟨h1, h2⟩ := if_maxTest_certified`;
  `exact h2.trans (GwQ6.power_le_bestPower (by norm_num) (if_indicator_isTest nCells GwQ1.tThr) h1)`.
* `if_npDepth_bracket`: let `S = {D | 0 < D ∧ 9/10 ≤ bestPower nCells D (1/100)}` (unfold `npDepth`).
  Key fact `hS : ∀ D ∈ S, D ≤ 729/5`: `by_contra h`, `push Not at h` (or `not_le.1 h`; `push_neg` is deprecated), then `if_bestPower_lt D h.le` contradicts `9/10 ≤ …`
  (`linarith` or `lt_irrefl`). Lower: `le_csSup ⟨729/5, hS⟩ ⟨by norm_num, if_bestPower_ge⟩`.
  Upper: `csSup_le ⟨7263/50, by norm_num, if_bestPower_ge⟩ hS`.
  (`GwQ6.bestPower_antitone` is not needed.)
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- **Headline: `D90 < 145.8` for independent cells, fully kernel-checked.** -/
theorem if_capped_headline : ∀ D' : ℝ, 729 / 5 ≤ D' →
    ∀ ψ : (Fin nCells → ℝ) → ℝ, TauCeti.IsStatisticalTest ψ →
      ∫ x, ψ x ∂GwQ2.nullLaw nCells GwQ2.chi4 ≤ 1 / 100 →
        ∫ x, ψ x ∂GwQ2.altLaw nCells GwQ2.chi4 (GwQ6.Qpop D') < 9 / 10 := by
  obtain ⟨B, hB, h⟩ := if_capped_le
  intro D' hD' ψ hψ hs
  exact (h D' hD' ψ hψ hs).trans_lt hB

/-- Best population power at size `0.01` is `< 0.9` at every depth `≥ 145.8`. -/
theorem if_bestPower_lt : ∀ D' : ℝ, 729 / 5 ≤ D' → GwQ6.bestPower nCells D' (1 / 100) < 9 / 10 := by
  obtain ⟨B, hB, h⟩ := if_capped_le
  intro D' hD'
  refine lt_of_le_of_lt ?_ hB
  apply csSup_le
  · exact ⟨_, fun _ => 0, TauCeti.IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩, by simp, rfl⟩
  · rintro β ⟨ψ, hψ, hsize, rfl⟩
    exact h D' hD' ψ hψ hsize

/-- Best population power at size `0.01` is `≥ 0.9` at depth `145.26` (the max test of `GwQ5`). -/
theorem if_bestPower_ge : (9 / 10 : ℝ) ≤ GwQ6.bestPower nCells (7263 / 50) (1 / 100) := by
  obtain ⟨h1, h2⟩ := if_maxTest_certified
  exact h2.trans (GwQ6.power_le_bestPower (by norm_num) (if_indicator_isTest nCells GwQ1.tThr) h1)

/-- **Headline: the NP-optimal `D90` of the independent-cell model lies in `[145.26, 145.8]`.** -/
theorem if_npDepth_bracket : (7263 / 50 : ℝ) ≤ npDepth nCells (1 / 100) (9 / 10) ∧
    npDepth nCells (1 / 100) (9 / 10) ≤ 729 / 5 := by
  have hS : ∀ D ∈ {D : ℝ | 0 < D ∧ (9 / 10 : ℝ) ≤ GwQ6.bestPower nCells D (1 / 100)}, D ≤ 729 / 5 := by
    intro D hD
    by_contra h
    have h' := not_le.1 h
    exact absurd hD.2 (not_le.2 (if_bestPower_lt D h'.le))
  unfold npDepth
  constructor
  · apply le_csSup ⟨729 / 5, hS⟩
    exact ⟨by norm_num, if_bestPower_ge⟩
  · exact csSup_le ⟨7263 / 50, by norm_num, if_bestPower_ge⟩ hS

end GwPaper.Ik
