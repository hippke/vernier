-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgMaxTest
import GwPaper.IgFormula
import GwPaper.IfBridge
import GwPaper.IfMain

/-!
# Sub-part Ig (group Ik): headline theorems — the proved NP lower bound `D90 ≥ 145.40`

Paper, Sect. 4.1 ("… matching the Neyman–Pearson-optimal likelihood-ratio test …,
which reaches `D90 = 145.3 ± 0.3`"), conclusions ("`145.26 ≤ D90 < 145.43` in Lean 4 for independent cells"), Table 1.
Model: GwQ1 / GwQ2 / GwQ6 independent-cell model, `N = 4.1177·10^22` cells, size `0.01`, population power `0.9`.
No hypothesis of any kind.

* `ig_maxTest_global_power`: the max test rejects globally (any cell above `t`); its exact population power is
  `1 - (1 - p_sig(D,t)) (1 - e^{-t/2}(1+t/2))^(N-1)`, `p_sig = sigDet D t` (signal-cell detection).
* `ig_maxTest_14540_global`: the max test with threshold `tThr = 121.5926` has size `≤ 0.01` and population power
  `≥ 0.9` at `D = 145.40` (certified lower bound `0.900066`; float value `0.900082`; `GwQ5` gives `145.26` because it
  counts signal-cell detections only).
* `ig_bestPower_ge_14540`: best power at size `0.01` and `D = 145.40` is `≥ 0.9`.
* `ig_np_lower_14540`: **the NP-optimal `D90` is `≥ 145.40`** (`npDepth`, `IkDefs`).
* `ig_npDepth_bracket`: **`145.40 ≤ D90(NP) ≤ 145.8`** (upper end: `if_npDepth_bracket`, fully kernel-checked).

## Proof plan
* `ig_maxTest_global_power`: `rw [ig_global_power_sigDet N D ht]` (identical statement).
* `ig_maxTest_14540_global` (checked in a scratch file): `rw [if_maxTest_size_eq, if_maxTest_power_eq]`; `obtain ⟨h1, h2⟩ := ig_maxTest_14540`
  (`GwQ1.Ncells` and `nCells` are definitionally equal; it was checked in `IfBridge` that the elaborator accepts this
  for `GwQ5.q1_certified_kernel`). Size: `ENNReal.toReal_le_of_le_ofReal (by norm_num) h1`. Power:
  `(ENNReal.ofReal_le_iff_le_toReal hfin).1 h2`, `hfin : popPower … ≠ ⊤` via `← if_altLaw_apply nCells (727/5)
  (GwQ1.measurableSet_maxTest _ _)` and `haveI := GwQ6.altLaw_isProb (n := nCells) (by norm_num) (727/5);
  measure_ne_top _ _` (pattern: `if_maxTest_certified` plan in `IfBridge.lean`).
* `ig_bestPower_ge_14540`: `obtain ⟨h1, h2⟩ := ig_maxTest_14540_global`;
  `exact h2.trans (GwQ6.power_le_bestPower (by norm_num) (if_indicator_isTest nCells GwQ1.tThr) h1)`.
* `ig_np_lower_14540`: `unfold npDepth`; `hS : ∀ D ∈ S, D ≤ 729/5` exactly as in the `IfMain` plan
  (`by_contra`, `not_le.1`, `if_bestPower_lt D h.le` contradicts `9/10 ≤ bestPower …`);
  `exact le_csSup ⟨729/5, hS⟩ ⟨by norm_num, ig_bestPower_ge_14540⟩`.
* `ig_npDepth_bracket`: `⟨ig_np_lower_14540, if_npDepth_bracket.2⟩`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- **Exact population power of the max test with global rejection**:
`1 - (1 - p_sig) (1 - e^{-t/2}(1+t/2))^(N-1)`. -/
theorem ig_maxTest_global_power (N : ℕ) [NeZero N] (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (GwQ1.popPower N D (GwQ1.maxTest N t)).toReal =
      1 - (1 - sigDet D t) * (1 - GwQ1.chiSf 1 t) ^ (N - 1) := by
  exact ig_global_power_sigDet N D ht

/-- **The max test reaches `D90 = 145.40` (global rejection), as a test in the GwQ2/GwQ6 model.** -/
theorem ig_maxTest_14540_global :
    ∫ x, (GwQ1.maxTest nCells GwQ1.tThr).indicator (1 : (Fin nCells → ℝ) → ℝ) x
        ∂GwQ2.nullLaw nCells GwQ2.chi4 ≤ 1 / 100 ∧
      9 / 10 ≤ ∫ x, (GwQ1.maxTest nCells GwQ1.tThr).indicator (1 : (Fin nCells → ℝ) → ℝ) x
        ∂GwQ2.altLaw nCells GwQ2.chi4 (GwQ6.Qpop (727 / 5)) := by
  rw [if_maxTest_size_eq, if_maxTest_power_eq]
  obtain ⟨h1, h2⟩ := ig_maxTest_14540
  have := GwQ6.altLaw_isProb (n := nCells) (by norm_num) (727 / 5)
  have hfin : GwQ1.popPower nCells (727 / 5) (GwQ1.maxTest nCells GwQ1.tThr) ≠ ⊤ := by
    rw [← if_altLaw_apply nCells (727 / 5) (GwQ1.measurableSet_maxTest nCells GwQ1.tThr)]
    exact measure_ne_top _ _
  exact ⟨ENNReal.toReal_le_of_le_ofReal (by norm_num) h1,
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2⟩

/-- Best population power at size `0.01` is `≥ 0.9` at depth `145.40`. -/
theorem ig_bestPower_ge_14540 : (9 / 10 : ℝ) ≤ GwQ6.bestPower nCells (727 / 5) (1 / 100) := by
  obtain ⟨h1, h2⟩ := ig_maxTest_14540_global
  exact h2.trans (GwQ6.power_le_bestPower (by norm_num) (if_indicator_isTest nCells GwQ1.tThr) h1)

/-- **Headline: the Neyman–Pearson-optimal `D90` of the independent-cell model is `≥ 145.40`.** -/
theorem ig_np_lower_14540 : (727 / 5 : ℝ) ≤ npDepth nCells (1 / 100) (9 / 10) := by
  have hS : ∀ D ∈ {D : ℝ | 0 < D ∧ (9 / 10 : ℝ) ≤ GwQ6.bestPower nCells D (1 / 100)}, D ≤ 729 / 5 := by
    intro D hD
    by_contra h
    have h' := not_le.1 h
    exact absurd hD.2 (not_le.2 (if_bestPower_lt D h'.le))
  unfold npDepth
  apply le_csSup ⟨729 / 5, hS⟩
  exact ⟨by norm_num, ig_bestPower_ge_14540⟩

/-- **Headline: `145.40 ≤ D90(NP) ≤ 145.8`, both ends fully kernel-checked.** -/
theorem ig_npDepth_bracket : (727 / 5 : ℝ) ≤ npDepth nCells (1 / 100) (9 / 10) ∧
    npDepth nCells (1 / 100) (9 / 10) ≤ 729 / 5 := by
  exact ⟨ig_np_lower_14540, if_npDepth_bracket.2⟩

end GwPaper.Ik
