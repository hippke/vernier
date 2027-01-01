-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgPmfConv
import GwPaper.TgMonoExp

/-!
# Tg: downward rebinning of a pmf (R8 Lemma S7)

Sub-part Tg (group Ct), package `TgRebin`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 ("rebinned downward to <= 512 points"), `cert.ncx2_cdf_table` floor lookup.

## Statement
If the upper tails of the pmf `q` are dominated by those of `p` (both summing to 1), then for monotone `g`,
`Σ' T, q T g(T/Lv) ≤ Σ' T, p T g(T/Lv)`.

## Proof plan
Apply `tg_mono_exp` to `levelMeasure Lv q`, `levelMeasure Lv p` (`tg_lintegral_level`); their tails:
`levelMeasure Lv p (Ici r) = Σ' T, if r ≤ T/Lv then p T else 0` (`Measure.sum_apply`, `Measure.dirac_apply'`,
`Set.indicator`), and `r ≤ T/Lv ⟺ ⌈r Lv⌉₊ ≤ T` for `T : ℕ` (`Nat.ceil_le`, `le_div_iff₀`); `Ioi` likewise with
`⌊r Lv⌋₊ + 1`. Probability from `hp`, `hq` (`Measure.sum_apply univ`, `Measure.dirac_apply_of_mem`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Tail of a level measure: for a set `S` whose level points `T/Lv` lie in `S` exactly when `N ≤ T`. -/
private lemma tgrb_tail (Lv : ℕ) (q : ℕ → ℝ≥0∞) (S : Set ℝ) (hS : MeasurableSet S) (N : ℕ)
    (h : ∀ T : ℕ, (T : ℝ) / Lv ∈ S ↔ N ≤ T) :
    levelMeasure Lv q S = ∑' T, if N ≤ T then q T else 0 := by
  unfold levelMeasure
  rw [Measure.sum_apply _ hS]
  refine tsum_congr fun T => ?_
  rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hT : N ≤ T
  · rw [if_pos hT, Set.indicator_of_mem ((h T).2 hT), Pi.one_apply, mul_one]
  · rw [if_neg hT, Set.indicator_of_notMem (fun hm => hT ((h T).1 hm)), mul_zero]

theorem tg_rebin (Lv : ℕ) (hLv : 0 < Lv) (p q : ℕ → ℝ≥0∞) (hp : ∑' T, p T = 1) (hq : ∑' T, q T = 1)
    (htail : ∀ T, (∑' T', if T ≤ T' then q T' else 0) ≤ ∑' T', if T ≤ T' then p T' else 0)
    (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    ∑' T, q T * g ((T : ℝ) / Lv) ≤ ∑' T, p T * g ((T : ℝ) / Lv) := by
  have hLvR : (0 : ℝ) < (Lv : ℝ) := by exact_mod_cast hLv
  have hprob : ∀ r : ℕ → ℝ≥0∞, ∑' T, r T = 1 → IsProbabilityMeasure (levelMeasure Lv r) := by
    intro r hr
    constructor
    rw [levelMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hr
  have : IsProbabilityMeasure (levelMeasure Lv p) := hprob p hp
  have : IsProbabilityMeasure (levelMeasure Lv q) := hprob q hq
  have hci : ∀ r : ℝ, levelMeasure Lv q (Ici r) ≤ levelMeasure Lv p (Ici r) := by
    intro r
    rw [tgrb_tail Lv q (Ici r) measurableSet_Ici (⌈r * (Lv : ℝ)⌉₊), tgrb_tail Lv p (Ici r) measurableSet_Ici
      (⌈r * (Lv : ℝ)⌉₊)]
    · exact htail _
    · intro T
      rw [Set.mem_Ici, le_div_iff₀ hLvR, Nat.ceil_le]
    · intro T
      rw [Set.mem_Ici, le_div_iff₀ hLvR, Nat.ceil_le]
  have hoi : ∀ r : ℝ, levelMeasure Lv q (Ioi r) ≤ levelMeasure Lv p (Ioi r) := by
    intro r
    by_cases h0 : 0 ≤ r * (Lv : ℝ)
    · have hN : ∀ T : ℕ, (T : ℝ) / Lv ∈ Ioi r ↔ ⌊r * (Lv : ℝ)⌋₊ + 1 ≤ T := by
        intro T
        rw [Set.mem_Ioi, lt_div_iff₀ hLvR, ← Nat.lt_iff_add_one_le, Nat.floor_lt h0]
      rw [tgrb_tail Lv q (Ioi r) measurableSet_Ioi _ hN, tgrb_tail Lv p (Ioi r) measurableSet_Ioi _ hN]
      exact htail _
    · have hN : ∀ T : ℕ, (T : ℝ) / Lv ∈ Ioi r ↔ 0 ≤ T := by
        intro T
        rw [Set.mem_Ioi, lt_div_iff₀ hLvR]
        constructor
        · intro _; exact Nat.zero_le T
        · intro _
          have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
          linarith [not_le.mp h0]
      rw [tgrb_tail Lv q (Ioi r) measurableSet_Ioi _ hN, tgrb_tail Lv p (Ioi r) measurableSet_Ioi _ hN]
      exact htail _
  have key := tg_mono_exp (levelMeasure Lv p) (levelMeasure Lv q) hci hoi g hg
  rw [tg_lintegral_level, tg_lintegral_level] at key
  exact key

end GwPaper.Ct
