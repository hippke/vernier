-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs
import GwQ4.Q2Alt
import GwQ5.Main

/-!
# If (group Ik), package IfBridge: the max test of GwQ5 as a test in the GwQ2/GwQ6 model

Paper, Sect. 4.1 / Table 1 row 1 (`145.26`, max statistic reaches `D90`), used for the
lower end of the NP bracket `[145.26, 145.8]` (`if_bestPower_ge`, `if_npDepth_bracket` in `IfMain`).

## Mathematical content
`GwQ5.q1_certified_kernel` is stated in GwQ1's model (`GwQ1.nullLaw N = ⊗ chi2 1`, population probability
`GwQ1.popPower N D A = (1/N) Σ_u ∫_0^1 altLaw N u λ(D,c) (A) dc`) for the region `A = maxTest Ncells tThr`.
`GwQ6.bestPower` is a supremum over randomized tests `ψ` in GwQ2's model (`GwQ2.nullLaw n chi4`,
`GwQ2.altLaw n chi4 (Qpop D)`). The two models are the same:
* `GwQ1.nullLaw n = GwQ2.nullLaw n chi4` (`chi4 = chi2 1`);
* `GwQ2.altLaw n chi4 (Qpop D) A = GwQ1.popPower n D A` for measurable `A` (both equal the Gaussian population
  probability `popPowerG n (sigStd D) A` of `GwQ4`).
The non-randomized test `ψ = A.indicator 1` has `∫ ψ dμ = μ.real A`.

## Proof plan (every step below was type-checked in a scratch file)
* `if_nullLaw_eq`: `rw [← GwQ1.gaussCells_null_Q2, GwQ1.gaussCells_null]` (both in `GwQ4/Q2Alt.lean`,
  `GwQ4/GaussModel.lean`, namespace `GwQ1`).
* `if_altLaw_apply`: `rw [GwQ1.altLaw_eq_popPowerG_std n D A hA,
  GwQ1.popPowerG_eq n D _ (fun c _ => GwQ1.norm_sigStd_sq D c)]` (`GwQ6.Qpop D` is an `abbrev` for
  `chi4.withDensity (ofReal ∘ lamPop D)`, so the left side matches syntactically).
* `if_indicator_isTest`: `TauCeti.isStatisticalTest_indicator_one_iff.2 (GwQ1.measurableSet_maxTest n t)`.
* `if_maxTest_size_eq`, `if_maxTest_power_eq`: `rw [integral_indicator_one (GwQ1.measurableSet_maxTest n t)]`,
  then `Measure.real` is `(μ A).toReal` (`measureReal_def` / `rfl`), and `if_nullLaw_eq` resp. `if_altLaw_apply`.
* `if_maxTest_certified`: rewrite with the two equalities; `obtain ⟨h1, h2⟩ := GwQ5.q1_certified_kernel`.
  `GwQ1.Ncells` and `nCells = 41177 * 10^18` are definitionally equal, and the elaborator accepts
  `(GwQ5.q1_certified_kernel.1 : GwQ1.nullLaw nCells (GwQ1.maxTest nCells GwQ1.tThr) ≤ ENNReal.ofReal (1/100))`
  directly (checked). Size: `ENNReal.toReal_le_of_le_ofReal (by norm_num) h1`. Power:
  `(ENNReal.ofReal_le_iff_le_toReal hfin).1 h2` with `hfin : popPower … ≠ ⊤` from
  `← if_altLaw_apply` and `haveI := GwQ6.altLaw_isProb (n := nCells) (by norm_num) (7263/50); measure_ne_top _ _`.
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- GwQ1's null law is GwQ2's null law with `chi4`. -/
theorem if_nullLaw_eq (n : ℕ) : GwQ1.nullLaw n = GwQ2.nullLaw n GwQ2.chi4 := by
  rw [← GwQ1.gaussCells_null_Q2, GwQ1.gaussCells_null]

/-- GwQ2's population alternative evaluated on a measurable event is GwQ1's population probability. -/
theorem if_altLaw_apply (n : ℕ) (D : ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) A = GwQ1.popPower n D A := by
  rw [GwQ1.altLaw_eq_popPowerG_std n D A hA,
    GwQ1.popPowerG_eq n D _ (fun c _ => GwQ1.norm_sigStd_sq D c)]

/-- The max test is a (non-randomized) statistical test. -/
theorem if_indicator_isTest (n : ℕ) (t : ℝ) :
    TauCeti.IsStatisticalTest ((GwQ1.maxTest n t).indicator (1 : (Fin n → ℝ) → ℝ)) := by
  exact TauCeti.isStatisticalTest_indicator_one_iff.2 (GwQ1.measurableSet_maxTest n t)

/-- Size of the max test in GwQ2's model = GwQ1's null probability of the region. -/
theorem if_maxTest_size_eq (n : ℕ) (t : ℝ) :
    ∫ x, (GwQ1.maxTest n t).indicator (1 : (Fin n → ℝ) → ℝ) x ∂GwQ2.nullLaw n GwQ2.chi4 =
      (GwQ1.nullLaw n (GwQ1.maxTest n t)).toReal := by
  rw [integral_indicator_one (GwQ1.measurableSet_maxTest n t), if_nullLaw_eq]
  rfl

/-- Population power of the max test in GwQ2's model = GwQ1's `popPower` of the region. -/
theorem if_maxTest_power_eq (n : ℕ) (D t : ℝ) :
    ∫ x, (GwQ1.maxTest n t).indicator (1 : (Fin n → ℝ) → ℝ) x ∂GwQ2.altLaw n GwQ2.chi4 (GwQ6.Qpop D) =
      (GwQ1.popPower n D (GwQ1.maxTest n t)).toReal := by
  rw [integral_indicator_one (GwQ1.measurableSet_maxTest n t), measureReal_def,
    if_altLaw_apply n D (GwQ1.measurableSet_maxTest n t)]

/-- **The max test of `GwQ5` in GwQ2's model**: size `≤ 0.01`, population power `≥ 0.9` at `D = 145.26`. -/
theorem if_maxTest_certified :
    ∫ x, (GwQ1.maxTest nCells GwQ1.tThr).indicator (1 : (Fin nCells → ℝ) → ℝ) x
        ∂GwQ2.nullLaw nCells GwQ2.chi4 ≤ 1 / 100 ∧
      9 / 10 ≤ ∫ x, (GwQ1.maxTest nCells GwQ1.tThr).indicator (1 : (Fin nCells → ℝ) → ℝ) x
        ∂GwQ2.altLaw nCells GwQ2.chi4 (GwQ6.Qpop (7263 / 50)) := by
  have hA := GwQ1.measurableSet_maxTest nCells GwQ1.tThr
  rw [integral_indicator_one hA, integral_indicator_one hA, measureReal_def, measureReal_def,
    ← if_nullLaw_eq nCells, if_altLaw_apply nCells (7263 / 50) hA]
  obtain ⟨h1, h2⟩ := GwQ5.q1_certified_kernel
  have := GwQ6.altLaw_isProb (n := nCells) (by norm_num) (7263 / 50)
  have hfin : GwQ1.popPower nCells (7263 / 50) (GwQ1.maxTest nCells GwQ1.tThr) ≠ ⊤ := by
    rw [← if_altLaw_apply nCells (7263 / 50) hA]
    exact measure_ne_top _ _
  exact ⟨ENNReal.toReal_le_of_le_ofReal (by norm_num) h1,
    (ENNReal.ofReal_le_iff_le_toReal hfin).1 h2⟩

end GwPaper.Ik
