-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CbUpper
import GwPaper.CbAntitone

/-!
# Cb: capped second-moment bound on the correlated field and monotonicity in D (frozen interface)

Source: the U5 correlated-field notes, Lemmas I1-I5, U9 Sect. 1.1-1.2.
The proofs import `GwPaper.CaMain` (likelihood ratio), `GwPaper.CcMain` (pair covariance),
`GWCeiling.TruncatedSecondMoment` (`integral_test_le_truncated_cov`, L-A).
Sub-design: the two statements are closed by `exact` from the assembly packages
`GwPaper.CbUpper` (`cbUpper_main`) and `GwPaper.CbAntitone` (`cbAntitone_main`); package list and plans in
the design notes of part Cb.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- Capped (indicator-truncated) second-moment bound with explicit truncation weights and overlap-moment bounds:
every test of size `≤ 0.01` has population power `≤ capBound 0.01 (E₀ h) (varBound h M1 μ̂)` at depth `D`. -/
theorem cb_upper_of_bounds (hX : IsMIQField P X) {D : ℝ} (hD : 0 < D)
    {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ} (hw0 : ∀ j, 0 ≤ what j) (hw : ∀ j < J, what j ≤ popWeight D j)
    {M1 : ℕ} {μhat : ℕ → ℝ} (hμ : ∀ m ∈ Finset.Icc 1 (M1 + 1), ovMom m ≤ μhat m)
    (hμmono : ∀ m ∈ Finset.Icc 1 M1, μhat (M1 + 1) ≤ μhat m)
    {ψ : Obs → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) (hsize : size P X ψ ≤ 1 / 100) :
    power P X D ψ ≤ capBound (1 / 100) (radMean (htr ystar what J)) (varBound (htr ystar what J) M1 μhat) := by
  exact cbUpper_main hX hD hw0 hw hμ hμmono hψ hsize

/-- Garbling: the best power is non-increasing in the depth. For every test at depth `D'` there is a test at the
smaller depth `D` with no larger size and no smaller power (independent copy of the field + sufficiency of the
2F field for the isotropic population mixture). -/
theorem cb_power_antitone (hX : IsMIQField P X) {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    {ψ : Obs → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) :
    ∃ ψ' : Obs → ℝ, TauCeti.IsStatisticalTest ψ' ∧ size P X ψ' ≤ size P X ψ ∧
      power P X D' ψ ≤ power P X D ψ' := by
  exact cbAntitone_main hX hD hDD hψ

end GwPaper.Cr
