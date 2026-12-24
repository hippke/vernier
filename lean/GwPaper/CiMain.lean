-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CbMain
import GwPaper.CcMain
import GwPaper.CdMain
import GwPaper.CfMain
import GwPaper.CgMain
import GwPaper.ChMain
import GwPaper.CiBasic
import GwPaper.CiSize
import GwPaper.CkPopFubini
import GwPaper.CkPopSum

/-!
# Ci: power of the continuum-supremum test and the headline theorems of group Cr (frozen)

Paper: Sect. 4.1, Table 1.
Lean numbers: reachable `D90 ≥ 140` (zero-mismatch power, Kac-Rice size; stretch `141` with the
local maximisation gain, U6 R'1 / U7 P1-P3), impossible `D90 < 143` (arb values of the notes: 141.71 / 142.37).

## Proof plans (the statements below are frozen)
* `ci_power_basic := ci_basic hX hD0 hD` (`CiBasic`).
* `ci_power_gain` (revised 2026-12-23, designed by part Ck; the design notes of part Ck, error 2):
  `le_trans (ck_pop_final hD0 hD) (ck_pop_lower hX D)` (imports `CkPopFubini`, `CkPopSum`; neither imports `CiMain`).
* `ceiling_size`: `rw [ci_size_eq hX]`; `ENNReal.toReal_le_of_le_ofReal (by norm_num)` applied to
  `(cg_kac_rice hX (u := xThr) (by unfold xThr; norm_num)).trans (ch_rice_sum_le hX)`.
* `ceiling_reach := ⟨ci_supTest_isTest xThr, ceiling_size hX, fun D h0 h => ci_power_basic hX h0 h⟩`.
* `ceiling_upper`: `obtain ⟨ψ', hψ', hs', hp'⟩ := cb_power_antitone hX (D := 143) (D' := D) (by norm_num) hD hψ`;
  `obtain ⟨ystar, what, J, hw0, hw, hlt⟩ := cf_upper_numbers`;
  `have := cb_upper_of_bounds hX (D := 143) (by norm_num) hw0 hw (M1 := 200) (μhat := muHat)
    (fun m hm => cd_ovMom_le m hm) cf_muHat_anti hψ' (hs'.trans hsize)` (`Finset.Icc 1 (200 + 1)` is
  `Finset.Icc 1 201` by `norm_num`/`rfl`); conclude `hp'.trans_lt (this.trans_lt hlt)`.
* `ceiling_nonvacuous`: `obtain ⟨Ω, _, P, X, hX⟩ := ca_field_exists`; the three conjuncts are `hX`,
  `ci_power_basic hX (by norm_num) le_rfl`, `ceiling_upper hX le_rfl (ci_supTest_isTest _) (ceiling_size hX)`.

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- Zero-mismatch power of the supremum test: `P(sup 2F ≥ x) ≥ P(2F(θ₀) ≥ x)`, population sum at `D ≤ 140`. -/
theorem ci_power_basic (hX : IsMIQField P X) {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 140) :
    9 / 10 ≤ power P X D (supTest xThr) := by
  exact ci_basic hX hD0 hD

/-- STRETCH: with the local three-parameter maximisation gain (conditioning on value and gradient at `θ₀`). -/
theorem ci_power_gain (hX : IsMIQField P X) {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 141) :
    9 / 10 ≤ power P X D (supTest xThr) := by
  exact le_trans (ck_pop_final hD0 hD) (ck_pop_lower hX D)

/-- Size of the supremum test (Cg + Ch). -/
theorem ceiling_size (hX : IsMIQField P X) : size P X (supTest xThr) ≤ 1 / 100 := by
  rw [ci_size_eq hX]
  have h : P {ω | ENNReal.ofReal xThr ≤ supStat (obs0 X ω)} ≤ ENNReal.ofReal (1 / 100) :=
    (cg_kac_rice hX (u := xThr) (by unfold xThr; norm_num)).trans (ch_rice_sum_le hX)
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h

/-- HEADLINE (achievable): thresholding the continuum supremum of 2F at 130.73 is a test of size `≤ 0.01` with
population power `≥ 0.9` at every depth `D ≤ 140`. -/
theorem ceiling_reach (hX : IsMIQField P X) :
    TauCeti.IsStatisticalTest (supTest xThr) ∧ size P X (supTest xThr) ≤ 1 / 100 ∧
      ∀ D, 0 < D → D ≤ 140 → 9 / 10 ≤ power P X D (supTest xThr) := by
  exact ⟨ci_supTest_isTest xThr, ceiling_size hX, fun D h0 h => ci_power_basic hX h0 h⟩

/-- HEADLINE (impossible): at every depth `D ≥ 143` no test of size `≤ 0.01` reaches population power `0.9`. -/
theorem ceiling_upper (hX : IsMIQField P X) {D : ℝ} (hD : 143 ≤ D) {ψ : Obs → ℝ}
    (hψ : TauCeti.IsStatisticalTest ψ) (hsize : size P X ψ ≤ 1 / 100) :
    power P X D ψ < 9 / 10 := by
  obtain ⟨ψ', hψ', hs', hp'⟩ := cb_power_antitone hX (D := 143) (D' := D) (by norm_num) hD hψ
  obtain ⟨ystar, what, J, hw0, hw, hlt⟩ := cf_upper_numbers
  have hb := cb_upper_of_bounds hX (D := 143) (ystar := ystar) (what := what) (J := J) (by norm_num) hw0 hw
    (M1 := 200) (μhat := muHat)
    (fun m hm => cd_ovMom_le m hm) cf_muHat_anti hψ' (hs'.trans hsize)
  exact hp'.trans_lt (hb.trans_lt hlt)

/-- Non-vacuity: the model exists, and on it the two headlines are both non-trivial (the supremum test has
power `≥ 0.9` at 140 and `< 0.9` at 143). -/
theorem ceiling_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Θ → Ω → V4), IsMIQField P X ∧
      9 / 10 ≤ power P X 140 (supTest xThr) ∧ power P X 143 (supTest xThr) < 9 / 10 := by
  obtain ⟨Ω, inst, P, X, hX⟩ := ca_field_exists
  exact ⟨Ω, inst, P, X, hX, ci_power_basic hX (by norm_num) le_rfl,
    ceiling_upper hX (D := 143) le_rfl (ci_supTest_isTest xThr) (ceiling_size hX)⟩

end GwPaper.Cr
