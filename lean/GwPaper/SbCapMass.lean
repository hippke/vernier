-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapDeficit
import GwPaper.SbCapInteg
import GwPaper.SbRadialLaw
import GwPaper.SbCapReg

/-!
# SbCapMass: the Gaussian mass of the smoothed cap is at least `capH0 - 2ηM - (tail beyond R)`

Source: the design notes of part Sb step 4 (mass `→ capH0` as `η → 0`, `R → ∞`).

## Proof plan
* `sbCap_tail`: with `f y := capProf λ t s y * rho4 y`, integrable on `Ioi 0` (`sbCapH0_integrable`).
  `intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id` gives `∫_0^R f → ∫_{Ioi 0} f`; for `R ≥ 0`,
  `∫_{Ioi R} f = ∫_{Ioi 0} f - ∫_0^R f` (`intervalIntegral.integral_of_le`, `Set.Ioc_union_Ioi_eq_Ioi`,
  `setIntegral_union` (disjoint `Ioc 0 R`, `Ioi R`), `hint.mono_set`). `Metric.tendsto_atTop`/
  `Filter.Tendsto.eventually` (`eventually_atTop`) with `ε`, then take `R := max R₀ (t + 1)`.
  (Alternative: `MeasureTheory.tendsto_setIntegral_of_antitone` on `Ioi n`, `⋂ Ioi n = ∅`.)
* `sbCap_mass`: `∫ sbCapFun dμn 4 = ∫_{Ioi 0} sbCapH · rho4` (`sbCapFun_eq`, `sbIntegral_radial` with
  measurability from `sbCapH_hasDerivAt`-continuity). Pointwise on `Ioi 0`:
  `capProf · rho4 ≤ sbCapH · rho4 + 2ηM · rho4 + (Ioi R).indicator (capProf · rho4)`
  (for `y ≤ R`: `sbCap_deficit`; for `y > R`: `sbCapH ≥ 0` (`sbCapH_ge`) and `2ηM rho4 ≥ 0`); integrate
  (`setIntegral_mono_on`, integrability of every term: `sbCapH0_integrable`; `sbCapH · rho4` bounded by
  `sbCapH (R+1) · rho4` (`sbCapH_le_far`, `Integrable.mono'`); `sbRho4_integrableOn.const_mul`;
  `(sbCapH0_integrable ..).indicator measurableSet_Ioi`), split with `integral_add`, use
  `integral_indicator measurableSet_Ioi` + `Measure.restrict_restrict` (`Ioi R ∩ Ioi 0 = Ioi R`, `R > 0`),
  `integral_mul_left`, `sbRho4_integral`; `linarith`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCap_tail {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, t + 1 ≤ R ∧ ∫ y in Set.Ioi R, capProf lam t s y * rho4 y ≤ ε := by
  have hint := sbCapH0_integrable hlam ht hs
  have hT : Filter.Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, capProf lam t s y * rho4 y)
      Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ), capProf lam t s y * rho4 y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hT ε hε)
  refine ⟨max R0 (t + 1), le_max_right _ _, ?_⟩
  have hR : (0 : ℝ) ≤ max R0 (t + 1) := by
    have := le_max_right R0 (t + 1); linarith
  have hsplit : ∫ y in Set.Ioi (0 : ℝ), capProf lam t s y * rho4 y =
      (∫ y in (0 : ℝ)..max R0 (t + 1), capProf lam t s y * rho4 y) +
        ∫ y in Set.Ioi (max R0 (t + 1)), capProf lam t s y * rho4 y := by
    rw [intervalIntegral.integral_of_le hR,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hR)),
      Set.Ioc_union_Ioi_eq_Ioi hR]
  have h := hR0 (max R0 (t + 1)) (le_max_left _ _)
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1, h.2]

theorem sbCap_mass {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hηt : η ≤ t / 2) (hR : t + η ≤ R) :
    capH0 lam t s - 2 * η * sbCapM lam t s - ∫ y in Set.Ioi R, capProf lam t s y * rho4 y ≤
      ∫ z, sbCapFun lam t s η R z ∂(GWCeiling.Q10.μn 4) := by
  have htR : t ≤ R := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hM := sbCapM_nonneg hlam ht hs
  have hHc : Continuous (sbCapH lam t s η R) :=
    continuous_iff_continuousAt.2 fun y => (sbCapH_hasDerivAt lam s η R ht y).continuousAt
  have hrad : ∫ z, sbCapFun lam t s η R z ∂(GWCeiling.Q10.μn 4) =
      ∫ y in Set.Ioi (0 : ℝ), sbCapH lam t s η R y * rho4 y := by
    rw [sbCapFun_eq]
    exact sbIntegral_radial (sbCapH lam t s η R) hHc.measurable
  rw [hrad]
  have hg := sbCapH0_integrable hlam ht hs
  have hrho : Measurable rho4 := by unfold rho4; fun_prop
  have hA : IntegrableOn (fun y => sbCapH lam t s η R y * rho4 y) (Set.Ioi 0) := by
    refine Integrable.mono' (sbRho4_integrableOn.const_mul (sbCapH lam t s η R (R + 1)))
      ((hHc.measurable.mul hrho).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    have hy' : (0 : ℝ) ≤ y := le_of_lt hy
    have h0 : 0 ≤ rho4 y := sbRho4_nonneg hy'
    have h1 := sbCapH_ge (η := η) (R := R) hlam ht hs hy'
    have h2 := sbCapH_le_far hlam ht hs hη htR hy'
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((Real.exp_pos _).le.trans h1) h0)]
    exact mul_le_mul_of_nonneg_right h2 h0
  have hB : IntegrableOn (fun y => (2 * η * sbCapM lam t s) * rho4 y) (Set.Ioi 0) :=
    sbRho4_integrableOn.const_mul _
  have hC : IntegrableOn
      ((Set.Ioi R).indicator (fun y => capProf lam t s y * rho4 y)) (Set.Ioi 0) :=
    hg.indicator measurableSet_Ioi
  have hmono : ∫ y in Set.Ioi (0 : ℝ), capProf lam t s y * rho4 y ≤
      ∫ y in Set.Ioi (0 : ℝ), (sbCapH lam t s η R y * rho4 y + (2 * η * sbCapM lam t s) * rho4 y
        + (Set.Ioi R).indicator (fun y => capProf lam t s y * rho4 y) y) := by
    refine setIntegral_mono_on hg ((hA.add hB).add hC) measurableSet_Ioi (fun y hy => ?_)
    have hy' : (0 : ℝ) < y := hy
    have h0 : 0 ≤ rho4 y := sbRho4_nonneg hy'.le
    by_cases hyR : y ≤ R
    · rw [Set.indicator_of_notMem (by simpa using hyR), add_zero]
      have := sbCap_deficit hlam ht hs hη hηt hR hy'.le hyR
      nlinarith [mul_le_mul_of_nonneg_right this h0]
    · rw [Set.indicator_of_mem (by simpa using (not_le.1 hyR))]
      have h1 := sbCapH_ge (η := η) (R := R) hlam ht hs hy'.le
      have h2 : 0 ≤ sbCapH lam t s η R y * rho4 y :=
        mul_nonneg ((Real.exp_pos _).le.trans h1) h0
      have h3 : 0 ≤ (2 * η * sbCapM lam t s) * rho4 y := by positivity
      linarith
  have e1 : ∫ y in Set.Ioi (0 : ℝ), (sbCapH lam t s η R y * rho4 y +
      (2 * η * sbCapM lam t s) * rho4 y +
      (Set.Ioi R).indicator (fun y => capProf lam t s y * rho4 y) y) =
      (∫ y in Set.Ioi (0 : ℝ), sbCapH lam t s η R y * rho4 y) +
      (∫ y in Set.Ioi (0 : ℝ), (2 * η * sbCapM lam t s) * rho4 y) +
      ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi R).indicator (fun y => capProf lam t s y * rho4 y) y := by
    rw [← integral_add hA hB]
    exact integral_add (hA.add hB) hC
  have e2 : ∫ y in Set.Ioi (0 : ℝ), (2 * η * sbCapM lam t s) * rho4 y = 2 * η * sbCapM lam t s := by
    rw [integral_const_mul, sbRho4_integral, mul_one]
  have e3 : ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi R).indicator (fun y => capProf lam t s y * rho4 y) y =
      ∫ y in Set.Ioi R, capProf lam t s y * rho4 y := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hR0)]
  rw [e1, e2, e3] at hmono
  unfold capH0
  linarith

end GwPaper.Sg
