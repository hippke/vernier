-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: FrequencyHough peakmap number counts are segment-power tests (package `LcHoughRegion`)

FrequencyHough (Astone et al. 2014) builds a peakmap: in every time segment `q` a time-frequency bin is a peak if its
(equalised) power is at least `η_q` and is a local maximum; the Hough statistic of a template is the (weighted) number
of peaks along its track, compared with a threshold `k0`. With the powers of the three bins `lo q`, `cen q`, `hi q`
of segment `q` on the track (orthogonal pieces `V`), the test is `xpSegPow V x ∈ lcPeakRegion cen lo hi η w k0`.
The plain Hough number count `#{q | power_q ≥ η_q} ≥ k0` is `xpHoughSet` (part Xp, `xp_houghSegTest_exists`).

Statements:
* `lc_measurableSet_peakRegion`: the peakmap region is measurable.
* `lc_peakmap_member`: for pairwise orthogonal pieces `V q` of dimension `≤ R` supported (through `U`) in sample sets
  `J q` of multiplicity `≤ m`, there is an `XpSegTest` whose pass event is the peakmap event, which is
  `XpGwAdaptedMult U _ m` and has piece dimensions `≤ R`: a member of the class of `lc_twelve_segment_powers_mult`
  (for peakmaps of one bin and its two neighbours, `m = 3`; equalisation over `m'` bins: `m = m'`).

Proof plans.
* `lc_measurableSet_peakRegion`: the map `r ↦ ∑_q w q * (if … then 1 else 0)` is measurable
  (`Finset.measurable_sum`, `Measurable.const_mul`, `Measurable.ite` with
  `measurableSet_le measurable_const (measurable_pi_apply _)` and intersections `MeasurableSet.inter`,
  `measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)`); the region is `{r | k0 ≤ f r}`
  (`measurableSet_le measurable_const hf`).
* `lc_peakmap_member`: `⟨⟨Q, V, horth, lcPeakRegion cen lo hi η w k0, lc_measurableSet_peakRegion …⟩, rfl, ⟨J, hJm,
  hJs⟩, hR⟩` (unfold `XpSegTest.passSet`, `XpGwAdaptedMult`).
-/

open MeasureTheory GwExponent GwExponent.Algebra

namespace GwPaper.Lc

theorem lc_measurableSet_peakRegion {Q N : ℕ} (cen lo hi : Fin N → Fin Q) (η w : Fin N → ℝ) (k0 : ℝ) :
    MeasurableSet (lcPeakRegion cen lo hi η w k0) := by
  unfold lcPeakRegion
  have hf : Measurable (fun r : Fin Q → ℝ =>
      ∑ q, w q * (if η q ≤ r (cen q) ∧ r (lo q) ≤ r (cen q) ∧ r (hi q) ≤ r (cen q) then (1 : ℝ) else 0)) := by
    apply Finset.measurable_sum
    intro q _
    apply Measurable.const_mul
    have hs : MeasurableSet {r : Fin Q → ℝ |
        η q ≤ r (cen q) ∧ r (lo q) ≤ r (cen q) ∧ r (hi q) ≤ r (cen q)} :=
      (measurableSet_le (f := fun _ : Fin Q → ℝ => η q) (g := fun r : Fin Q → ℝ => r (cen q))
          measurable_const (measurable_pi_apply _)).inter
        (((measurableSet_le (f := fun r : Fin Q → ℝ => r (lo q)) (g := fun r : Fin Q → ℝ => r (cen q))
            (measurable_pi_apply _) (measurable_pi_apply _))).inter
          (measurableSet_le (f := fun r : Fin Q → ℝ => r (hi q)) (g := fun r : Fin Q → ℝ => r (cen q))
            (measurable_pi_apply _) (measurable_pi_apply _)))
    exact Measurable.ite hs measurable_const measurable_const
  exact measurableSet_le measurable_const hf

theorem lc_peakmap_member {n d Q N m : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (J : Fin Q → Finset (Fin n))
    (hJm : ∀ j, (Finset.univ.filter (fun q => j ∈ J q)).card ≤ m)
    (hJs : ∀ q, ∀ v ∈ V q, ∃ z : Fin n → ℂ, v = U z ∧ ∀ j ∉ J q, z j = 0) {R : ℝ}
    (hR : ∀ q, (Module.finrank ℝ (V q) : ℝ) ≤ R)
    (cen lo hi : Fin N → Fin Q) (η w : Fin N → ℝ) (k0 : ℝ) :
    ∃ T : XpSegTest d, T.passSet = {x | xpSegPow V x ∈ lcPeakRegion cen lo hi η w k0} ∧
      XpGwAdaptedMult U T m ∧ ∀ q, (Module.finrank ℝ (T.V q) : ℝ) ≤ R := by
  refine ⟨⟨Q, V, horth, lcPeakRegion cen lo hi η w k0, lc_measurableSet_peakRegion cen lo hi η w k0⟩, rfl,
    ⟨J, hJm, hJs⟩, hR⟩

end GwPaper.Lc
