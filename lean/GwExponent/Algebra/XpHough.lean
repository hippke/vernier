-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSegTIL
import GwExponent.Algebra.XpSegSearch

/-!
# Part Xp: the Hough number-count test as a special case (package `XpHough`)

Source: brief Xp ("This part must cover a Hough number-count test 1{#{q : power_q ≥ η_q} ≥ k} as a special case"),
`TREESHARED.md` sect. 4 (Hough = thresholded segment powers).

* `xp_measurableSet_houghSet`: the Hough region `{r | k0 ≤ #{q | η q ≤ r q}}` is measurable.
  Plan: `#{q | η q ≤ r q} = ∑_q (if η q ≤ r q then 1 else 0)` (`Finset.card_filter`), a measurable `ℕ`-valued
  function (`Finset.measurable_sum`, `Measurable.ite` with `measurableSet_le measurable_const (measurable_pi_apply q)`,
  `measurable_const`); the region is its preimage of `Set.Ici k0` (`measurableSet_Ici`, or
  `MeasurableSet.of_discrete`).
* `xp_hough_til`: Lemma TIL for the Hough test: `xp_seg_til` with `B = xpHoughSet η k0` (unfold `xpSegPow`,
  `xpHoughSet`; the two sets agree by `Set.ext`/`rfl`).
* `xp_houghSegTest_exists`: there is an `XpSegTest` whose pass event is the Hough event
  (`⟨Q, V, horth, xpHoughSet η k0, xp_measurableSet_houghSet η k0⟩`, `rfl`).
* `xp_hough_search`: `xp_search_segments` for a bank of Hough tests (the hypothesis `hHough` only records that the
  regions are Hough regions; it is not needed by the proof: `exact xp_search_segments …`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem xp_measurableSet_houghSet {Q : ℕ} (η : Fin Q → ℝ) (k0 : ℕ) :
    MeasurableSet (xpHoughSet η k0) := by
  have hcard : Measurable fun r : Fin Q → ℝ => (Finset.univ.filter fun q => η q ≤ r q).card := by
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun q _ => ?_
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply q))
      measurable_const measurable_const
  unfold xpHoughSet
  exact hcard (MeasurableSet.of_discrete (s := Set.Ici k0))

theorem xp_hough_til {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (η : Fin Q → ℝ) (k0 : ℕ) (s : Sp d)
    {lam : ℝ} (hlam : 1 < lam)
    (hE : ∀ q, lam * ‖(V q).starProjection s‖ ^ 2 < Module.finrank ℝ (V q)) :
    (γ d).real {x | k0 ≤ (Finset.univ.filter fun q => η q ≤ ‖(V q).starProjection (x + s)‖ ^ 2).card} ≤
      ((γ d).real {x | k0 ≤ (Finset.univ.filter fun q => η q ≤ ‖(V q).starProjection x‖ ^ 2).card}) ^
          (1 - 1 / lam) *
        Real.exp (lam * ∑ q, (‖(V q).starProjection s‖ ^ 2) ^ 2 /
          (4 * Module.finrank ℝ (V q) *
            (1 - lam * ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q)))) := by
  exact xp_seg_til V horth (xpHoughSet η k0) (xp_measurableSet_houghSet η k0) s hlam hE

theorem xp_houghSegTest_exists {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (η : Fin Q → ℝ) (k0 : ℕ) :
    ∃ T : XpSegTest d, T.Q = Q ∧
      T.passSet = {x | k0 ≤ (Finset.univ.filter fun q => η q ≤ ‖(V q).starProjection x‖ ^ 2).card} := by
  exact ⟨⟨Q, V, horth, xpHoughSet η k0, xp_measurableSet_houghSet η k0⟩, rfl, rfl⟩

theorem xp_hough_search {d : ℕ} {ι : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (S : XpSearch d ι) (bank : ι → XpSegTest d)
    (hHough : ∀ j, ∃ (η : Fin (bank j).Q → ℝ) (k0 : ℕ), (bank j).B = xpHoughSet η k0)
    (hpass : ∀ j, S.pass j = (bank j).passSet)
    (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s)
    {ε L H R F α π : ℝ} (m : ℕ) (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) (hR : 0 ≤ R)
    (hF : 0 ≤ F) (hen : ∀ l, ‖s l‖ ^ 2 ≤ H)
    (hdim : ∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R)
    (henv : ∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
      (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ m) ∂μ ≤ ENNReal.ofReal F)
    (hα0 : 0 ≤ α)
    (hα : ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α)
    (hπ : ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ) :
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * ε / 2) * α) ≤
      ENNReal.ofReal (xpMass (R * H) F ε H L m + Real.exp (3 * ε / 2 - L)) *
        ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  exact xp_search_segments S bank hpass μ s hs m hε hεL hH hR hF hen hdim henv hmom hα0 hα hπ

end GwExponent.Algebra
