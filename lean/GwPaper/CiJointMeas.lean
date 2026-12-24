-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiKbox
import GwPaper.CiAmp
import GwPaper.CiGam

/-!
# CiJointMeas: joint measurability of the planted 2F value at the signal template (package of part Ci)

The population draws `q = (c, θ₀, z, ω) : ℝ × Θ × V4 × Ω` (orientation, signal template, Gaussian direction, noise).
The detection event at the signal template is
`Ev D x = {q | θ₀ ∈ K ∧ x ≤ 2F(θ₀) = |X_{θ₀}(ω) + ampOf D c z|²}`.
It involves the field on the diagonal `θ = θ₀`, so its measurability needs joint measurability of `(θ, ω) ↦ X θ ω`
(Carathéodory: continuous in `θ`, measurable in `ω`).

Statements:
* `ci_field_measurable_uncurry`: `(θ, ω) ↦ X θ ω` is measurable.
* `ci_twoF_continuous`: `twoF` is continuous.
* `ci_ampOf_measurable`: `(c, z) ↦ ampOf D c z` is measurable.
* `ci_event_measurable`: `Ev D x` is a measurable set of `ℝ × Θ × V4 × Ω`.
* `ci_obs1_measurable`: the population observation map `q ↦ obs1 X θ₀ (ampOf D c z) ω` (whose image law is `popLaw`)
  is measurable into `Obs` with the product σ-algebra.
* `ci_obs0_measurable`: `obs0 X` is measurable.
NOTE: in current Mathlib `Measure.map f μ` of a NON-a.e.-measurable `f` is a Dirac mass
(`Measure.map_of_not_aemeasurable_of_ne_zero`), not `0`; so `ca_popLaw_isProb` does NOT imply measurability, and these
two lemmas are needed for `integral_map`.

## Proof plan
* `ci_field_measurable_uncurry`: `measurable_uncurry_of_continuous_of_measurable` (Mathlib,
  `MeasureTheory/Function/StronglyMeasurable/Basic.lean`) with `ι = Θ`, `β = V4`,
  `hu_cont ω := (hX.smooth ω).continuous`, `h θ := hX.meas θ`.
* `ci_twoF_continuous`: `continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2`.
* `ci_ampOf_measurable`: `ampOf D c z = sqrt (lamOf D c) • ((sqrt (twoF z))⁻¹ • z)`; `lamOf D c` is a polynomial in
  `c` (`unfold GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient; fun_prop` / `Continuous.measurable`), `Real.continuous_sqrt`,
  `Measurable.inv` (`measurable_inv` on `ℝ`), `Measurable.smul`; compose with `measurable_fst`, `measurable_snd`.
* `ci_event_measurable`: `Ev = {q | q.2.1 ∈ K} ∩ {q | x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)}`;
  first: `ci_kbox_measurable.preimage (measurable_fst.comp measurable_snd)`; second: `measurableSet_le measurable_const`
  with `ci_twoF_continuous.measurable.comp (Measurable.add h1 h2)`, where
  `h1 := (ci_field_measurable_uncurry hX).comp ((measurable_fst.comp measurable_snd).prodMk
  (measurable_snd.comp (measurable_snd.comp measurable_snd)))` and
  `h2 := (ci_ampOf_measurable D).comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))`.
* `ci_obs1_measurable`: `measurable_pi_iff.2 fun θ => _`; coordinate `θ` is
  `K.indicator (fun θ => twoF (X θ ω + sigMean θ₀ A θ)) θ`: `by_cases hθ : θ ∈ Kbox` and `Set.indicator_of_mem` /
  `Set.indicator_of_notMem` (constant `0`); in the first case `ci_twoF_continuous.measurable.comp (h1.add h2)` with
  `h1 := (hX.meas θ).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))` and
  `h2 := (ci_sigMean_continuous_joint θ).measurable.comp ((measurable_fst.comp measurable_snd).prodMk
  ((ci_ampOf_measurable D).comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))))`.
* `ci_obs0_measurable`: `measurable_pi_iff.2`, coordinatewise `ci_twoF_continuous.measurable.comp (hX.meas θ)` or `0`.
50-100 lines.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_field_measurable_uncurry (hX : IsMIQField P X) :
    Measurable (fun p : Θ × Ω => X p.1 p.2) := by
  exact measurable_uncurry_of_continuous_of_measurable (fun ω => (hX.smooth ω).continuous) hX.meas

theorem ci_twoF_continuous : Continuous twoF := by
  unfold twoF
  fun_prop

/-- Composition with `twoF` (kept as a separate lemma so that no unification unfolds `twoF`). -/
private lemma ci_twoF_comp {α : Type*} [MeasurableSpace α] {g : α → V4} (hg : Measurable g) :
    Measurable (fun a => twoF (g a)) := by
  have h : Measurable (twoF ∘ g) := ci_twoF_continuous.measurable.comp hg
  exact h

theorem ci_ampOf_measurable (D : ℝ) : Measurable (fun p : ℝ × V4 => ampOf D p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × V4 => Real.sqrt (GwQ1.lamOf D p.1)) := by
    apply Real.continuous_sqrt.measurable.comp
    unfold GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient
    fun_prop
  have h2 : Measurable (fun p : ℝ × V4 => (Real.sqrt (twoF p.2))⁻¹ • p.2) :=
    Measurable.smul
      (measurable_inv.comp (Real.continuous_sqrt.measurable.comp
        (ci_twoF_continuous.measurable.comp measurable_snd)))
      measurable_snd
  unfold ampOf unitDir
  exact h1.smul h2

theorem ci_event_measurable (hX : IsMIQField P X) (D x : ℝ) :
    MeasurableSet {q : ℝ × Θ × V4 × Ω |
      q.2.1 ∈ Kbox ∧ x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)} := by
  have m1 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.1) := measurable_fst.comp measurable_snd
  have m2 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have m3 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.1) := measurable_fst
  have m4 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mp1 : Measurable (fun q : ℝ × Θ × V4 × Ω => (q.2.1, q.2.2.2)) := m1.prodMk m2
  have mp2 : Measurable (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1)) := m3.prodMk m4
  have hA : MeasurableSet {q : ℝ × Θ × V4 × Ω | q.2.1 ∈ Kbox} :=
    ci_kbox_measurable.preimage m1
  have hX1 : Measurable (fun q : ℝ × Θ × V4 × Ω => X q.2.1 q.2.2.2) :=
    (ci_field_measurable_uncurry hX).comp mp1
  have ha : Measurable (fun q : ℝ × Θ × V4 × Ω => ampOf D q.1 q.2.2.1) := by
    have h : Measurable ((fun p : ℝ × V4 => ampOf D p.1 p.2) ∘
        (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1))) :=
      (ci_ampOf_measurable D).comp mp2
    exact h
  have hsum : Measurable (fun q : ℝ × Θ × V4 × Ω => X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1) :=
    hX1.add ha
  have hB : MeasurableSet {q : ℝ × Θ × V4 × Ω |
      x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)} :=
    measurableSet_le measurable_const (ci_twoF_comp hsum)
  rw [Set.ofPred_and]
  exact hA.inter hB

theorem ci_obs1_measurable (hX : IsMIQField P X) (D : ℝ) :
    Measurable (fun q : ℝ × Θ × V4 × Ω => obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2) := by
  refine measurable_pi_iff.2 fun θ => ?_
  by_cases hθ : θ ∈ Kbox
  · simp only [obs1, Set.indicator_of_mem hθ]
    have m1 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.1) := measurable_fst.comp measurable_snd
    have m2 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have m3 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.1) := measurable_fst
    have m4 : Measurable (fun q : ℝ × Θ × V4 × Ω => q.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have mp2 : Measurable (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1)) := m3.prodMk m4
    have ha : Measurable (fun q : ℝ × Θ × V4 × Ω => ampOf D q.1 q.2.2.1) := by
      have h : Measurable ((fun p : ℝ × V4 => ampOf D p.1 p.2) ∘
          (fun q : ℝ × Θ × V4 × Ω => (q.1, q.2.2.1))) :=
        (ci_ampOf_measurable D).comp mp2
      exact h
    have mp3 : Measurable (fun q : ℝ × Θ × V4 × Ω => (q.2.1, ampOf D q.1 q.2.2.1)) :=
      m1.prodMk ha
    have hX1 : Measurable (fun q : ℝ × Θ × V4 × Ω => X θ q.2.2.2) := (hX.meas θ).comp m2
    have hs : Measurable (fun q : ℝ × Θ × V4 × Ω => sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) := by
      have hm : Measurable (fun p : Θ × V4 => sigMean p.1 p.2 θ) :=
        (ci_sigMean_continuous_joint θ).measurable
      have h : Measurable ((fun p : Θ × V4 => sigMean p.1 p.2 θ) ∘
          (fun q : ℝ × Θ × V4 × Ω => (q.2.1, ampOf D q.1 q.2.2.1))) :=
        hm.comp mp3
      exact h
    exact ci_twoF_comp (hX1.add hs)
  · simp only [obs1, Set.indicator_of_notMem hθ]
    exact measurable_const

theorem ci_obs0_measurable (hX : IsMIQField P X) : Measurable (obs0 X) := by
  refine measurable_pi_iff.2 fun θ => ?_
  by_cases hθ : θ ∈ Kbox
  · simp only [obs0, Set.indicator_of_mem hθ]
    exact ci_twoF_comp (hX.meas θ)
  · simp only [obs0, Set.indicator_of_notMem hθ]
    exact measurable_const

end GwPaper.Cr
