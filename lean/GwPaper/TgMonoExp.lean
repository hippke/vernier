-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: tail dominance gives dominance of monotone expectations

Sub-part Tg (group Ct), package `TgMonoExp`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 ("Since Q_{4M}(t; .) is nondecreasing ... P(S(rule) >= t | w, v) >= sum_T pmf(T) Q_{4M}(t; lambda_h(c) T/Lv)").

## Statement
For probability measures with `ν(Ici r) ≤ μ(Ici r)` and `ν(Ioi r) ≤ μ(Ioi r)` for all `r`, and `g : ℝ → ℝ≥0∞`
monotone: `∫⁻ g dν ≤ ∫⁻ g dμ`.

## Proof plan
Layer cake `MeasureTheory.lintegral_eq_lintegral_meas_lt`-free route for `ℝ≥0∞`: `lintegral_eq_tsum`-free;
use `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`-free: simplest is
`∫⁻ g dμ = ∫⁻ t in Ioi 0, μ {x | t < g x}` (`MeasureTheory.lintegral_eq_lintegral_meas_lt` for `ℝ≥0∞`:
`lintegral_eq_lintegral_meas_lt_ennreal`-type; or approximate `g` by `SimpleFunc.eapprox` whose level sets are upper
sets, `lintegral_iSup` with `SimpleFunc.monotone_eapprox`). Superlevel sets of a monotone `g` are upper sets of `ℝ`:
each is `∅`, `univ`, `Ici a` or `Ioi a` (`IsUpperSet`: take `a = sInf S`, `Real.sInf_le`, cases on `a ∈ S`); compare
`ν S ≤ μ S` in each case, then `lintegral_mono`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tgme_layer (v : ℝ≥0∞) :
    ∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < v}.indicator (fun _ => (1:ℝ≥0∞)) t = v := by
  have hms : MeasurableSet {t : ℝ | ENNReal.ofReal t < v} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator_const hms, one_mul, Measure.restrict_apply hms]
  by_cases hv : v = ⊤
  · subst hv
    have : {t : ℝ | ENNReal.ofReal t < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext t; simp
    rw [this]; simp
  · have : {t : ℝ | ENNReal.ofReal t < v} ∩ Ioi 0 = Ioo 0 v.toReal := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have := (ENNReal.ofReal_lt_iff_lt_toReal h2.le hv).1 h1
        exact this
      · rintro ⟨h2, h1⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h2.le hv).2 h1, h2⟩
    rw [this, Real.volume_Ioo]; simp [ENNReal.ofReal_toReal hv]

private lemma tgme_upper (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hci : ∀ r, ν (Ici r) ≤ μ (Ici r)) (hoi : ∀ r, ν (Ioi r) ≤ μ (Ioi r))
    (S : Set ℝ) (hS : IsUpperSet S) : ν S ≤ μ S := by
  by_cases hne : S.Nonempty
  · by_cases hb : BddBelow S
    · set a := sInf S with ha
      have h1 : Ioi a ⊆ S := by
        intro x hx
        obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
        exact hS hsx.le hs
      have h2 : S ⊆ Ici a := fun x hx => csInf_le hb hx
      by_cases haS : a ∈ S
      · have : S = Ici a := by
          apply Subset.antisymm h2
          intro x hx
          exact hS hx haS
        rw [this]; exact hci a
      · have : S = Ioi a := by
          apply Subset.antisymm _ h1
          intro x hx
          rcases (show a ≤ x from h2 hx).eq_or_lt with h | h
          · exact absurd (h ▸ hx) haS
          · exact h
        rw [this]; exact hoi a
    · have : S = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        have : ¬ ∀ s ∈ S, x ≤ s := fun h => hb ⟨x, h⟩
        push_neg at this
        obtain ⟨s, hs, hsx⟩ := this
        exact hS hsx.le hs
      rw [this]; simp
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

theorem tg_mono_exp (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hci : ∀ r, ν (Ici r) ≤ μ (Ici r)) (hoi : ∀ r, ν (Ioi r) ≤ μ (Ioi r))
    (g : ℝ → ℝ≥0∞) (hg : Monotone g) : ∫⁻ x, g x ∂ν ≤ ∫⁻ x, g x ∂μ := by
  have hgm : Measurable g := hg.measurable
  have hmeas : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal p.2 < g p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hgm.comp measurable_fst)
  have key : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], ∫⁻ x, g x ∂m =
      ∫⁻ t in Ioi (0:ℝ), m {x | ENNReal.ofReal t < g x} := by
    intro m _
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ≥0∞, ∀ x t, F x t =
        {p : ℝ × ℝ | ENNReal.ofReal p.2 < g p.1}.indicator (fun _ => (1:ℝ≥0∞)) (x, t) :=
      ⟨_, fun _ _ => rfl⟩
    have h1 : ∀ x, g x = ∫⁻ t in Set.Ioi (0:ℝ), F x t := by
      intro x
      refine (tgme_layer (g x)).symm.trans ?_
      refine lintegral_congr fun t => ?_
      rw [hF]
      by_cases h : ENNReal.ofReal t < g x <;> simp [Set.indicator, h]
    have hm : Measurable (Function.uncurry F) := by
      have : Function.uncurry F = {p : ℝ × ℝ | ENNReal.ofReal p.2 < g p.1}.indicator
          (fun _ => (1:ℝ≥0∞)) := by
        funext p; simp [Function.uncurry, hF]
      rw [this]
      exact measurable_const.indicator hmeas
    have hae : AEMeasurable (Function.uncurry F) (m.prod (volume.restrict (Set.Ioi (0:ℝ)))) :=
      hm.aemeasurable
    calc ∫⁻ x, g x ∂m = ∫⁻ x, (∫⁻ t in Set.Ioi (0:ℝ), F x t) ∂m := lintegral_congr h1
      _ = ∫⁻ t in Set.Ioi (0:ℝ), (∫⁻ x, F x t ∂m) :=
          lintegral_lintegral_swap (f := F) hae
      _ = _ := by
        refine lintegral_congr fun t => ?_
        have hs : MeasurableSet {x | ENNReal.ofReal t < g x} :=
          measurableSet_lt measurable_const hgm
        have : ∀ x, F x t = {x | ENNReal.ofReal t < g x}.indicator
            (fun _ => (1:ℝ≥0∞)) x := by
          intro x; rw [hF]; by_cases h : ENNReal.ofReal t < g x <;> simp [Set.indicator, h]
        simp_rw [this]
        rw [lintegral_indicator_const hs, one_mul]
  rw [key ν, key μ]
  refine lintegral_mono fun t => tgme_upper μ ν hci hoi _ ?_
  intro x y hxy hx
  exact lt_of_lt_of_le hx (hg hxy)

end GwPaper.Ct
