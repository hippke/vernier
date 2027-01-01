-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgConvDomN
import GwPaper.TgSumLaw
import GwPaper.TgMonoExp

/-!
# Tg: R8 Lemma S7 -- the sum of independent captures dominates the convolution of the level laws

Sub-part Tg (group Ct), package `TgLevelDom`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 (iii).

## Statement
Independent measurable `W_s` (`s : Fin M`) whose upper tails dominate those of probability measures `ν_s`
(`ν_s(Set.Ici r) ≤ P(r ≤ W_s)`, `ν_s(Set.Ioi r) ≤ P(r < W_s)`): for every monotone `g`,
`∫⁻ g d(convN [ν_s]) ≤ E[g(Σ_s W_s)]`.

## Proof plan
`tg_sum_law` rewrites `E[g(ΣW)] = ∫⁻ g d(P.map ΣW)` (`lintegral_map`, `Finset.measurable_sum`, `hg.measurable`);
`tg_convN_dom` with `l1 = ofFn (P.map W_s)`, `l2 = ofFn ν` (`List.forall₂_iff_get`/`List.Forall₂` of `ofFn`:
`List.forall₂_ofFn`-type lemma, or induction on `M`), the tails of `P.map W_s` by `Measure.map_apply`;
`tg_convN_prob`; `tg_mono_exp`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

open ProbabilityTheory


theorem tg_level_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (W : Fin M → Ω → ℝ) (hW : ∀ s, Measurable (W s)) (hind : iIndepFun W P)
    (ν : Fin M → Measure ℝ) (hν : ∀ s, IsProbabilityMeasure (ν s))
    (hci : ∀ s r, ν s (Set.Ici r) ≤ P {ω | r ≤ W s ω}) (hoi : ∀ s r, ν s (Set.Ioi r) ≤ P {ω | r < W s ω})
    (g : ℝ → ℝ≥0∞) (hg : Monotone g) :
    ∫⁻ x, g x ∂(convN (List.ofFn ν)) ≤ ∫⁻ ω, g (∑ s, W s ω) ∂P := by
  have hmap : P.map (fun ω => ∑ s, W s ω) = convN (List.ofFn fun s => P.map (W s)) :=
    tg_sum_law P W hW hind
  have hR : List.Forall₂ (fun μ ν => IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ r, ν (Set.Ici r) ≤ μ (Set.Ici r)) ∧ (∀ r, ν (Set.Ioi r) ≤ μ (Set.Ioi r)))
      (List.ofFn fun s => P.map (W s)) (List.ofFn ν) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    refine ⟨inferInstance, hν _, fun r => ?_, fun r => ?_⟩
    · rw [Measure.map_apply (hW _) measurableSet_Ici]
      exact hci _ r
    · rw [Measure.map_apply (hW _) measurableSet_Ioi]
      exact hoi _ r
  have hp1 : ∀ μ ∈ List.ofFn (fun s => P.map (W s)), IsProbabilityMeasure μ := by
    intro μ hμ
    rw [List.mem_ofFn] at hμ
    obtain ⟨s, rfl⟩ := hμ
    exact inferInstance
  have hp2 : ∀ μ ∈ List.ofFn ν, IsProbabilityMeasure μ := by
    intro μ hμ
    rw [List.mem_ofFn] at hμ
    obtain ⟨s, rfl⟩ := hμ
    exact hν s
  have := tg_convN_prob _ hp1
  have := tg_convN_prob _ hp2
  have hdc : ∀ r, convN (List.ofFn ν) (Set.Ici r) ≤ convN (List.ofFn fun s => P.map (W s)) (Set.Ici r) :=
    fun r => (tg_convN_dom _ _ hR r).1
  have hdo : ∀ r, convN (List.ofFn ν) (Set.Ioi r) ≤ convN (List.ofFn fun s => P.map (W s)) (Set.Ioi r) :=
    fun r => (tg_convN_dom _ _ hR r).2
  have hsm : Measurable (fun ω => ∑ s, W s ω) :=
    Finset.measurable_sum Finset.univ (fun s _ => hW s)
  calc ∫⁻ x, g x ∂(convN (List.ofFn ν))
      ≤ ∫⁻ x, g x ∂(convN (List.ofFn fun s => P.map (W s))) :=
        tg_mono_exp _ _ hdc hdo g hg
    _ = ∫⁻ x, g x ∂(P.map (fun ω => ∑ s, W s ω)) := by rw [hmap]
    _ = ∫⁻ ω, g (∑ s, W s ω) ∂P := lintegral_map hg.measurable hsm

end GwPaper.Ct
