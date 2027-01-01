-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgConvDom

/-!
# Tg: tail dominance of finite convolutions

Sub-part Tg (group Ct), package `TgConvDomN`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 (iii).

## Statement
`convN` of probability measures is a probability measure; if two lists are related elementwise by upper-tail
dominance (both `Ici` and `Ioi`), so are their `convN`.

## Proof plan
Induction on `List.Forall₂` (`List.Forall₂.rec`): `convN (μ :: l) = conv μ (convN l)`; step
`conv ν (convN l₂) ≤ conv μ (convN l₂) ≤ conv μ (convN l₁)` by `tg_conv_dom` and `tg_conv_dom_right`
(probability of `convN` by `tg_convN_prob`: `Measure.conv` of probability measures is probability:
`Measure.map` of a probability measure, `isProbabilityMeasure_map`, `Measure.prod.instIsProbabilityMeasure`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_convN_prob (l : List (Measure ℝ)) (hl : ∀ μ ∈ l, IsProbabilityMeasure μ) :
    IsProbabilityMeasure (convN l) := by
  induction l with
  | nil => simp only [convN]; infer_instance
  | cons μ l ih =>
    have : IsProbabilityMeasure μ := hl μ (by simp)
    have : IsProbabilityMeasure (convN l) := ih (fun ν hν => hl ν (by simp [hν]))
    simp only [convN, Measure.conv]
    infer_instance

private lemma tgcdn_probs {R : Measure ℝ → Measure ℝ → Prop} {l1 l2 : List (Measure ℝ)}
    (h : List.Forall₂ (fun μ ν => IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ R μ ν) l1 l2) :
    (∀ μ ∈ l1, IsProbabilityMeasure μ) ∧ (∀ ν ∈ l2, IsProbabilityMeasure ν) := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    refine ⟨fun μ hμ => ?_, fun ν hν => ?_⟩
    · rcases List.mem_cons.1 hμ with rfl | hμ
      · exact hab.1
      · exact ih.1 μ hμ
    · rcases List.mem_cons.1 hν with rfl | hν
      · exact hab.2.1
      · exact ih.2 ν hν

theorem tg_convN_dom (l1 l2 : List (Measure ℝ))
    (h : List.Forall₂ (fun μ ν => IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ r, ν (Set.Ici r) ≤ μ (Set.Ici r)) ∧ (∀ r, ν (Set.Ioi r) ≤ μ (Set.Ioi r))) l1 l2) (r : ℝ) :
    convN l2 (Set.Ici r) ≤ convN l1 (Set.Ici r) ∧ convN l2 (Set.Ioi r) ≤ convN l1 (Set.Ioi r) := by
  revert r
  induction h with
  | nil => exact fun r => ⟨le_rfl, le_rfl⟩
  | @cons μ ν a b hab hrest ih =>
    intro r
    obtain ⟨hμ, hν, hI, hO⟩ := hab
    obtain ⟨ha, hb⟩ := tgcdn_probs hrest
    have := hμ
    have := hν
    have : IsProbabilityMeasure (convN a) := tg_convN_prob a ha
    have : IsProbabilityMeasure (convN b) := tg_convN_prob b hb
    have hIc : ∀ s, convN b (Set.Ici s) ≤ convN a (Set.Ici s) := fun s => (ih s).1
    have hIo : ∀ s, convN b (Set.Ioi s) ≤ convN a (Set.Ioi s) := fun s => (ih s).2
    refine ⟨?_, ?_⟩
    · exact le_trans (tg_conv_dom μ ν (convN b) hI r) (tg_conv_dom_right (convN a) (convN b) μ hIc r)
    · exact le_trans (tg_conv_dom_Ioi μ ν (convN b) hO r).1 (tg_conv_dom_Ioi (convN a) (convN b) μ hIo r).2

end GwPaper.Ct
