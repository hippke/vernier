-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: convolution preserves upper-tail dominance (two measures)

Sub-part Tg (group Ct), package `TgConvDom`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 (iii) ("quantile coupling coordinate by coordinate"; replaced here by a coupling-free argument).

## Statement
For probability measures on `ℝ`: if `ν(Ici r) ≤ μ(Ici r)` for every `r`, then `(ν ∗ ρ)(Ici r) ≤ (μ ∗ ρ)(Ici r)` and
`(ρ ∗ ν)(Ici r) ≤ (ρ ∗ μ)(Ici r)`; the same with `Ioi`.

## Proof plan
`Measure.conv` is `map (·.1 + ·.2) (μ.prod ρ)`: `Measure.map_apply measurable_add (measurableSet_Ici)`,
`Measure.prod_apply_symm` (or `Measure.prod_apply` after `Measure.prod_swap`) to write
`(μ ∗ ρ)(Ici r) = ∫⁻ y, μ (Ici (r - y)) ∂ρ` (preimage `{x | r - y ≤ x}`), then `lintegral_mono` with `h (r - y)`.
Right version: `Measure.conv_comm` (Mathlib `MeasureTheory.Measure.conv_comm` for commutative groups) or redo with
`Measure.prod_apply`. SFinite instances from probability.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private lemma tgcd_conv_apply (ρ ν : Measure ℝ) [SFinite ρ] [SFinite ν] {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.conv ρ ν) S = ∫⁻ x, ν ((fun y => x + y) ⁻¹' S) ∂ρ := by
  unfold Measure.conv
  rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply (by exact measurable_add hS)]
  rfl

private lemma tgcd_Ici (r x : ℝ) : (fun y => x + y) ⁻¹' (Ici r) = Ici (r - x) := by
  ext y; simp

private lemma tgcd_Ioi (r x : ℝ) : (fun y => x + y) ⁻¹' (Ioi r) = Ioi (r - x) := by
  ext y; simp [sub_lt_iff_lt_add']

private lemma tgcd_right_Ici (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h : ∀ r, ν (Ici r) ≤ μ (Ici r)) (r : ℝ) :
    (Measure.conv ρ ν) (Ici r) ≤ (Measure.conv ρ μ) (Ici r) := by
  rw [tgcd_conv_apply ρ ν measurableSet_Ici, tgcd_conv_apply ρ μ measurableSet_Ici]
  exact lintegral_mono fun x => by rw [tgcd_Ici]; exact h _

private lemma tgcd_right_Ioi (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h : ∀ r, ν (Ioi r) ≤ μ (Ioi r)) (r : ℝ) :
    (Measure.conv ρ ν) (Ioi r) ≤ (Measure.conv ρ μ) (Ioi r) := by
  rw [tgcd_conv_apply ρ ν measurableSet_Ioi, tgcd_conv_apply ρ μ measurableSet_Ioi]
  exact lintegral_mono fun x => by rw [tgcd_Ioi]; exact h _

theorem tg_conv_dom (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ r, ν (Ici r) ≤ μ (Ici r)) (r : ℝ) : (Measure.conv ν ρ) (Ici r) ≤ (Measure.conv μ ρ) (Ici r) := by
  rw [Measure.conv_comm ν ρ, Measure.conv_comm μ ρ]
  exact tgcd_right_Ici μ ν ρ h r

theorem tg_conv_dom_right (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h : ∀ r, ν (Ici r) ≤ μ (Ici r)) (r : ℝ) :
    (Measure.conv ρ ν) (Ici r) ≤ (Measure.conv ρ μ) (Ici r) := by
  exact tgcd_right_Ici μ ν ρ h r

theorem tg_conv_dom_Ioi (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (h : ∀ r, ν (Ioi r) ≤ μ (Ioi r)) (r : ℝ) :
    (Measure.conv ν ρ) (Ioi r) ≤ (Measure.conv μ ρ) (Ioi r) ∧ (Measure.conv ρ ν) (Ioi r) ≤ (Measure.conv ρ μ) (Ioi r) := by
  refine ⟨?_, tgcd_right_Ioi μ ν ρ h r⟩
  rw [Measure.conv_comm ν ρ, Measure.conv_comm μ ρ]
  exact tgcd_right_Ioi μ ν ρ h r

end GwPaper.Ct
