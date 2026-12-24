-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgFieldBasic: regularity of the 2F path and of translated fields

* `cg_field_contDiff`: a C² path `θ ↦ X θ ω` gives a C² 2F path `cgField X ω = twoF ∘ X(·, ω)`.
* `cg_shift_smooth`, `cg_shift_meas`: the translated field `cgShift X θ₁` keeps C² paths and measurable coordinates.
* `cg_field_shift`: `cgField (cgShift X θ₁) ω = fun θ => cgField X ω (θ + θ₁)`.

## Proof plan
* `cg_field_contDiff`: `unfold cgField twoF`; `ContDiff.sum` (`contDiff_finset_sum`) of `((contDiff_pi.mp hω) c).pow 2`
  (`ContDiff.pow`).
* `cg_shift_smooth`: `(h ω).comp (contDiff_id.add contDiff_const)`.
* `cg_shift_meas`: `h (θ + θ₁)`.
* `cg_field_shift`: `rfl`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}

theorem cg_field_contDiff {ω : Ω} (hω : ContDiff ℝ 2 (fun θ => X θ ω)) : ContDiff ℝ 2 (cgField X ω) := by
  unfold cgField twoF
  exact ContDiff.sum fun c _ => ((contDiff_pi.mp hω) c).pow 2

theorem cg_shift_smooth (h : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω)) (θ₁ : Θ) (ω : Ω) :
    ContDiff ℝ 2 (fun θ => cgShift X θ₁ θ ω) := by
  exact (h ω).comp (contDiff_id.add contDiff_const)

theorem cg_shift_meas (h : ∀ θ, Measurable (X θ)) (θ₁ θ : Θ) : Measurable (cgShift X θ₁ θ) := by
  exact h (θ + θ₁)

theorem cg_field_shift (θ₁ : Θ) (ω : Ω) : cgField (cgShift X θ₁) ω = fun θ => cgField X ω (θ + θ₁) := by
  rfl

end GwPaper.Cr
