-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# Ph: Jensen's inequality for `x ↦ x^{4/3}`

Statement: for a probability measure `μ` and an integrable `X ≥ 0` with `X^{4/3}` integrable,
`(∫ X)^{4/3} ≤ ∫ X^{4/3}`.

Source: needed to pass from the per-run serial floor to expected read counts (Theorem S2 bounds the EXPECTED number
of reads, `E₀[M]`).

Proof plan (~80 lines):
* `convexOn_rpow (by norm_num : (1:ℝ) ≤ 4/3)` : `ConvexOn ℝ (Set.Ici 0) (fun x => x ^ (4/3))`.
* `ConvexOn.map_integral_le` (Mathlib.Analysis.Convex.Integral) with `s = Set.Ici 0` (convex, closed: `isClosed_Ici`),
  continuity on `s` (`(Real.continuous_rpow_const (by norm_num)).continuousOn`), `hX0` as `∀ᵐ ω, X ω ∈ s`
  (`Filter.Eventually.of_forall`), and the two integrability hypotheses.
-/

noncomputable section

open MeasureTheory

namespace GwPaper.Ph

theorem jensen_rpow43 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ) (hX43 : Integrable (fun ω => X ω ^ ((4 : ℝ) / 3)) μ) :
    (∫ ω, X ω ∂μ) ^ ((4 : ℝ) / 3) ≤ ∫ ω, X ω ^ ((4 : ℝ) / 3) ∂μ := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ ((4 : ℝ) / 3)) :=
    convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hcont : ContinuousOn (fun x : ℝ => x ^ ((4 : ℝ) / 3)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).continuousOn
  exact hconv.map_integral_le hcont isClosed_Ici
    (Filter.Eventually.of_forall fun ω => Set.mem_Ici.mpr (hX0 ω)) hXi hX43

end GwPaper.Ph
