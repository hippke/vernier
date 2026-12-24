-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgSecond1D: second-order necessary condition at a local maximum on the line

`f : ℝ → ℝ` continuous at `x₀`, `IsLocalMax f x₀` ⟹ `deriv (deriv f) x₀ ≤ 0`. (Generic; Mathlib has only the sufficient
second-derivative test.)

## Proof plan
`by_contra h; push_neg at h` (`0 < deriv (deriv f) x₀`). `hd : deriv f x₀ = 0 := hmax.deriv_eq_zero`.
`hmin := isLocalMin_of_deriv_deriv_pos h' hd hc` (Mathlib/Analysis/Calculus/DerivativeTest.lean). From `hmax` and `hmin`:
`f =ᶠ[𝓝 x₀] fun _ => f x₀` (`(hmax.and hmin).mono fun y hy => le_antisymm hy.1 hy.2`). Then
`deriv f =ᶠ[𝓝 x₀] fun _ => 0`: from `this.eventuallyEq_nhds` and `Filter.EventuallyEq.deriv_eq` pointwise (`deriv_const`).
Then `deriv (deriv f) x₀ = deriv (fun _ => 0) x₀ = 0` (`Filter.EventuallyEq.deriv_eq`), contradicting `h`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousAt f x₀) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra h
  have h' : 0 < deriv (deriv f) x₀ := not_le.mp h
  have hd : deriv f x₀ = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin f x₀ := isLocalMin_of_deriv_deriv_pos h' hd hc
  have hev : f =ᶠ[𝓝 x₀] fun _ => f x₀ :=
    (hmax.and hmin).mono fun y hy => le_antisymm hy.1 hy.2
  have h1 : deriv f =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
    filter_upwards [hev.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  have h2 : deriv (deriv f) x₀ = 0 := by
    rw [h1.deriv_eq]
    simp
  rw [h2] at h'
  exact lt_irrefl _ h'

end GwPaper.Cr
