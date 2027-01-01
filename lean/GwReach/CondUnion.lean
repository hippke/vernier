-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# condY/1: conditional union bound of the stage misses (opt-in law `VERNIER_JOINT_LAW=condy/1`)

Setting of the closed-form stage law (`python/vernier/condy_law.py`): the whitened data are `y = s + n`, `n` white
Gaussian. With `u = s / ‖s‖` the noise splits as `n = Y u + n'` with `Y = ⟪u, n⟫ ~ N(0,1)` independent of `n'`, and the
template offsets (random bank shifts) are independent of the noise. So the probability space is a product
`γ ⊗ ν` of the law `γ` of `Y` and the law `ν` of everything else (offsets and `n'`).

Every stage `k` misses on a measurable set `A k`. The numerical hypothesis (computed in float by `condy_law.py`,
like every other miss bound of the certificate; the exact conditional law is
`T_k | Y = (√r_k (√Λ + Y) + √(1 - r_k) G)² + χ²_{d_k - 1}`) is the per-`y` bound `ν (A k)_y ≤ p k y` of the
offset-averaged conditional miss. The theorem: the probability that SOME stage misses is at most
`∫ min 1 (∑ₖ p k y) dγ(y)`. No correlation inequality between the stages is used.

`cond_union_pdet` is the certificate's form: if additionally `∫ min 1 (∑ₖ p k) dγ ≤ m`, the detection probability
`1 - P(some stage misses)` is at least `1 - m`.
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace GwReach.CondUnion

variable {Y N ι : Type*} [MeasurableSpace Y] [MeasurableSpace N]

/-- Conditional union bound on a product space: `(γ ⊗ ν)(⋃ₖ Aₖ) ≤ ∫ min 1 (∑ₖ pₖ) dγ` when every section
`(Aₖ)_y` has `ν`-measure at most `pₖ y`. -/
theorem cond_union (γ : Measure Y) [SFinite γ] (ν : Measure N) [IsProbabilityMeasure ν]
    (s : Finset ι) (A : ι → Set (Y × N)) (hA : ∀ k ∈ s, MeasurableSet (A k))
    (p : ι → Y → ℝ≥0∞) (hp : ∀ k ∈ s, ∀ y, ν (Prod.mk y ⁻¹' A k) ≤ p k y) :
    (γ.prod ν) (⋃ k ∈ s, A k) ≤ ∫⁻ y, min 1 (∑ k ∈ s, p k y) ∂γ := by
  have hU : MeasurableSet (⋃ k ∈ s, A k) := Finset.measurableSet_biUnion s hA
  rw [Measure.prod_apply hU]
  refine lintegral_mono fun y => ?_
  have hpre : Prod.mk y ⁻¹' (⋃ k ∈ s, A k) = ⋃ k ∈ s, Prod.mk y ⁻¹' A k := by
    ext z; simp
  rw [hpre]
  refine le_min prob_le_one ?_
  calc ν (⋃ k ∈ s, Prod.mk y ⁻¹' A k) ≤ ∑ k ∈ s, ν (Prod.mk y ⁻¹' A k) := measure_biUnion_finset_le s _
    _ ≤ ∑ k ∈ s, p k y := Finset.sum_le_sum fun k hk => hp k hk y

/-- Certificate form: detection probability at least `1 - m` when the conditional union integral is at most `m`. -/
theorem cond_union_pdet (γ : Measure Y) [IsProbabilityMeasure γ] (ν : Measure N) [IsProbabilityMeasure ν]
    (s : Finset ι) (A : ι → Set (Y × N)) (hA : ∀ k ∈ s, MeasurableSet (A k))
    (p : ι → Y → ℝ≥0∞) (hp : ∀ k ∈ s, ∀ y, ν (Prod.mk y ⁻¹' A k) ≤ p k y)
    (m : ℝ≥0∞) (hm : ∫⁻ y, min 1 (∑ k ∈ s, p k y) ∂γ ≤ m) :
    1 - m ≤ (γ.prod ν) (⋃ k ∈ s, A k)ᶜ := by
  have hU : MeasurableSet (⋃ k ∈ s, A k) := Finset.measurableSet_biUnion s hA
  rw [prob_compl_eq_one_sub hU]
  exact tsub_le_tsub_left ((cond_union γ ν s A hA p hp).trans hm) 1

end GwReach.CondUnion
