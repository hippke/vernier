-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgPsdClosed: positive semidefinite real matrices form a closed set

* `cg_isClosed_posSemidef`: `{M : Matrix n n ℝ | M.PosSemidef}` is closed.
* `cg_isClosed_preimage_posSemidef`, `cg_measurableSet_preimage_posSemidef`: for continuous `F : α → Matrix n n ℝ`,
  `{a | (F a).PosSemidef}` is closed, and measurable when `α` is a Borel space (`OpensMeasurableSpace`).

## Proof plan
* `Matrix.posSemidef_iff_dotProduct_mulVec`: `M.PosSemidef ↔ M.IsHermitian ∧ ∀ x, 0 ≤ star x ⬝ᵥ (M *ᵥ x)`. So the set is
  `{M | Mᴴ = M} ∩ ⋂ x, {M | 0 ≤ star x ⬝ᵥ (M *ᵥ x)}` (`ext; simp [Matrix.IsHermitian]`).
  `{M | Mᴴ = M}`: `isClosed_eq` with `continuous_id.matrix_conjTranspose` (over ℝ, `star` trivial: `Matrix.conjTranspose` is
  `transpose`; `Continuous.matrix_transpose`). Each `{M | 0 ≤ x ⬝ᵥ M *ᵥ x}`: `isClosed_le continuous_const` and continuity of
  `M ↦ Σ_i x_i Σ_j M i j x_j` (`continuous_finset_sum`, `continuous_apply`, `fun_prop`). `isClosed_iInter`.
* Preimage: `cg_isClosed_posSemidef.preimage hF`; measurable: `IsClosed.measurableSet`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal
open scoped Matrix

noncomputable section

namespace GwPaper.Cr

theorem cg_isClosed_posSemidef {n : Type*} [Fintype n] [DecidableEq n] :
    IsClosed {M : Matrix n n ℝ | M.PosSemidef} := by
  have h : {M : Matrix n n ℝ | M.PosSemidef} =
      {M : Matrix n n ℝ | M.conjTranspose = M} ∩
        ⋂ x : n → ℝ, {M : Matrix n n ℝ | 0 ≤ star x ⬝ᵥ (M *ᵥ x)} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [h]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · exact isClosed_le continuous_const (by
      simp only [star_trivial, Matrix.mulVec, dotProduct]
      fun_prop)

theorem cg_isClosed_preimage_posSemidef {n α : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace α]
    {F : α → Matrix n n ℝ} (hF : Continuous F) : IsClosed {a | (F a).PosSemidef} := by
  exact cg_isClosed_posSemidef.preimage hF

theorem cg_measurableSet_preimage_posSemidef {n α : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {F : α → Matrix n n ℝ} (hF : Continuous F) :
    MeasurableSet {a | (F a).PosSemidef} := by
  exact (cg_isClosed_preimage_posSemidef hF).measurableSet

end GwPaper.Cr
