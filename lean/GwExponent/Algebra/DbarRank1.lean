-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarDefs

/-!
# Dbar: rank of outer products and of finite sums (generic matrix lemmas over `ℚ`)

Statements.
* `dbar_rank_vecMulVec_le`: `rank (vecMulVec u v) ≤ 1`.
* `dbar_rank_sum_le`: `rank (∑_{i ∈ s} M i) ≤ ∑_{i ∈ s} rank (M i)`.

Proof plan (about 50 lines).
* `dbar_rank_vecMulVec_le`: Mathlib `Matrix.rank_vecMulVec_le` (in `LinearAlgebra/Matrix/Rank.lean`), or
  `vecMulVec u v = replicateCol u * replicateRow v`, `Matrix.rank_mul_le_left`, `Matrix.rank_le_card_width`.
* `dbar_rank_sum_le`: there is no `Matrix.rank_add_le` in this Mathlib. Prove the two-term case:
  `rank (A + B) ≤ rank A + rank B` via `Matrix.rank` = `finrank (LinearMap.range A.mulVecLin)`,
  `Matrix.mulVecLin_add`, `LinearMap.range (f + g) ≤ range f ⊔ range g` (`LinearMap.range_add_le`? else by hand:
  `Submodule.add_mem_sup`), `Submodule.finrank_mono`, `Submodule.finrank_add_le_finrank_add_finrank`.
  Then `Finset.induction_on s` (classical) with `Finset.sum_insert`; base case `Matrix.rank_zero`.
-/

open Finset

namespace GwExponent.Algebra

/-- Two-term subadditivity of the matrix rank: the image of `A + B` lies in the sum of the
images of `A` and `B`, and the dimension of a sum of two subspaces is at most the sum of
their dimensions. -/
private theorem dbar_rank_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℚ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  calc Module.finrank ℚ ↥(LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℚ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ Module.finrank ℚ ↥(LinearMap.range A.mulVecLin)
          + Module.finrank ℚ ↥(LinearMap.range B.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _

/-- An outer product `vecMulVec u v` has rank at most one. This is Mathlib's
`Matrix.rank_vecMulVec_le`, specialised to `ℚ`. -/
theorem dbar_rank_vecMulVec_le {m n : Type*} [Fintype m] [Fintype n] (u : m → ℚ) (v : n → ℚ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

/-- The rank of a finite sum of matrices is at most the sum of their ranks, by induction on
the index finset, using the two-term bound `dbar_rank_add_le`. -/
theorem dbar_rank_sum_le {m n κ : Type*} [Fintype m] [Fintype n] (s : Finset κ)
    (M : κ → Matrix m n ℚ) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dbar_rank_add_le _ _).trans (by gcongr)

end GwExponent.Algebra
