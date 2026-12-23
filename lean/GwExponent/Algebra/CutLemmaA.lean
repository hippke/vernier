-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutWalshMul
import GwExponent.Algebra.CutPairId

/-!
# CANCEL.md Lemma A: the exact product identity on the cube (package `CutLemmaA`)

For cube functions `a, b` (any, overlapping variables) and every `y : ι → ℝ`:
`E_y[ab] = ∑_W ∏_{l ∈ W}(1 - y_l²) · (∂_W a)(y) · (∂_W b)(y)`.
(For `|y_l| < 1` the left side is the expectation under the product law with means `y`; the identity is
polynomial, so no range condition is needed.)

Proof plan.
1. Right side: unfold `dPart`, expand the product of the two sums (`Finset.sum_mul_sum`), and exchange
   `∑_W ∑_{U ⊇ W} ∑_{U' ⊇ W} = ∑_U ∑_{U'} ∑_{W ⊆ U ∩ U'}` (`Finset.sum_comm`, `Finset.sum_filter`,
   `Finset.subset_inter_iff`, `Finset.mem_powerset`; use `Finset.sum_sigma'` or rewrite the filters as
   `if W ⊆ U then … else 0` and swap with `Finset.sum_comm`).
2. Inner sum over `W` by `pair_identity U U' y`.
3. Left side by `mlExt_mul_walsh`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For fixed `U, U'`, the sum over `W` of `∏_{W}(1 - y²)` times the two indicator-weighted
products `∏_{U \ W} y` and `∏_{U' \ W} y` (with `W ⊆ U`, `W ⊆ U'`) equals
`â(U) b̂(U') y^{U Δ U'}`, by `pair_identity` after restricting the sum to `(U ∩ U').powerset`. -/
private lemma pair_term_sum (a b : (ι → Bool) → ℝ) (y : ι → ℝ) (U U' : Finset ι) :
    ∑ W : Finset ι, (∏ l ∈ W, (1 - y l ^ 2)) *
        (if W ⊆ U then walsh a U * ∏ i ∈ U \ W, y i else 0) *
        (if W ⊆ U' then walsh b U' * ∏ i ∈ U' \ W, y i else 0) =
      walsh a U * walsh b U' * ∏ i ∈ symmDiff U U', y i := by
  have h1 : ∀ W : Finset ι, (∏ l ∈ W, (1 - y l ^ 2)) *
        (if W ⊆ U then walsh a U * ∏ i ∈ U \ W, y i else 0) *
        (if W ⊆ U' then walsh b U' * ∏ i ∈ U' \ W, y i else 0) =
      if W ∈ (U ∩ U').powerset then walsh a U * walsh b U' *
        ((∏ l ∈ W, (1 - y l ^ 2)) * (∏ i ∈ U \ W, y i) * (∏ i ∈ U' \ W, y i)) else 0 := by
    intro W
    by_cases hU : W ⊆ U <;> by_cases hU' : W ⊆ U' <;>
      simp [hU, hU', mem_powerset] <;> ring
  rw [sum_congr rfl (fun W _ => h1 W), sum_ite_mem, univ_inter, ← mul_sum, pair_identity]

omit [DecidableEq ι] in
/-- Exchange of three nested sums: `∑_W ∑_V ∑_U = ∑_U ∑_V ∑_W` (used to bring the `a`-index outside). -/
private lemma sum_swap3 (f : Finset ι → Finset ι → Finset ι → ℝ) :
    ∑ W : Finset ι, ∑ V : Finset ι, ∑ U : Finset ι, f W V U =
      ∑ U : Finset ι, ∑ V : Finset ι, ∑ W : Finset ι, f W V U := by
  calc ∑ W : Finset ι, ∑ V : Finset ι, ∑ U : Finset ι, f W V U
      = ∑ V : Finset ι, ∑ W : Finset ι, ∑ U : Finset ι, f W V U := sum_comm
    _ = ∑ V : Finset ι, ∑ U : Finset ι, ∑ W : Finset ι, f W V U :=
        sum_congr rfl fun V _ => sum_comm
    _ = ∑ U : Finset ι, ∑ V : Finset ι, ∑ W : Finset ι, f W V U := sum_comm

theorem lemmaA (a b : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => a x * b x) y =
      ∑ W : Finset ι, (∏ l ∈ W, (1 - y l ^ 2)) * dPart a W y * dPart b W y := by
  rw [mlExt_mul_walsh]
  simp only [dPart, sum_filter, sum_mul, mul_sum]
  rw [sum_swap3]
  refine sum_congr rfl fun U _ => ?_
  refine sum_congr rfl fun V _ => ?_
  exact (pair_term_sum a b y U V).symm

end GwExponent.Algebra
