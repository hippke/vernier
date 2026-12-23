-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SortedLift

/-!
# Length norms of the sorted lift (package `DetLift`)

For an injective position map, every length norm of the sorted lift of `f` is at most `σ² = nullVar f`:
`lenNormSq (sortedLift pos f) j ≤ nullVar f` for every `j`. This is the norm hypothesis of the ordered-lift theorem
(`ordered_lift_chirp_asymp_uncond`) with `B ≥ 0`, `k₀ = 1`.

Source: brief of part Det, item 2 (b).

Proof plan. Write `D = card ι`, `g = sortedLift pos f`.
* `j ≤ D`: `lenNormSq g j ≤ ∑_{j' ∈ range (D+1)} lenNormSq g j' = normSqUpTo g D = nullVar f`
  (`Finset.single_le_sum` with `lenNormSq g j' ≥ 0` from `Finset.sum_nonneg`/`sq_nonneg`, `Finset.mem_range`,
  `normSqUpTo`, `sortedLift_normSq pos hpos f`).
* `D < j`: every word `List.ofFn w` has length `j > D` (`List.length_ofFn`), so `g (List.ofFn w) = 0`
  (`sortedLift_supported pos f`); `lenNormSq g j = 0` (`Finset.sum_eq_zero`, `zero_pow`), and `0 ≤ nullVar f`
  (`nullVar_nonneg`, Walsh.lean).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sortedLift_lenNormSq_le (pos : ι → ℕ) (hpos : Function.Injective pos) (f : (ι → Bool) → ℝ)
    (j : ℕ) : lenNormSq (sortedLift pos f) j ≤ nullVar f := by
  by_cases hj : j ≤ Fintype.card ι
  · -- `j ≤ D`: the degree-`j` norm is one summand of `normSqUpTo`, which equals `nullVar f`.
    rw [← sortedLift_normSq pos hpos f]
    unfold normSqUpTo
    exact Finset.single_le_sum (f := fun j' => lenNormSq (sortedLift pos f) j')
      (fun i _ => Finset.sum_nonneg fun w _ => sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · -- `D < j`: every word of length `j` is longer than the support bound, so the norm vanishes.
    have h0 : lenNormSq (sortedLift pos f) j = 0 := by
      unfold lenNormSq
      refine Finset.sum_eq_zero fun w _ => ?_
      have hlen : (List.ofFn w).length > Fintype.card ι := by
        rw [List.length_ofFn]
        omega
      rw [sortedLift_supported pos f (List.ofFn w) hlen]
      ring
    rw [h0]
    exact nullVar_nonneg f

end GwExponent.Algebra
