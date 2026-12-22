-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Derivatives of a composition depend only on the jets of the inner map

If two curves `φ ψ : ℝ → E` agree to order `n` at `0` (equal iterated derivatives of
orders `0..n`; both `Cⁿ` near `0`) and `G` is `Cⁿ` near `φ 0`, then `G ∘ φ` and `G ∘ ψ` agree to
order `n` at `0`. Route: Mathlib's Faà di Bruno (`Mathlib/Analysis/Calculus/ContDiff/FaaDiBruno.lean`,
`HasFTaylorSeriesUpToOn.comp`, `FormalMultilinearSeries.taylorComp`) expresses the composed
derivatives through those of `G` at `φ 0` and of `φ` at `0` only. An alternative route: `G ∘ φ - G ∘ ψ =
O(εⁿ⁺¹)` and a `Cⁿ` function that is `o(εⁿ)` has vanishing derivatives up to order `n`
(`taylor_isLittleO` style uniqueness of Taylor coefficients).
-/

open scoped ContDiff

namespace GwExponent

/-- The `l`-th derivative of `G ∘ φ` at `0` for `l ≤ n` is the Faà di Bruno sum: a sum over
ordered partitions `c` of `{1, …, l}` of the multilinear map `iteratedFDeriv ℝ c.length G (φ 0)`
applied to `(φ^{(|block|)}(0))_blocks`. Each block has size at most `l ≤ n`, and `φ 0 = ψ 0`,
so the two sums agree term by term. -/
theorem iteratedDeriv_comp_eq_of_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → ℝ) (φ ψ : ℝ → E) (n : ℕ) (hG : ContDiffAt ℝ n G (φ 0))
    (hφ : ContDiffAt ℝ n φ 0) (hψ : ContDiffAt ℝ n ψ 0)
    (h : ∀ l ≤ n, iteratedDeriv l φ 0 = iteratedDeriv l ψ 0) :
    ∀ l ≤ n, iteratedDeriv l (G ∘ φ) 0 = iteratedDeriv l (G ∘ ψ) 0 := by
  have h0 : φ 0 = ψ 0 := by simpa using h 0 (Nat.zero_le n)
  have hG' : ContDiffAt ℝ n G (ψ 0) := h0 ▸ hG
  intro l hl
  have hl' : (l : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hl
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hG hφ hl',
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hG' hψ hl', h0]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext j
  exact h _ ((c.partSize_le j).trans hl)

end GwExponent
