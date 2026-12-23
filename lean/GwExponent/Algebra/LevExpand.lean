-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevLinear

/-!
# Any element of `V ⊗ W` is `∑_r v_r w'_r` in a basis of `V`

Source: LEVELSET.md Thm A, first line of the proof ("Expanding, T = ∑_{r ≤ R} v_r w'_r with w'_r ∈ W").

Statement (`lev_expand`). If every `a_k` lies in `span (range v)` and every `b_k` in the submodule `W`, then
there are `w'_r ∈ W` with `∑_k a_k b_k = ∑_r v_r w'_r` pointwise. (Any number `M` of terms, any sharing.)

Plan. `lev_mem_span_iff` gives `c_k : Fin R → ℝ` with `a_k = ∑_r c_k(r) v_r`; choose them with
`choose` (`Classical.choice` on `∀ k, ∃ c, _`). Put `w'_r := ∑_k c_k(r) • b_k` (`Submodule.sum_mem`,
`Submodule.smul_mem`). Pointwise: `∑_k (∑_r c_k(r) v_r x) b_k x = ∑_r v_r x (∑_k c_k(r) b_k x)`
(`Finset.sum_mul`, `Finset.sum_comm`, `Finset.mul_sum`, `ring_nf`; `Finset.sum_apply`, `Pi.smul_apply`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lev_expand {R M : ℕ} (v : Fin R → (ι → Bool) → ℝ) (W : Submodule ℝ ((ι → Bool) → ℝ))
    (a b : Fin M → (ι → Bool) → ℝ) (ha : ∀ k, a k ∈ Submodule.span ℝ (Set.range v)) (hb : ∀ k, b k ∈ W) :
    ∃ w' : Fin R → (ι → Bool) → ℝ, (∀ r, w' r ∈ W) ∧
      ∀ x, ∑ k, a k x * b k x = ∑ r, v r x * w' r x := by
  -- Coefficients of each `a k` in the basis `v` (`lev_mem_span_iff`), chosen uniformly in `k`.
  have hc' : ∀ k, ∃ c : Fin R → ℝ, a k = fun x => ∑ r, c r * v r x := fun k =>
    (lev_mem_span_iff v (a k)).1 (ha k)
  choose c hc using hc'
  refine ⟨fun r => ∑ k, c k r • b k, fun r => ?_, fun x => ?_⟩
  · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb k)
  · have hx : ∀ k, a k x = ∑ r, c k r * v r x := fun k => congrFun (hc k) x
    simp only [hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    ring

end GwExponent.Algebra
