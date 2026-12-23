-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# The response of a block-Tucker tensor is a contraction of block responses (product lemma)

Source: LEVELSET.md Thm 4.2 proof: `u_{v_k}(θ) = ∑_i ∏_t u_{e^(t)_{i_t}}(θ) u_{w_{k,i}}(θ)`.

Statement (`lev_blk_eval`). If `IsBlockTucker T R q D` then for every `y`
  `bEval T y = ∑_k (∏_t tEval (q t (k t)) y) · tEval (D k) y`.
(`tEval a y = ∑_v a v ∏_s y (v s) = ⟨a, m_y⟩`.)

Plan. Unfold `bEval`, `tEval`, `mono`; substitute the decomposition, exchange `∑_{w,z}` with `∑_k`
(`Finset.sum_comm`, `Finset.sum_mul`). For fixed `k`:
`∑_w ∏_t q t (k t) (w t) · mono y (w t) = ∏_t ∑_v q t (k t) v · mono y v` (`Fintype.prod_sum` backwards,
`Finset.prod_mul_distrib`), and the `z` sum gives `tEval (D k) y`. `ring_nf` for the bookkeeping.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lev_blk_eval {e b R : ℕ} {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ}
    {q : Fin e → Fin R → (Fin b → ι) → ℝ} {D : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R q D) (y : ι → ℝ) :
    bEval T y = ∑ k : Fin e → Fin R, (∏ t, tEval (q t (k t)) y) * tEval (D k) y := by
  unfold IsBlockTucker at hTk
  -- product of coefficient evaluations as a sum over words of the block
  have hprod : ∀ k : Fin e → Fin R,
      ∏ t, tEval (q t (k t)) y
        = ∑ w : Fin e → Fin b → ι, (∏ t, q t (k t) (w t)) * ∏ t, mono y (w t) := by
    intro k
    show ∏ t, (∑ v : Fin b → ι, q t (k t) v * mono y v) = _
    rw [Finset.prod_univ_sum (fun _ => (univ : Finset (Fin b → ι)))]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  have hD : ∀ k : Fin e → Fin R, tEval (D k) y = ∑ z : Fin b → ι, D k z * mono y z :=
    fun k => rfl
  simp only [hprod, hD, Finset.sum_mul, Finset.mul_sum]
  unfold bEval
  simp only [hTk, Finset.sum_mul]
  -- exchange the sums over the word `w`, the free word `z` and the Tucker index `k`
  conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end GwExponent.Algebra
