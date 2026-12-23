-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Parseval for a block-Tucker decomposition with orthonormal pieces

Source: LEVELSET.md Thm 4.2 proof ("orthonormality of the products under P_0 gives ∑_i ‖w_{k,i}‖² = ‖v_k‖²").

Statement (`lev_blk_parseval`). If `OrthOrZero (q t)` for all `t`, `D k = 0` whenever some `q t (k t) = 0`, and
`IsBlockTucker T R q D`, then `bNormSq T = ∑_k ∑_z D k z²`.

Plan. `bNormSq T = ∑_z ∑_w (∑_k Q_k(w) D k z)²` with `Q_k(w) := ∏_t q t (k t) (w t)` (`Finset.sum_comm`).
Expand the square as a double sum over `k, k'` (`sq`, `Finset.sum_mul_sum`) and exchange with `∑_w`.
`∑_w Q_k(w) Q_k'(w) = ∏_t ∑_v q t (k t) v · q t (k' t) v` (`Fintype.prod_sum` backwards, `Finset.prod_mul_distrib`).
If `k ≠ k'`, some `t` has `k t ≠ k' t` (`Function.ne_iff`) and that factor is `0` (`OrthOrZero` (1)).
If `k = k'`: each factor is `1` or the vector is `0`; in the latter case `D k = 0` by hypothesis. Hence
`∑_{k,k'} … = ∑_k D k z²` (`Finset.sum_ite_eq`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lev_blk_parseval {e b R : ℕ} {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ}
    {q : Fin e → Fin R → (Fin b → ι) → ℝ} {D : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hq : ∀ t, OrthOrZero (q t)) (hD : ∀ k, (∃ t, q t (k t) = 0) → D k = 0)
    (hTk : IsBlockTucker T R q D) :
    bNormSq T = ∑ k : Fin e → Fin R, ∑ z : Fin b → ι, D k z ^ 2 := by
  classical
  -- The sum over the Tucker words factorises: `∑_w ∏_t f t (w t) = ∏_t ∑_v f t v`.
  have hprod : ∀ k k' : Fin e → Fin R,
      ∑ w : Fin e → Fin b → ι, (∏ t, q t (k t) (w t)) * (∏ t, q t (k' t) (w t)) =
        ∏ t, ∑ v : Fin b → ι, q t (k t) v * q t (k' t) v := by
    intro k k'
    simp only [← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum]
  -- Distinct Tucker words give orthogonal products.
  have hcross : ∀ k k' : Fin e → Fin R, k ≠ k' →
      ∑ w : Fin e → Fin b → ι, (∏ t, q t (k t) (w t)) * (∏ t, q t (k' t) (w t)) = 0 := by
    intro k k' hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    rw [hprod k k', Finset.prod_eq_zero (Finset.mem_univ t) ((hq t).1 (k t) (k' t) ht)]
  -- Diagonal term: `∑_w Q_k(w)² = 1` when all pieces of `k` are unit vectors; otherwise `D k = 0`.
  have hdiag : ∀ (k : Fin e → Fin R) (z : Fin b → ι),
      (∑ w : Fin e → Fin b → ι, (∏ t, q t (k t) (w t)) * (∏ t, q t (k t) (w t))) * (D k z * D k z) =
        D k z ^ 2 := by
    intro k z
    by_cases h : ∃ t, q t (k t) = 0
    · obtain ⟨t, ht⟩ := h
      have hk : D k = 0 := hD k ⟨t, ht⟩
      simp [hk]
    · have hne0 : ∀ t, q t (k t) ≠ 0 := fun t ht => h ⟨t, ht⟩
      have hsq1 : ∀ t, ∑ v : Fin b → ι, q t (k t) v * q t (k t) v = 1 := by
        intro t
        rcases (hq t).2 (k t) with h1 | h1
        · simpa [sq] using h1
        · exact absurd h1 (hne0 t)
      rw [hprod k k]
      simp only [hsq1, Finset.prod_const_one, one_mul]
      ring
  -- Fibrewise Parseval: for each free word `z`, the squared Tucker sums add up.
  have key : ∀ z : Fin b → ι,
      ∑ w : Fin e → Fin b → ι, T w z ^ 2 = ∑ k : Fin e → Fin R, D k z ^ 2 := by
    intro z
    have hsq : ∀ w : Fin e → Fin b → ι, T w z ^ 2 =
        ∑ k : Fin e → Fin R, ∑ k' : Fin e → Fin R,
          ((∏ t, q t (k t) (w t)) * (∏ t, q t (k' t) (w t))) * (D k z * D k' z) := by
      intro w
      rw [hTk w z, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
    rw [Finset.sum_congr rfl fun w _ => hsq w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_eq_single k]
    · exact hdiag k z
    · intro k' _ hne
      rw [hcross k k' (Ne.symm hne), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  unfold bNormSq
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun z _ => key z]
  exact Finset.sum_comm

end GwExponent.Algebra
