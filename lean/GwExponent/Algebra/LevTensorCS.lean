-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Cauchy-Schwarz against a pure tensor

Source: LEVELSET.md Thm 4.2 proof: `⟨ε^(1) ⊗ ⋯ ⊗ ε^(d-1), Ω_k⟩² ≤ ∏_t ‖ε^(t)‖² ‖Ω_k‖²`.

Statement (`lev_tensor_cs`). For `a : Fin e → Fin R → ℝ` and `c : (Fin e → Fin R) → ℝ`:
  `(∑_k (∏_t a_t(k_t)) c_k)² ≤ (∏_t ∑_r a_t(r)²) · ∑_k c_k²`.

Plan. `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy-Schwarz over `k`), then
`∑_k ∏_t a_t(k_t)² = ∏_t ∑_r a_t(r)²` by `Finset.prod_univ_sum` / `Fintype.prod_sum` (read backwards),
with `Finset.prod_pow`.
-/

open Finset

namespace GwExponent.Algebra

theorem lev_tensor_cs {e R : ℕ} (a : Fin e → Fin R → ℝ) (c : (Fin e → Fin R) → ℝ) :
    (∑ k : Fin e → Fin R, (∏ t, a t (k t)) * c k) ^ 2 ≤
      (∏ t, ∑ r, a t r ^ 2) * ∑ k : Fin e → Fin R, c k ^ 2 := by
  -- Cauchy-Schwarz over the index set `Fin e → Fin R` with `f k = ∏ t, a t (k t)`, `g k = c k`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin e → Fin R))
    (fun k => ∏ t, a t (k t)) c
  -- The sum of squared products is the product of the row sums of squares.
  have hprod : (∏ t, ∑ r, a t r ^ 2) =
      ∑ k : Fin e → Fin R, ∏ t, (a t (k t)) ^ 2 := by
    have h := Finset.prod_univ_sum (fun _ : Fin e => (univ : Finset (Fin R)))
      (fun (i : Fin e) (r : Fin R) => a i r ^ 2)
    rw [h, Fintype.piFinset_univ]
  -- Square of a product is the product of squares.
  have hsq : ∀ k : Fin e → Fin R, (∏ t, a t (k t)) ^ 2 = ∏ t, (a t (k t)) ^ 2 :=
    fun k => (Finset.prod_pow _ _ _).symm
  simp only [hsq] at hcs
  rw [hprod]
  exact hcs

end GwExponent.Algebra
