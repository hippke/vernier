-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdDefs

/-!
# Cjd: coefficients and norm of matching-supported polynomials (CONJD sect. 1)

Statements.
* `cjd_poly_graph`: `cjdPoly c (graph σ) = c σ`.
* `cjd_poly_norm`: `∑_M (cjdPoly c M)^2 = ∑_σ (c σ)^2`.
* `cjd_sq_unimod`: if `|c σ| = 1` for all `σ`, then `∑_σ (c σ)^2 = j!` (so `‖P‖² = j!`, CONJD sect. 1).
* `cjd_poly_det`: `c = sign` gives `det_j`: `cjdPoly (sign) M = detCoef M` (cast to `ℝ`).

Proof plan (about 70 lines).
* `cjd_poly_graph`: `Finset.sum_eq_single σ`, other terms `if_neg` by `dbarGraph_injective`.
* `cjd_poly_norm`: split `∑_M` into `M ∈ univ.image dbarGraph` and the rest (`Finset.sum_subset`; off the image every
  `if` is false, `Finset.sum_eq_zero`), `Finset.sum_image` (`dbarGraph_injective.injOn`), `cjd_poly_graph`.
* `cjd_sq_unimod`: `sq_abs`, `one_pow`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_perm`, `Fintype.card_fin`.
* `cjd_poly_det`: unfold both, `Int.cast_sum`, `apply_ite`, `Int.cast_zero`; `push_cast`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- `cjdPoly c` vanishes on every letter set that is not the graph of a permutation. -/
private lemma cjdPoly_eq_zero_of_not_mem_image (c : Equiv.Perm (Fin j) → ℝ) (M : Finset (DLet j))
    (hM : M ∉ (univ : Finset (Equiv.Perm (Fin j))).image dbarGraph) : cjdPoly c M = 0 := by
  unfold cjdPoly
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  rw [if_neg]
  intro h
  exact hM (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, h⟩)

theorem cjd_poly_graph (c : Equiv.Perm (Fin j) → ℝ) (σ : Equiv.Perm (Fin j)) :
    cjdPoly c (dbarGraph σ) = c σ := by
  unfold cjdPoly
  rw [Finset.sum_eq_single σ]
  · rw [if_pos rfl]
  · intro τ _ hτ
    rw [if_neg (fun h => hτ (dbarGraph_injective h))]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem cjd_poly_norm (c : Equiv.Perm (Fin j) → ℝ) :
    ∑ M : Finset (DLet j), cjdPoly c M ^ 2 = ∑ σ : Equiv.Perm (Fin j), c σ ^ 2 := by
  have hsub : (univ : Finset (Equiv.Perm (Fin j))).image dbarGraph ⊆ (univ : Finset (Finset (DLet j))) :=
    subset_univ _
  have hzero : ∀ M ∈ (univ : Finset (Finset (DLet j))),
      M ∉ (univ : Finset (Equiv.Perm (Fin j))).image dbarGraph → cjdPoly c M ^ 2 = 0 := by
    intro M _ hM
    rw [cjdPoly_eq_zero_of_not_mem_image c M hM]
    ring
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => dbarGraph_injective h)]
  exact Finset.sum_congr rfl (fun σ _ => by rw [cjd_poly_graph])

theorem cjd_sq_unimod (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| = 1) :
    ∑ σ : Equiv.Perm (Fin j), c σ ^ 2 = (Nat.factorial j : ℝ) := by
  have h1 : ∀ σ, c σ ^ 2 = 1 := fun σ => by rw [← sq_abs, hc σ, one_pow]
  simp [h1, Fintype.card_perm]

theorem cjd_poly_det (M : Finset (DLet j)) :
    cjdPoly (fun σ : Equiv.Perm (Fin j) => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)) M
      = ((detCoef M : ℤ) : ℝ) := by
  unfold cjdPoly detCoef
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases h : dbarGraph σ = M <;> simp [h]

end GwExponent.Algebra
