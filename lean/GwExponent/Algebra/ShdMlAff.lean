-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# the multilinear extension is affine in each coordinate and interpolates at vertices

Statements.
* `prodLaw_update`: `prodLaw (update y a t) x = (1+t)/2 · prodLaw (update y a 1) x + (1-t)/2 · prodLaw (update y a (-1)) x`.
* `mlExt_update_affine`: the same identity for `mlExt f` (by linearity of `expect`).
* `mlExt_vertex`: `mlExt f (fun i => sgn (x i)) = f x` (the product law at a vertex is the point mass).

Source: SHARED.md Lemma M (sign side): `E_mu p(X) = p(mu)` for multilinear `p`; these are the two facts it rests on.

Proof plan (about 100 lines).
* `prodLaw_update`: unfold `prodLaw`; split the product at `a` (`Finset.prod_eq_mul_prod_diff_singleton`, `mem_univ`);
  on `univ \ {a}` the three products agree (`Function.update_of_ne`). Remains the scalar identity
  `(1 + t s)/2 = (1+t)/2 · (1+s)/2 + (1-t)/2 · (1-s)/2` for every real `s` (`ring`), with `s = sgn (x a)` and
  `Function.update_self`.
* `mlExt_update_affine`: unfold `mlExt`, `expect`; `prodLaw_update`, `Finset.sum_add_distrib`, `Finset.mul_sum`, `ring`.
* `mlExt_vertex`: unfold; `Finset.sum_eq_single x`. For `x' ≠ x` pick `i` with `x' i ≠ x i`; the factor
  `(1 + sgn (x i) * sgn (x' i))/2 = 0` (`sgn`, case on the Bools) so `Finset.prod_eq_zero`. At `x' = x` every factor is
  `(1 + sgn² )/2 = 1` (`sgn b * sgn b = 1` by `cases b <;> simp [sgn]`), `Finset.prod_eq_one`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Scalar identity behind the affine law: `(1 + t s)/2 = (1+t)/2 (1+s)/2 + (1-t)/2 (1-s)/2`. -/
private lemma affine_scalar (s t : ℝ) :
    (1 + t * s) / 2 = (1 + t) / 2 * ((1 + 1 * s) / 2) + (1 - t) / 2 * ((1 + (-1) * s) / 2) := by
  ring

/-- Two distinct signs give a zero factor `(1 + sgn b * sgn c)/2`. -/
private lemma factor_zero_of_ne (b c : Bool) (h : b ≠ c) : (1 + sgn b * sgn c) / 2 = 0 := by
  revert h
  cases b <;> cases c <;> norm_num [sgn]

/-- A equal pair of signs gives the factor `(1 + sgn b * sgn b)/2 = 1`. -/
private lemma factor_one_of_eq (b : Bool) : (1 + sgn b * sgn b) / 2 = 1 := by
  cases b <;> norm_num [sgn]

/-- The product law only changes in the factor of coordinate `a` when `y` is updated at `a`:
the product over the other coordinates is independent of the value at `a`. -/
private lemma prodLaw_rest_eq (y : κ → ℝ) (a : κ) (z : ℝ) (x : κ → Bool) :
    ∏ j ∈ univ \ {a}, (1 + Function.update y a z j * sgn (x j)) / 2 =
      ∏ j ∈ univ \ {a}, (1 + y j * sgn (x j)) / 2 := by
  apply Finset.prod_congr rfl
  intro j hj
  have hja : j ≠ a := by simpa using (Finset.mem_sdiff.mp hj).2
  rw [Function.update_of_ne hja]

theorem prodLaw_update (y : κ → ℝ) (a : κ) (t : ℝ) (x : κ → Bool) :
    prodLaw (Function.update y a t) x =
      (1 + t) / 2 * prodLaw (Function.update y a 1) x + (1 - t) / 2 * prodLaw (Function.update y a (-1)) x := by
  unfold prodLaw
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ a)]
  simp only [prodLaw_rest_eq, Function.update_self]
  rw [affine_scalar (sgn (x a)) t]
  ring

theorem mlExt_update_affine (f : (κ → Bool) → ℝ) (y : κ → ℝ) (a : κ) (t : ℝ) :
    mlExt f (Function.update y a t) =
      (1 + t) / 2 * mlExt f (Function.update y a 1) + (1 - t) / 2 * mlExt f (Function.update y a (-1)) := by
  unfold mlExt GwExponent.Streaming.expect
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [prodLaw_update]
  ring

theorem mlExt_vertex (f : (κ → Bool) → ℝ) (x : κ → Bool) : mlExt f (fun i => sgn (x i)) = f x := by
  unfold mlExt GwExponent.Streaming.expect
  have hone : prodLaw (fun i => sgn (x i)) x = 1 := by
    unfold prodLaw
    exact Finset.prod_eq_one (fun j _ => factor_one_of_eq (x j))
  rw [Finset.sum_eq_single x, hone, one_mul]
  · intro x' _ hne
    obtain ⟨i, hi⟩ : ∃ i, x' i ≠ x i := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    have hz : prodLaw (fun j => sgn (x j)) x' = 0 := by
      unfold prodLaw
      exact Finset.prod_eq_zero (Finset.mem_univ i) (factor_zero_of_ne (x i) (x' i) (Ne.symm hi))
    rw [hz, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

end GwExponent.Algebra
