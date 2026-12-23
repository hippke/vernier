-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs

/-!
# Lemma 1 (Schur splits) with fractional weights, coordinate form (package `SrSchur`)

Source: BLOCKSYS.md sect. 2, Lemma 1 (i), (iii) (the general fractional partition of unity; Thm 2 uses the 0/1 case,
which is formalised in size form in `SrDecomp`). Coordinates `α` (any finite type: words), data `P` (any finite
type), weights `wt p a ∈ [0, 1]`.
* `sr_schur_sum` (i): if `∑_p wt p a = 1` for all `a`, then `∑_p wt p a · x a = x a`.
* `sr_schur_bessel` (iii, stronger form): if `wt ≥ 0` and `∑_p wt p a ≤ 1`, then
  `∑_p ‖wt_p ⊙ x‖² ≤ ‖x‖²`.
* `sr_schur_class` (iii, class form): if moreover the data of a class `κ ⊆ P` all have the same restricted norm
  (`‖wt_p ⊙ x‖² = ‖wt_{p0} ⊙ x‖²` for `p ∈ κ`; this is Lemma 1 (ii) for symmetric `x`), then
  `|κ| ‖wt_{p0} ⊙ x‖² ≤ ‖x‖²`, i.e. `sqrt(ω) ‖D_π x‖ ≤ ‖x‖`.
Equivariance (ii) itself is not needed in the size form (see `SrDecomp`: class constancy is an exact count).

Proof plan.
* `sr_schur_sum`: `← Finset.sum_mul`, `h1 a`, `one_mul`.
* `sr_schur_bessel`: `Finset.sum_comm`; termwise `∑_p (wt p a x a)² = x a² ∑_p wt p a² ≤ x a² (∑_p wt p a)² ≤ x a²`
  (`mul_pow`, `Finset.sum_mul`; `∑ w² ≤ (∑ w)²` for `w ≥ 0`: `Finset.sum_sq_le_sq_sum_of_nonneg` or
  `Finset.inner_mul_le_norm_mul_norm`-free: `sq_sum ≥ sum_sq` by expanding; `(∑ w)² ≤ 1` from `0 ≤ ∑ w ≤ 1`).
* `sr_schur_class`: `∑_{p ∈ κ} = |κ| · ‖wt_{p0} ⊙ x‖²` (`Finset.sum_congr`, `Finset.sum_const`, `nsmul_eq_mul`),
  `≤ ∑_{p} ` (`Finset.sum_le_sum_of_subset_of_nonneg`, `sq_nonneg`), then `sr_schur_bessel`.
-/

open Finset

namespace GwExponent.Algebra

theorem sr_schur_sum {α P : Type*} [Fintype α] [Fintype P] (wt : P → α → ℝ) (h1 : ∀ a, ∑ p, wt p a = 1)
    (x : α → ℝ) (a : α) : ∑ p, wt p a * x a = x a := by
  rw [← Finset.sum_mul, h1 a, one_mul]

theorem sr_schur_bessel {α P : Type*} [Fintype α] [Fintype P] (wt : P → α → ℝ) (h0 : ∀ p a, 0 ≤ wt p a)
    (h1 : ∀ a, ∑ p, wt p a ≤ 1) (x : α → ℝ) :
    ∑ p, ∑ a, (wt p a * x a) ^ 2 ≤ ∑ a, x a ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  -- termwise: `∑_p w_p² ≤ (∑_p w_p)² ≤ 1` for `w ≥ 0`, `∑ w ≤ 1`
  have hsq : ∑ p, wt p a ^ 2 ≤ (∑ p, wt p a) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => h0 p a
  have hS0 : 0 ≤ ∑ p, wt p a := Finset.sum_nonneg fun p _ => h0 p a
  have hS2 : (∑ p, wt p a) ^ 2 ≤ 1 := by nlinarith [h1 a]
  simp_rw [mul_pow, ← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (le_trans hsq hS2)

theorem sr_schur_class {α P : Type*} [Fintype α] [Fintype P] [DecidableEq P] (wt : P → α → ℝ)
    (h0 : ∀ p a, 0 ≤ wt p a) (h1 : ∀ a, ∑ p, wt p a ≤ 1) (x : α → ℝ) (κ : Finset P) (p0 : P)
    (hκ : ∀ p ∈ κ, ∑ a, (wt p a * x a) ^ 2 = ∑ a, (wt p0 a * x a) ^ 2) :
    (κ.card : ℝ) * ∑ a, (wt p0 a * x a) ^ 2 ≤ ∑ a, x a ^ 2 := by
  have hk : ∑ p ∈ κ, ∑ a, (wt p a * x a) ^ 2 = (κ.card : ℝ) * ∑ a, (wt p0 a * x a) ^ 2 := by
    rw [Finset.sum_congr rfl hκ, Finset.sum_const, nsmul_eq_mul]
  have hsub : ∑ p ∈ κ, ∑ a, (wt p a * x a) ^ 2 ≤ ∑ p, ∑ a, (wt p a * x a) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ κ)
      fun p _ _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [← hk]
  exact le_trans hsub (sr_schur_bessel wt h0 h1 x)

end GwExponent.Algebra
