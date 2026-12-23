-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SgScalar
import GwExponent.Algebra.Defs

/-!
# Sg package 4 (headline): sub-Gaussian bound for biased signs, product form

Source: G2PREC.md sect. 2, Thm SG proof, middle step:
  `E_y exp(<u, x>) = ∏_l (cosh u_l + y_l sinh u_l) ≤ ∏_l exp(y_l u_l + u_l^2/2)`.
Here `E_y` is `mlExt _ y = expect (prodLaw y) _` (Defs.lean), `x_l = sgn (x l)` (Streaming/Defs.lean).

Statements.
* `sg_prod_le` (finite product inequality, `|y l| ≤ 1`).
* `sg_mlExt_exp_eq_prod` (identity, no hypothesis on `y`).
* `sg_mlExt_exp_le` (headline: `E_y exp(Σ u_l x_l) ≤ exp(Σ (y_l u_l + u_l^2/2))`).

Proof plan.
* `sg_prod_le`: `rw [Real.exp_sum]`; `Finset.prod_le_prod` with nonnegativity `(sg_D_pos _ _ (hy l)).le` and `sg_scalar _ _ (hy l)`.
* `sg_mlExt_exp_eq_prod`: `unfold mlExt GwExponent.Streaming.expect GwExponent.Streaming.prodLaw`; rewrite
  `Real.exp (∑ l, u l * sgn (x l)) = ∏ l, Real.exp (u l * sgn (x l))` (`Real.exp_sum`); combine into
  `∑ x, ∏ l, ((1 + y l * sgn (x l)) / 2 * Real.exp (u l * sgn (x l)))` (`Finset.prod_mul_distrib`);
  swap with `Finset.prod_univ_sum` (`∏ i, ∑ j, f i j = ∑ x ∈ Fintype.piFinset (fun _ => univ), ∏ i, f i (x i)`)
  and `Fintype.piFinset_univ`; then for each `l`, `Fintype.sum_bool`, `sgn true = 1`, `sgn false = -1`
  (`simp [GwExponent.Streaming.sgn]`), `Real.cosh_eq`, `Real.sinh_eq`, `Real.exp_neg`-free `ring`.
* `sg_mlExt_exp_le`: `rw [sg_mlExt_exp_eq_prod]; exact sg_prod_le u y hy`.
Vacuity: `y = 0, u = 0` gives `1 ≤ 1`; `u ≠ 0, |y_l| < 1` strict (Remark (ii) of the notes).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar factor bound `cosh u + y sinh u ≤ exp (y u + u²/2)`, multiplied over the slots. -/
theorem sg_prod_le (u y : ι → ℝ) (hy : ∀ l, |y l| ≤ 1) :
    ∏ l, (Real.cosh (u l) + y l * Real.sinh (u l)) ≤ Real.exp (∑ l, (y l * u l + u l ^ 2 / 2)) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun l _ => (sg_D_pos _ _ (hy l)).le)
    (fun l _ => sg_scalar _ _ (hy l))

/-- One slot of the multilinear extension of `x ↦ exp (∑ u_l x_l)`: `E_y e^{u x} = cosh u + y sinh u`. -/
private theorem sg_slot_expect (u y : ℝ) :
    ∑ b : Bool, (1 + y * sgn b) / 2 * Real.exp (u * sgn b)
      = Real.cosh u + y * Real.sinh u := by
  rw [Fintype.sum_bool, Real.cosh_eq, Real.sinh_eq]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, Real.exp_neg]
  ring

theorem sg_mlExt_exp_eq_prod (u y : ι → ℝ) :
    mlExt (fun x : ι → Bool => Real.exp (∑ l, u l * sgn (x l))) y
      = ∏ l, (Real.cosh (u l) + y l * Real.sinh (u l)) := by
  unfold mlExt GwExponent.Streaming.expect GwExponent.Streaming.prodLaw
  have h1 : ∀ x : ι → Bool,
      (∏ j, (1 + y j * sgn (x j)) / 2) * Real.exp (∑ l, u l * sgn (x l))
        = ∏ j, ((1 + y j * sgn (x j)) / 2 * Real.exp (u j * sgn (x j))) := by
    intro x
    rw [Real.exp_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  have h2 : ∑ x : ι → Bool, ∏ j, ((1 + y j * sgn (x j)) / 2 * Real.exp (u j * sgn (x j)))
      = ∏ j, ∑ b : Bool, (1 + y j * sgn b) / 2 * Real.exp (u j * sgn b) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2]
  exact Finset.prod_congr rfl (fun l _ => sg_slot_expect (u l) (y l))

/-- Headline (Lemma H in product form, the finite core of Thm SG). -/
theorem sg_mlExt_exp_le (u y : ι → ℝ) (hy : ∀ l, |y l| ≤ 1) :
    mlExt (fun x : ι → Bool => Real.exp (∑ l, u l * sgn (x l))) y
      ≤ Real.exp (∑ l, (y l * u l + u l ^ 2 / 2)) := by
  rw [sg_mlExt_exp_eq_prod]
  exact sg_prod_le u y hy

end GwExponent.Algebra
