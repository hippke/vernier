-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenTower
import GwExponent.Algebra.ProdKProd

/-!
# Algebra of slices and partial expectations (package `TenPatch`)

Elementary facts used by `TenSpanMem` and `TenTensor`:
* `ten_mlExt_const`, `ten_mlExt_add`, `ten_mlExt_smul`: `mlExt` is affine-linear in the integrand, constants have
  expectation equal to the constant (any real `y`).
* `pE_add`, `pE_smul`, `pE_zero`: `pE B y` is linear.
* `tSlice_mul_depOn` and `pE_mul_depOn`: if `a` depends only on `B` and `b` only on `Bᶜ`, then
  `tSlice B (a b) x = b x • a` and `pE B y (a b) = (mlExt a y) • b`.
* `ten_null_mono`: the null expectation is monotone (nonnegative weights).
Source: DETQ.md sect. 1, proof of Thm T (b) (independence of the rows).

Proof plan.
* `ten_mlExt_const`: unfold `mlExt`, `expect`; `← Finset.sum_mul` and `ten_prodLaw_sum_one`.
* `ten_mlExt_add`, `ten_mlExt_smul`: unfold, `Finset.sum_add_distrib`, `Finset.mul_sum`, `ring` termwise
  (as `fi_mlExt_add`, `fi_mlExt_smul` in `ProdFI`, private there).
* `pE_*`: `funext x`; unfold `pE`, `tSlice`; the integrands are pointwise sums/multiples; the `mlExt` lemmas above.
* `tSlice_mul_depOn`: `funext z`; `patch B z x` agrees with `z` on `B` (so `a (patch B z x) = a z` by `ha`, using
  `simp [patch, hi]` for `i ∈ B`) and with `x` on `Bᶜ` (so `b (patch B z x) = b x` by `hb`, `Finset.mem_compl`); `ring`.
* `pE_mul_depOn`: `funext x`; `tSlice_mul_depOn` and `ten_mlExt_smul` (the factor `b x` is a constant in `z`).
* `ten_null_mono`: unfold `mlExt`, `expect`; `Finset.sum_le_sum` with `prodLaw 0 x ≥ 0` (`Finset.prod_nonneg`,
  each factor `(1 + 0 · sgn)/2 = 1/2`) and `mul_le_mul_of_nonneg_left`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ten_mlExt_const (c : ℝ) (y : ι → ℝ) : mlExt (fun _ : ι → Bool => c) y = c := by
  unfold mlExt Streaming.expect
  simp only
  rw [← Finset.sum_mul, ten_prodLaw_sum_one, one_mul]

theorem ten_mlExt_add (f g : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x + g x) y = mlExt f y + mlExt g y := by
  unfold mlExt Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

theorem ten_mlExt_smul (a : ℝ) (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => a * f x) y = a * mlExt f y := by
  unfold mlExt Streaming.expect
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem pE_add (B : Finset ι) (y : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    pE B y (f + g) = pE B y f + pE B y g := by
  funext x
  simp only [pE, Pi.add_apply]
  exact ten_mlExt_add _ _ y

theorem pE_smul (B : Finset ι) (y : ι → ℝ) (a : ℝ) (f : (ι → Bool) → ℝ) :
    pE B y (a • f) = a • pE B y f := by
  funext x
  simp only [pE, Pi.smul_apply, smul_eq_mul]
  exact ten_mlExt_smul _ _ y

theorem pE_zero (B : Finset ι) (y : ι → ℝ) : pE B y (0 : (ι → Bool) → ℝ) = 0 := by
  funext x
  simp [pE, mlExt, Streaming.expect, tSlice]

theorem tSlice_mul_depOn {B : Finset ι} {a b : (ι → Bool) → ℝ} (ha : DepOn B a) (hb : DepOn Bᶜ b)
    (x : ι → Bool) : tSlice B (fun x' => a x' * b x') x = b x • a := by
  funext z
  have h1 : a (patch B z x) = a z := by
    apply ha
    intro i hi
    simp [patch, hi]
  have h2 : b (patch B z x) = b x := by
    apply hb
    intro i hi
    simp [patch, Finset.mem_compl.mp hi]
  simp only [tSlice, Pi.smul_apply, smul_eq_mul, h1, h2]
  ring

theorem pE_mul_depOn {B : Finset ι} {a b : (ι → Bool) → ℝ} (ha : DepOn B a) (hb : DepOn Bᶜ b) (y : ι → ℝ) :
    pE B y (fun x' => a x' * b x') = mlExt a y • b := by
  funext x
  have h : tSlice B (fun x' => a x' * b x') x = fun z => b x * a z := by
    rw [tSlice_mul_depOn ha hb x]
    funext z
    simp [smul_eq_mul, mul_comm]
  simp only [pE, Pi.smul_apply, smul_eq_mul]
  rw [h, ten_mlExt_smul]
  ring

theorem ten_null_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : mlExt f 0 ≤ mlExt g 0 := by
  unfold mlExt Streaming.expect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) ?_
  unfold prodLaw
  refine Finset.prod_nonneg fun j _ => ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  norm_num

end GwExponent.Algebra
