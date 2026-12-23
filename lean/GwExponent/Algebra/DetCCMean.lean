-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs
import GwExponent.Algebra.StrCC
import GwExponent.Algebra.ProdKProd

/-!
# Multilinear extension of the colour-coded product (package `DetCCMean`)

* `mlExt_sgn`: `E_y[sgn xᵢ] = yᵢ`.
* `mlExt_ccLin`: `E_y ⟨a, sgn x⟩_c = ⟨a, y⟩_c`.
* `cc_mlExt`: `F(y) = mlExt (cubeFn (ccExpr l wt a addr d e).toCirc) y = ccPoly l wt a addr d e y`
  (the colour blocks are disjoint, so the expectation of the product over colours factorises).
* `cc_mlExt_zero`: `F(0) = 0` (each product has `2^d ≥ 1` factors, each zero at `y = 0`).

Source: brief of part Det, item 3 (non-vacuity of part Str's `cc_lower_asymp`); the design report sect. 5.

Proof plan.
* `mlExt_sgn`: `mlExt f y = ∑ₓ ∏ⱼ gⱼ(xⱼ)` with `gⱼ b = (1 + yⱼ sgn b)/2 · (if j = i then sgn b else 1)`
  (`Finset.prod_mul_distrib`, `Finset.prod_ite_eq'`); `Finset.prod_univ_sum` (as in `prodLaw_sum_one_aux` of
  SpreadCriteria, with `Fintype.piFinset_univ`) turns it into `∏ⱼ ∑_b gⱼ b`; `∑_b gᵢ b = yᵢ`, `∑_b gⱼ b = 1` (`j ≠ i`)
  (`Fintype.sum_bool`, `sgn`, `ring`); `Finset.prod_eq_single i`.
* `mlExt_ccLin`: linearity of `mlExt` in `f` (`unfold mlExt expect`, `Finset.mul_sum`, `Finset.sum_comm`, as in
  `lev_mlExt_lin`), then `mlExt_sgn`.
* `cc_mlExt`: `cubeFn C x = evalR C (sgn ∘ x)`; `cc_eval` (StrCC) rewrites it as the list sum with `y = sgn ∘ x`
  (`funext`). Induction on `l` (`List.map_cons`, `List.sum_cons`, `mlExt` of a sum / of `const * g` by linearity).
  For one label: `mlExt_prod_of_depOn (range (2^d)) (fun c => univ.filter (fun i => addr i / 2^e = c))` with
  pairwise disjointness (`Finset.disjoint_filter`: a letter has one colour) and `DepOn` of each block form (`DepOn`:
  agreeing on the block gives equal sums, `Finset.sum_congr`, `Finset.mem_filter`); then `mlExt_ccLin`.
* `cc_mlExt_zero`: `cc_mlExt` at `0`; `ccLin a addr e c 0 = 0` (`mul_zero`, `sum_const_zero`); the product over
  `range (2^d)` contains `c = 0` (`Finset.mem_range`, `pow_pos`) so it is `0` (`Finset.prod_eq_zero`); list sum of zeros.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `mlExt` is additive in the function. -/
private lemma ccm_mlExt_add (f g : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x + g x) y = mlExt f y + mlExt g y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- `mlExt` commutes with a constant factor. -/
private lemma ccm_mlExt_const_mul (c : ℝ) (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => c * f x) y = c * mlExt f y := by
  unfold mlExt GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `mlExt` commutes with a finite sum of functions. -/
private lemma ccm_mlExt_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ t ∈ s, f t x) y = ∑ t ∈ s, mlExt (f t) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `mlExt` of a list sum is the list sum of the `mlExt`s (induction on the list). -/
private lemma ccm_mlExt_list {Λ : Type*} (l : List Λ) (G : Λ → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => (l.map (fun θ => G θ x)).sum) y = (l.map (fun θ => mlExt (G θ) y)).sum := by
  induction l with
  | nil => simp [mlExt, GwExponent.Streaming.expect]
  | cons θ l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ccm_mlExt_add, ih]

/-- The multilinear extension of the coordinate sign `x ↦ sgn xᵢ` is the coordinate `yᵢ`: the
product over coordinates factorises, and each coordinate factor sums to `yᵢ` (for `j = i`) or `1`. -/
theorem mlExt_sgn (i : ι) (y : ι → ℝ) : mlExt (fun x => sgn (x i)) y = y i := by
  have h1 : ∀ j : ι, ∑ b : Bool, (1 + y j * sgn b) / 2 * (if j = i then sgn b else 1)
      = if j = i then y i else 1 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j = i
    · subst hj
      simp [sgn]
      ring
    · simp [hj, sgn]
      ring
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => (1 + y j * sgn b) / 2 * (if j = i then sgn b else 1))
  simp only [h1, Fintype.piFinset_univ] at h2
  have h3 : ∀ x : ι → Bool,
      ∏ j, (1 + y j * sgn (x j)) / 2 * (if j = i then sgn (x j) else 1)
        = prodLaw y x * sgn (x i) := by
    intro x
    rw [Finset.prod_mul_distrib]
    simp [prodLaw]
  have h5 : ∏ j : ι, (if j = i then y i else 1) = y i := by simp
  unfold mlExt GwExponent.Streaming.expect
  rw [← h5, h2]
  exact Finset.sum_congr rfl fun x _ => (h3 x).symm

theorem mlExt_ccLin (a : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) (y : ι → ℝ) :
    mlExt (fun x => ccLin a addr e c (fun i => sgn (x i))) y = ccLin a addr e c y := by
  unfold ccLin
  rw [ccm_mlExt_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ccm_mlExt_const_mul, mlExt_sgn]

theorem cc_mlExt {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ)
    (y : ι → ℝ) :
    mlExt (cubeFn (ccExpr l wt a addr d e).toCirc) y = ccPoly l wt a addr d e y := by
  have hcube : ∀ x : ι → Bool, cubeFn (ccExpr l wt a addr d e).toCirc x
      = (l.map (fun θ => wt θ * ∏ c ∈ Finset.range (2 ^ d),
          ∑ i ∈ Finset.univ.filter (fun i => addr i / 2 ^ e = c), a θ i * sgn (x i))).sum :=
    fun x => cc_eval l wt a addr d e (fun i => sgn (x i))
  have hfun : cubeFn (ccExpr l wt a addr d e).toCirc
      = fun x => (l.map (fun θ => (fun θ x => wt θ * ∏ c ∈ Finset.range (2 ^ d),
          ∑ i ∈ Finset.univ.filter (fun i => addr i / 2 ^ e = c), a θ i * sgn (x i)) θ x)).sum :=
    funext hcube
  rw [hfun, ccm_mlExt_list]
  unfold ccPoly
  refine congrArg List.sum (List.map_congr_left fun θ _ => ?_)
  rw [ccm_mlExt_const_mul]
  congr 1
  have hdisj : (Finset.range (2 ^ d) : Set ℕ).PairwiseDisjoint
      (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c)) := by
    intro c _ c' _ hcc'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter] at hi hi'
    exact hcc' (hi.2.symm.trans hi'.2)
  have hg : ∀ c ∈ Finset.range (2 ^ d), DepOn (Finset.univ.filter (fun i => addr i / 2 ^ e = c))
      (fun x => ∑ i ∈ Finset.univ.filter (fun i => addr i / 2 ^ e = c), a θ i * sgn (x i)) :=
    fun c _ x x' hx => Finset.sum_congr rfl fun i hi => by rw [hx i hi]
  rw [mlExt_prod_of_depOn (Finset.range (2 ^ d)) (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c))
    hdisj (fun c x => ∑ i ∈ Finset.univ.filter (fun i => addr i / 2 ^ e = c), a θ i * sgn (x i)) hg y]
  exact Finset.prod_congr rfl fun c _ => mlExt_ccLin (a θ) addr e c y

theorem cc_mlExt_zero {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    mlExt (cubeFn (ccExpr l wt a addr d e).toCirc) 0 = 0 := by
  rw [cc_mlExt]
  have hz : ∀ θ : Λ, ∏ c ∈ Finset.range (2 ^ d), ccLin (a θ) addr e c 0 = 0 := fun θ =>
    Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (pow_pos (by norm_num) d)) (by simp [ccLin])
  simp [ccPoly, hz]

end GwExponent.Algebra
