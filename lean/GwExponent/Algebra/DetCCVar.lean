-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetCCMean
import GwExponent.Algebra.DetSpreadAux

/-!
# Null variance of the colour-coded product (package `DetCCVar`)

* `expect_sgn_mul`: `E₀[sgn xᵢ sgn xⱼ] = [i = j]`.
* `null_ccLin_mul`: `E₀[⟨a, sgn x⟩_c ⟨b, sgn x⟩_c] = ⟨a, b⟩_c`.
* `cc_nullVar`: `nullVar (cubeFn (ccExpr l wt a addr d e).toCirc) = ccVar l wt a addr d e`
  `= ∑_{θ,θ' ∈ l} wt θ wt θ' ∏_{c < 2^d} ⟨a_θ, a_θ'⟩_c`.

Source: brief of part Det, item 3.

Proof plan.
* `expect_sgn_mul`: `i = j`: `sgn b ^ 2 = 1` (`sgn`, `split_ifs`, `norm_num`), `∑ nullLaw = 1` (`prodLaw_sum_one`).
  `i ≠ j`: `mlExt_prod_of_depOn` with the blocks `{i}`, `{j}` (index type `Bool` or `Fin 2`, disjoint singletons,
  `DepOn {i} (fun x => sgn (x i))`) gives `mlExt (sgn_i · sgn_j) 0 = (mlExt sgn_i 0)(mlExt sgn_j 0) = 0 · 0`
  (`mlExt_sgn`); `nullLaw = prodLaw 0` (`mlExt_zero_eq_expect_null`-style `rfl`).
* `null_ccLin_mul`: expand the product of the two sums (`Finset.sum_mul_sum`), linearity of `expect`, then
  `expect_sgn_mul` and `Finset.sum_ite_eq`.
* `cc_nullVar`: `nullVar f = E₀ f² - (E₀ f)²`; `E₀ f = mlExt f 0 = 0` (`cc_mlExt_zero`). `f x = ccPoly … (sgn ∘ x)`
  (`cubeFn`, `cc_eval`, `ccPoly`, `ccLin`); `f² = ∑_{θ,θ'} wt wt' ∏_c (L_{θ,c} L_{θ',c})` (`List.sum_map_mul_left/right`
  or convert both list sums to `Finset`-free double list sums, `Finset.prod_mul_distrib`); linearity of `expect` over the
  double list sum (induction on `l`); `mlExt_prod_of_depOn` on the colour blocks with factors `L_{θ,c} L_{θ',c}`
  (`DepOn` of a product of two block functions); `null_ccLin_mul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `expect` is additive in the function. -/
private lemma dcv_expect_add (P : (ι → Bool) → ℝ) (f g : (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => f x + g x) = GwExponent.Streaming.expect P f + GwExponent.Streaming.expect P g := by
  unfold GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- `expect` commutes with a constant factor. -/
private lemma dcv_expect_const_mul (P : (ι → Bool) → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => c * f x) = c * GwExponent.Streaming.expect P f := by
  unfold GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `expect` commutes with a finite sum of functions. -/
private lemma dcv_expect_sum {κ : Type*} (P : (ι → Bool) → ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, GwExponent.Streaming.expect P (g k) := by
  unfold GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `expect` commutes with a list sum (induction on the list). -/
private lemma dcv_expect_list {Λ : Type*} (P : (ι → Bool) → ℝ) (l : List Λ) (G : Λ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => (l.map (fun θ => G θ x)).sum) = (l.map (fun θ => GwExponent.Streaming.expect P (G θ))).sum := by
  induction l with
  | nil => simp [GwExponent.Streaming.expect]
  | cons θ l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dcv_expect_add, ih]

/-- Square of a list sum as a double list sum of products. -/
private lemma dcv_sq_list {Λ : Type*} (l : List Λ) (f : Λ → ℝ) :
    (l.map f).sum ^ 2 = (l.map (fun θ => (l.map (fun θ' => f θ * f θ')).sum)).sum := by
  rw [sq, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro θ _
  rw [List.sum_map_mul_left]

/-- Squared list sum under `expect`: the double list sum of pairwise expectations. -/
private lemma dcv_expect_sq_list {Λ : Type*} (P : (ι → Bool) → ℝ) (l : List Λ) (G : Λ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => (l.map (fun θ => G θ x)).sum ^ 2) =
      (l.map (fun θ => (l.map (fun θ' => GwExponent.Streaming.expect P (fun x => G θ x * G θ' x))).sum)).sum := by
  have h1 : ∀ x, (l.map (fun θ => G θ x)).sum ^ 2 =
      (l.map (fun θ => (l.map (fun θ' => G θ x * G θ' x)).sum)).sum :=
    fun x => dcv_sq_list l (fun θ => G θ x)
  simp only [h1, dcv_expect_list]

/-- The coordinate-block inner product `⟨a, sgn x⟩_c` depends only on the letters of colour `c`. -/
private lemma dcv_depOn_ccLin (a : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) :
    DepOn (Finset.univ.filter (fun i => addr i / 2 ^ e = c)) (fun x => ccLin a addr e c (fun i => sgn (x i))) := by
  intro x x' h
  unfold ccLin
  exact Finset.sum_congr rfl fun i hi => by simp [h i hi]

/-- Second moment of two signs under the fair law: `E₀[sgn xᵢ sgn xⱼ] = [i = j]`. -/
theorem expect_sgn_mul (i j : ι) :
    expect nullLaw (fun x => sgn (x i) * sgn (x j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    subst hij
    have hone : ∀ x : ι → Bool, sgn (x i) * sgn (x i) = 1 := by
      intro x
      cases x i <;> norm_num [sgn]
    simp only [hone]
    unfold GwExponent.Streaming.expect
    simp only [mul_one]
    exact prodLaw_sum_one (fun _ : ι => (0 : ℝ))
  · rw [if_neg hij]
    have hdisj : (({i, j} : Finset ι) : Set ι).PairwiseDisjoint (fun t => ({t} : Finset ι)) := by
      intro a _ b _ hab
      exact Finset.disjoint_singleton.2 hab
    have hdep : ∀ t ∈ ({i, j} : Finset ι), DepOn ({t} : Finset ι) (fun x => sgn (x t)) := by
      intro t _ x x' h
      simp only [h t (Finset.mem_singleton_self t)]
    have hm := mlExt_prod_of_depOn ({i, j} : Finset ι) (fun t => ({t} : Finset ι)) hdisj
      (fun t x => sgn (x t)) hdep 0
    simp only [Finset.prod_pair hij, mlExt_sgn, Pi.zero_apply] at hm
    rw [← mlExt_zero_eq_expect_null, hm]
    ring

theorem null_ccLin_mul (a b : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) :
    expect nullLaw (fun x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) =
      ccLin a addr e c b := by
  have key : ∀ i j : ι, expect nullLaw (fun x => a i * sgn (x i) * (b j * sgn (x j))) =
      a i * b j * (if i = j then 1 else 0) := by
    intro i j
    have hfun : (fun x : ι → Bool => a i * sgn (x i) * (b j * sgn (x j))) =
        fun x => (a i * b j) * (sgn (x i) * sgn (x j)) := by
      funext x
      ring
    rw [hfun, dcv_expect_const_mul, expect_sgn_mul]
  unfold ccLin
  simp only [Finset.sum_mul_sum, dcv_expect_sum, key]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hi]

/-- Null mean of the colour-coded product is zero (`F(0) = 0` and `F(0) = E₀ f`). -/
private lemma dcv_expect_cc_zero {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    expect nullLaw (cubeFn (ccExpr l wt a addr d e).toCirc) = 0 := by
  rw [← mlExt_zero_eq_expect_null, cc_mlExt_zero]

/-- Null second moment of one pair of labels: `E₀[(wt θ ∏_c ⟨a_θ, sgn x⟩_c) (wt θ' ∏_c ⟨a_θ', sgn x⟩_c)]
= wt θ wt θ' ∏_c ⟨a_θ, a_θ'⟩_c` (the colour blocks are disjoint and factorise under `E₀`). -/
private lemma dcv_expect_pair (wt : ℝ) (wt' : ℝ) (a b : ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    expect nullLaw (fun x => (wt * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c (fun i => sgn (x i))) *
        (wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin b addr e c (fun i => sgn (x i)))) =
      wt * wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c b := by
  have hsplit : ∀ x : ι → Bool, (wt * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c (fun i => sgn (x i))) *
      (wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin b addr e c (fun i => sgn (x i))) =
      (wt * wt') * ∏ c ∈ Finset.range (2 ^ d),
        (ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) := by
    intro x
    rw [Finset.prod_mul_distrib]
    ring
  have hdisj : ((Finset.range (2 ^ d) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c)) := by
    intro c _ c' _ hcc'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter] at hi hi'
    exact hcc' (hi.2.symm.trans hi'.2)
  have hdep : ∀ c ∈ Finset.range (2 ^ d), DepOn (Finset.univ.filter (fun i => addr i / 2 ^ e = c))
      (fun x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) :=
    fun c _ x x' h => congrArg₂ (· * ·) (dcv_depOn_ccLin a addr e c x x' h) (dcv_depOn_ccLin b addr e c x x' h)
  simp only [hsplit]
  rw [dcv_expect_const_mul, ← mlExt_zero_eq_expect_null,
    mlExt_prod_of_depOn (Finset.range (2 ^ d)) (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c))
      hdisj (fun c x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) hdep 0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [mlExt_zero_eq_expect_null]
  exact null_ccLin_mul a b addr e c

theorem cc_nullVar {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    nullVar (cubeFn (ccExpr l wt a addr d e).toCirc) = ccVar l wt a addr d e := by
  have hpt : ∀ x : ι → Bool, cubeFn (ccExpr l wt a addr d e).toCirc x =
      (l.map (fun θ => wt θ * ∏ c ∈ Finset.range (2 ^ d), ccLin (a θ) addr e c (fun i => sgn (x i)))).sum :=
    fun x => cc_eval l wt a addr d e (fun i => sgn (x i))
  unfold nullVar
  rw [dcv_expect_cc_zero]
  simp only [hpt, dcv_expect_sq_list, dcv_expect_pair, ccVar, sub_zero, zero_pow two_ne_zero]

end GwExponent.Algebra
