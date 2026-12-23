-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs
import GwExponent.Algebra.LikelihoodRatio

/-!
# Likelihood-ratio form of the multilinear extension; block likelihood ratios (package `ProdLR`)

* `E_y Z = E₀[Z · L(y)]` with `L(y) = lrFun y = ∏ᵢ (1 + yᵢ sgn xᵢ)`, for every real `y` (no `|y| ≤ 1` needed:
  `prodLaw y x = nullLaw x · lrFun y x` is an identity).
* `L_B = blockLR y B` depends only on `B`, `E₀ L_B = 1`, `E₀ (L_B - 1)² = blockChi2 y B`.
* `L(y) = L_U · L_{Uᶜ}`, and `L_{⋃ B_t} = ∏_t L_{B_t}` for pairwise disjoint blocks.
* Cauchy-Schwarz under the fair law.
Source: ATTACK2.md sect. 1.1, proof of Prop 1.1 (first and last lines).

Proof plan.
1. `mlExt_eq_null_lr`: unfold `mlExt`, `expect`, `prodLaw`, `nullLaw`, `lrFun`; per `x`:
   `∏ (1 + y sgn)/2 = ∏ (1 + 0)/2 · ∏ (1 + y sgn)` (`Finset.prod_mul_distrib`, `Finset.prod_div_distrib`; `ring`).
2. `blockLR_depOn`: unfold, `Finset.prod_congr` with the agreement on `B`.
3. `mlExt_blockLR`, `mlExt_blockLR_sub_sq`: `blockLR y B = lrFun y'` with `y' i = if i ∈ B then y i else 0`
   (`Finset.prod_ite_mem`-style: factors outside `B` are `1`; `Finset.prod_filter`/`Finset.prod_subset`).
   Then `mlExt_lrFun` at `0` gives `1`, and `E₀ (L - 1)² = E₀ L² - 2 E₀ L + 1 = nullVar (lrFun y')`
   (unfold `nullVar`; linearity of `mlExt`), `nullVar_lrFun`: `∏ᵢ (1 + y'ᵢ²) - 1 = ∏_{i ∈ B} (1 + yᵢ²) - 1`.
4. `lrFun_eq_blockLR_mul`: `Finset.prod_mul_prod_compl` (`univ = U ∪ Uᶜ`).
5. `blockLR_biUnion`: `Finset.prod_biUnion` (pairwise disjointness).
6. `null_cs`: `nullLaw x ≥ 0`; weighted Cauchy-Schwarz `(∑ w f g)² ≤ (∑ w f²)(∑ w g²)`
   (`Finset.inner_mul_le_norm_mul_norm` on `√w f`, `√w g`, or `Finset.sum_mul_sq_le_sq_mul_sq`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- `mlExt f 0` is the expectation of `f` under the fair law `nullLaw`. -/
private lemma mlExt_zero_eq_expect (f : (ι → Bool) → ℝ) : mlExt f 0 = GwExponent.Streaming.expect nullLaw f := rfl

/-- Product of a block-supported factor: `∏ᵢ (if i ∈ B then f i else 1) = ∏_{i ∈ B} f i`. -/
private lemma prod_ite_block (B : Finset ι) (f : ι → ℝ) :
    ∏ i, (if i ∈ B then f i else 1) = ∏ i ∈ B, f i := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The block likelihood ratio is the likelihood ratio with the means outside `B` set to `0`. -/
private lemma blockLR_eq_lrFun (y : ι → ℝ) (B : Finset ι) :
    blockLR y B = lrFun (fun i => if i ∈ B then y i else 0) := by
  funext x
  unfold blockLR lrFun
  calc ∏ j ∈ B, (1 + y j * sgn (x j))
      = ∏ i, (if i ∈ B then 1 + y i * sgn (x i) else 1) :=
        (prod_ite_block B (fun i => 1 + y i * sgn (x i))).symm
    _ = ∏ i, (1 + (if i ∈ B then y i else 0) * sgn (x i)) :=
        Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [hi]

/-- Multilinear extension is linear in the integrand: `E[(f - 1)²] = E[f²] - 2 E[f] + E[1]`. -/
private lemma expect_sub_one_sq (P f : (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => (f x - 1) ^ 2) =
      GwExponent.Streaming.expect P (fun x => f x ^ 2) - 2 * GwExponent.Streaming.expect P f + GwExponent.Streaming.expect P (fun _ => 1) := by
  unfold GwExponent.Streaming.expect
  have h : ∀ x, P x * (f x - 1) ^ 2 = P x * f x ^ 2 - 2 * (P x * f x) + P x * 1 :=
    fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The constant `1` has multilinear extension `1`. -/
private lemma mlExt_one : mlExt (fun _ : ι → Bool => (1 : ℝ)) 0 = 1 := by
  have hfun : (fun _ : ι → Bool => (1 : ℝ)) = lrFun (0 : ι → ℝ) := by
    funext x
    simp [lrFun]
  rw [hfun, mlExt_lrFun]
  simp

theorem mlExt_eq_null_lr (Z : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt Z y = mlExt (fun x => Z x * lrFun y x) 0 := by
  have h : ∀ x : ι → Bool, prodLaw y x = prodLaw (0 : ι → ℝ) x * lrFun y x := by
    intro x
    unfold prodLaw lrFun
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply]
    ring
  unfold mlExt GwExponent.Streaming.expect
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x]
  ring

theorem blockLR_depOn (y : ι → ℝ) (B : Finset ι) : DepOn B (blockLR y B) := by
  intro x x' hx
  unfold blockLR
  exact Finset.prod_congr rfl fun i hi => by rw [hx i hi]

theorem mlExt_blockLR (y : ι → ℝ) (B : Finset ι) : mlExt (blockLR y B) 0 = 1 := by
  rw [blockLR_eq_lrFun y B, mlExt_lrFun]
  simp

theorem mlExt_blockLR_sub_sq (y : ι → ℝ) (B : Finset ι) :
    mlExt (fun x => (blockLR y B x - 1) ^ 2) 0 = blockChi2 y B := by
  -- second moment of the block likelihood ratio, via the variance of its `lrFun` form
  have hL : blockLR y B = lrFun (fun i => if i ∈ B then y i else 0) := blockLR_eq_lrFun y B
  have h0 : mlExt (lrFun (fun i => if i ∈ B then y i else 0)) 0 = 1 := by
    rw [← hL]
    exact mlExt_blockLR y B
  have hv : nullVar (lrFun (fun i => if i ∈ B then y i else 0)) =
      mlExt (fun x => lrFun (fun i => if i ∈ B then y i else 0) x ^ 2) 0 -
        (mlExt (lrFun (fun i => if i ∈ B then y i else 0)) 0) ^ 2 := rfl
  have hnv := nullVar_lrFun (fun i => if i ∈ B then y i else 0)
  have hprod : ∏ i, (1 + (fun i => if i ∈ B then y i else 0) i ^ 2) = ∏ i ∈ B, (1 + y i ^ 2) := by
    calc ∏ i, (1 + (fun i => if i ∈ B then y i else 0) i ^ 2)
        = ∏ i, (if i ∈ B then 1 + y i ^ 2 else 1) :=
          Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [hi]
      _ = ∏ i ∈ B, (1 + y i ^ 2) := prod_ite_block B (fun i => 1 + y i ^ 2)
  have hsq : mlExt (fun x => blockLR y B x ^ 2) 0 = ∏ i ∈ B, (1 + y i ^ 2) := by
    rw [hL]
    rw [h0] at hv
    linarith [hv, hnv, hprod]
  have hsub : mlExt (fun x => (blockLR y B x - 1) ^ 2) 0 =
      mlExt (fun x => blockLR y B x ^ 2) 0 - 2 * mlExt (blockLR y B) 0 + mlExt (fun _ => 1) 0 :=
    expect_sub_one_sq (prodLaw 0) (blockLR y B)
  rw [hsub, hsq, mlExt_blockLR, mlExt_one]
  unfold blockChi2
  ring

theorem lrFun_eq_blockLR_mul (y : ι → ℝ) (U : Finset ι) (x : ι → Bool) :
    lrFun y x = blockLR y U x * blockLR y Uᶜ x := by
  unfold blockLR lrFun
  exact (Finset.prod_mul_prod_compl U _).symm

theorem blockLR_biUnion (y : ι → ℝ) (s : Finset κ) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (x : ι → Bool) :
    blockLR y (s.biUnion B) x = ∏ t ∈ s, blockLR y (B t) x := by
  unfold blockLR
  rw [Finset.prod_biUnion hdisj]

/-- The fair law has nonnegative weights. -/
private lemma nullLaw_nonneg (x : ι → Bool) : 0 ≤ nullLaw x := by
  unfold nullLaw prodLaw
  exact Finset.prod_nonneg fun j _ => by norm_num

theorem null_cs (f g : (ι → Bool) → ℝ) :
    mlExt (fun x => f x * g x) 0 ^ 2 ≤ mlExt (fun x => f x ^ 2) 0 * mlExt (fun x => g x ^ 2) 0 := by
  have hL : mlExt (fun x => f x * g x) 0 =
      ∑ x, Real.sqrt (nullLaw x) * f x * (Real.sqrt (nullLaw x) * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    show nullLaw x * (f x * g x) = _
    calc nullLaw x * (f x * g x)
        = (Real.sqrt (nullLaw x) * Real.sqrt (nullLaw x)) * (f x * g x) := by
          rw [Real.mul_self_sqrt (nullLaw_nonneg x)]
      _ = _ := by ring
  have hf : mlExt (fun x => f x ^ 2) 0 = ∑ x, (Real.sqrt (nullLaw x) * f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    show nullLaw x * f x ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (nullLaw_nonneg x)]
  have hg : mlExt (fun x => g x ^ 2) 0 = ∑ x, (Real.sqrt (nullLaw x) * g x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    show nullLaw x * g x ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (nullLaw_nonneg x)]
  rw [hL, hf, hg]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (nullLaw x) * f x)
    (fun x => Real.sqrt (nullLaw x) * g x)

end GwExponent.Algebra
