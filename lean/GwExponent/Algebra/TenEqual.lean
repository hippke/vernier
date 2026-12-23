-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenPatch
import GwExponent.Algebra.ProdBlock

/-!
# Equality case of Theorem T (package `TenEqual`)

Representer form (no projections). Suppose `g r ∈ W r` represents the biased expectation on row `r`:
`E_y ψ = E₀[g_r ψ]` for every `ψ ∈ W r` (this is `g_r = Π_{W_r} L^{(r)}` of the notes; it exists by Riesz in the
finite-dimensional space `W r`, not formalised). Put `e r = E₀ g_r² - 1`. Then, with `1 ∈ W r` and `W r` depending only
on the pairwise disjoint classes `C r`:
* `ten_rep_rowBound`: `e r ≥ 0` and `RowBound (W r) y (e r)` (DETQ Thm T (a): `e_r` is an admissible row constant);
* `ten_rep_min`: every admissible `e' ≥ 0` has `e r ≤ e'` (so `e r` is the best row constant, the sup of Thm T (a));
* `ten_rep_equal`: `Ψ = ∏_{r ∈ s} g_r` is a tensor piece with `(E_y Ψ - E₀ Ψ)² = Var₀ Ψ · (∏ (1 + e r) - 1)`
  (DETQ Thm T (c): Theorem T is attained).
* `ten_rep_full`: the representer exists for the full row space: if `blockLR y (C r) ∈ W r`, it is a representer, with
  `e r = blockChi2 y (C r) = ∏_{i ∈ C r}(1 + yᵢ²) - 1`.
Source: DETQ.md sect. 1, Thm T (a), (c). Checked numerically (`check_tensor`: equality relative gap `1e-11`).

Proof plan.
* `ten_rep_rowBound`: `E₀ g = E₀[g · 1] = E_y 1 = 1` (`hrep` at `ψ = 1`, `ten_mlExt_const`); so
  `e = E₀ g² - (E₀ g)² = nullVar g ≥ 0` (`nullVar_nonneg`). For `ψ ∈ W r`:
  `E_y ψ - E₀ ψ = E₀[(g - 1)(ψ - E₀ ψ)]` (expand with `ten_mlExt_add`, `ten_mlExt_smul`, `ten_mlExt_const`, `E₀ g = 1`),
  then `null_cs` (ProdLR): square `≤ E₀ (g - 1)² · E₀ (ψ - E₀ ψ)² = nullVar g · nullVar ψ` (expand, `ring`).
* `ten_rep_min`: apply `RowBound (W r) y e'` to `φ = g r`: response `E₀ g² - 1 = e r`, `nullVar g = e r`, so
  `e r² ≤ e' e r`; if `e r = 0` use `he'`, else divide by `e r > 0` (`le_of_mul_le_mul_right`, `nlinarith`).
* `ten_rep_equal`: membership by `Submodule.subset_span` (witness `g`). `mlExt_prod_of_depOn` (ProdKProd) for `Ψ`
  and for `Ψ² = ∏ g_r²` (`Finset.prod_pow`, `DepOn` of squares), at `y` and at `0`:
  `E_y Ψ = ∏ E_y g_r = ∏ E₀ g_r² = ∏ (1 + e r) =: P` (`hrep` at `ψ = g r`), `E₀ Ψ = ∏ E₀ g_r = 1`, `E₀ Ψ² = P`;
  so `nullVar Ψ = P - 1` and both sides are `(P - 1)²` (`ring`).
* `ten_rep_full`: for `ψ` depending only on `C r`: `mlExt_eq_null_blocks` (ProdBlock) with the singleton family
  `{r}` gives `E_y ψ = E₀[ψ · L_{C r}]` (`Finset.prod_singleton`, `mul_comm`); `e r`: `mlExt_blockLR_sub_sq`
  and `mlExt_blockLR` give `E₀ L² - 1 = blockChi2` (expand `(L - 1)²`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- Variance as a multilinear extension: `nullVar f = E₀ f² - (E₀ f)²`. -/
private lemma ten_eq_nullVar (f : (ι → Bool) → ℝ) :
    nullVar f = mlExt (fun x => f x ^ 2) 0 - (mlExt f 0) ^ 2 := rfl

/-- Expansion of a shifted square under the fair law: `E₀[(f - a)²] = E₀ f² - 2a E₀ f + a²`. -/
private lemma ten_mlExt_sub_sq (f : (ι → Bool) → ℝ) (a : ℝ) :
    mlExt (fun x => (f x - a) ^ 2) 0 = mlExt (fun x => f x ^ 2) 0 - 2 * a * mlExt f 0 + a ^ 2 := by
  unfold mlExt Streaming.expect
  have h : ∀ x, prodLaw 0 x * (f x - a) ^ 2
      = prodLaw 0 x * f x ^ 2 - 2 * a * (prodLaw 0 x * f x) + a ^ 2 * prodLaw 0 x :=
    fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, prodLaw_sum_one, mul_one]

/-- Centred cross term: `E₀[(g - 1)(φ - E₀ φ)] = E₀[gφ] - E₀ φ` when `E₀ g = 1`. -/
private lemma ten_mlExt_centre_mul (g φ : (ι → Bool) → ℝ) (hg1 : mlExt g 0 = 1) :
    mlExt (fun x => (g x - 1) * (φ x - mlExt φ 0)) 0 = mlExt (fun x => g x * φ x) 0 - mlExt φ 0 := by
  have h2 : (fun x => (g x - 1) * (φ x - mlExt φ 0))
      = fun x => (g x * φ x + (-mlExt φ 0) * g x + (-1) * φ x + mlExt φ 0) := by
    funext x
    ring
  rw [h2]
  simp only [ten_mlExt_add, ten_mlExt_smul, ten_mlExt_const]
  rw [hg1]
  ring

/-- A representer has mean `1` under the fair law (test `hrep` at `ψ = 1`). -/
private lemma ten_rep_mean {W : Submodule ℝ ((ι → Bool) → ℝ)} (hone : (fun _ : ι → Bool => (1 : ℝ)) ∈ W)
    {y : ι → ℝ} {g : (ι → Bool) → ℝ}
    (hrep : ∀ ψ ∈ W, mlExt ψ y = mlExt (fun x => g x * ψ x) 0) : mlExt g 0 = 1 := by
  have h := hrep _ hone
  rw [ten_mlExt_const] at h
  simp only [mul_one] at h
  exact h.symm

/-- A representer reproduces the response: `E_y g = E₀ g²` (test `hrep` at `ψ = g`). -/
private lemma ten_rep_y_eq {W : Submodule ℝ ((ι → Bool) → ℝ)} {y : ι → ℝ} {g : (ι → Bool) → ℝ}
    (hrep : ∀ ψ ∈ W, mlExt ψ y = mlExt (fun x => g x * ψ x) 0) (hg : g ∈ W) :
    mlExt g y = mlExt (fun x => g x ^ 2) 0 := by
  rw [hrep g hg]
  simp only [sq]

theorem ten_rep_rowBound {W : Submodule ℝ ((ι → Bool) → ℝ)} (hone : (fun _ : ι → Bool => (1 : ℝ)) ∈ W)
    {y : ι → ℝ} {g : (ι → Bool) → ℝ} (hg : g ∈ W)
    (hrep : ∀ ψ ∈ W, mlExt ψ y = mlExt (fun x => g x * ψ x) 0) :
    0 ≤ mlExt (fun x => g x ^ 2) 0 - 1 ∧ RowBound W y (mlExt (fun x => g x ^ 2) 0 - 1) := by
  have hmean : mlExt g 0 = 1 := ten_rep_mean hone hrep
  have hnv : nullVar g = mlExt (fun x => g x ^ 2) 0 - 1 := by
    rw [ten_eq_nullVar, hmean]
    ring
  have hnn : 0 ≤ mlExt (fun x => g x ^ 2) 0 - 1 := by
    rw [← hnv]
    exact nullVar_nonneg g
  refine ⟨hnn, ?_⟩
  unfold RowBound
  intro φ hφ
  have hsplit : mlExt φ y - mlExt φ 0 = mlExt (fun x => (g x - 1) * (φ x - mlExt φ 0)) 0 := by
    rw [ten_mlExt_centre_mul g φ hmean, hrep φ hφ]
  have hcs : mlExt (fun x => (g x - 1) * (φ x - mlExt φ 0)) 0 ^ 2
      ≤ mlExt (fun x => (g x - 1) ^ 2) 0 * mlExt (fun x => (φ x - mlExt φ 0) ^ 2) 0 :=
    null_cs (fun x => g x - 1) (fun x => φ x - mlExt φ 0)
  have h1 : mlExt (fun x => (g x - 1) ^ 2) 0 = mlExt (fun x => g x ^ 2) 0 - 1 := by
    rw [ten_mlExt_sub_sq g 1, hmean]
    ring
  have h2 : mlExt (fun x => (φ x - mlExt φ 0) ^ 2) 0 = nullVar φ := by
    rw [ten_mlExt_sub_sq φ (mlExt φ 0), ten_eq_nullVar]
    ring
  rw [h1, h2] at hcs
  rw [hsplit]
  exact hcs

theorem ten_rep_min {W : Submodule ℝ ((ι → Bool) → ℝ)} (hone : (fun _ : ι → Bool => (1 : ℝ)) ∈ W)
    {y : ι → ℝ} {g : (ι → Bool) → ℝ} (hg : g ∈ W)
    (hrep : ∀ ψ ∈ W, mlExt ψ y = mlExt (fun x => g x * ψ x) 0) {e' : ℝ} (he' : 0 ≤ e')
    (hb : RowBound W y e') :
    mlExt (fun x => g x ^ 2) 0 - 1 ≤ e' := by
  have hmean : mlExt g 0 = 1 := ten_rep_mean hone hrep
  have hnv : nullVar g = mlExt (fun x => g x ^ 2) 0 - 1 := by
    rw [ten_eq_nullVar, hmean]
    ring
  have hb' := hb g hg
  rw [ten_rep_y_eq hrep hg, hmean, hnv] at hb'
  have hE : 0 ≤ mlExt (fun x => g x ^ 2) 0 - 1 := by
    rw [← hnv]
    exact nullVar_nonneg g
  -- `e² ≤ e' e` with `e ≥ 0`, `e' ≥ 0` forces `e ≤ e'`
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact he'
  · by_contra hc
    have hc' : e' < mlExt (fun x => g x ^ 2) 0 - 1 := not_le.mp hc
    have hlt : e' * (mlExt (fun x => g x ^ 2) 0 - 1) < (mlExt (fun x => g x ^ 2) 0 - 1) * (mlExt (fun x => g x ^ 2) 0 - 1) :=
      mul_lt_mul_of_pos_right hc' hpos
    nlinarith

theorem ten_rep_equal (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (g : κ → (ι → Bool) → ℝ) (hg : ∀ r ∈ s, g r ∈ W r)
    (hrep : ∀ r ∈ s, ∀ ψ ∈ W r, mlExt ψ y = mlExt (fun x => g r x * ψ x) 0) :
    (fun x => ∏ r ∈ s, g r x) ∈ tenSpan s W ∧
      (mlExt (fun x => ∏ r ∈ s, g r x) y - mlExt (fun x => ∏ r ∈ s, g r x) 0) ^ 2 =
        nullVar (fun x => ∏ r ∈ s, g r x) *
          (∏ r ∈ s, (1 + (mlExt (fun x => g r x ^ 2) 0 - 1)) - 1) := by
  have hgdep : ∀ r ∈ s, DepOn (C r) (g r) := fun r hr => hdep r hr (g r) (hg r hr)
  have hsqdep : ∀ r ∈ s, DepOn (C r) (fun x => g r x ^ 2) := by
    intro r hr x x' h
    simp only [hgdep r hr x x' h]
  have hmean : ∀ r ∈ s, mlExt (g r) 0 = 1 := fun r hr => ten_rep_mean (hone r hr) (hrep r hr)
  have hy : ∀ r ∈ s, mlExt (g r) y = mlExt (fun x => g r x ^ 2) 0 :=
    fun r hr => ten_rep_y_eq (hrep r hr) (hg r hr)
  -- membership in the tensor span
  have hmem : (fun x => ∏ r ∈ s, g r x) ∈ tenSpan s W :=
    Submodule.subset_span ⟨g, fun r hr => hg r hr, rfl⟩
  -- E_y Ψ = ∏ E₀ g_r², E₀ Ψ = 1
  have hEy : mlExt (fun x => ∏ r ∈ s, g r x) y = ∏ r ∈ s, mlExt (fun x => g r x ^ 2) 0 := by
    rw [mlExt_prod_of_depOn s C hdisj g hgdep y]
    exact Finset.prod_congr rfl fun r hr => hy r hr
  have hE0 : mlExt (fun x => ∏ r ∈ s, g r x) 0 = 1 := by
    rw [mlExt_prod_of_depOn s C hdisj g hgdep 0]
    exact Finset.prod_eq_one fun r hr => hmean r hr
  -- E₀ Ψ² = ∏ E₀ g_r²
  have hsq : mlExt (fun x => (∏ r ∈ s, g r x) ^ 2) 0 = ∏ r ∈ s, mlExt (fun x => g r x ^ 2) 0 := by
    have hfun : (fun x => (∏ r ∈ s, g r x) ^ 2) = fun x => ∏ r ∈ s, g r x ^ 2 :=
      funext fun x => (Finset.prod_pow s 2 (fun r => g r x)).symm
    rw [hfun]
    exact mlExt_prod_of_depOn s C hdisj (fun r x => g r x ^ 2) hsqdep 0
  have hnv : nullVar (fun x => ∏ r ∈ s, g r x) = (∏ r ∈ s, mlExt (fun x => g r x ^ 2) 0) - 1 := by
    rw [ten_eq_nullVar, hsq, hE0]
    ring
  refine ⟨hmem, ?_⟩
  have hP : ∏ r ∈ s, (1 + (mlExt (fun x => g r x ^ 2) 0 - 1)) = ∏ r ∈ s, mlExt (fun x => g r x ^ 2) 0 :=
    Finset.prod_congr rfl fun r _ => by ring
  rw [hEy, hE0, hnv, hP]
  ring

theorem ten_rep_full {C : Finset ι} {W : Submodule ℝ ((ι → Bool) → ℝ)} (hdep : ∀ φ ∈ W, DepOn C φ)
    (y : ι → ℝ) :
    (∀ ψ ∈ W, mlExt ψ y = mlExt (fun x => blockLR y C x * ψ x) 0) ∧
      mlExt (fun x => blockLR y C x ^ 2) 0 - 1 = blockChi2 y C := by
  constructor
  · intro ψ hψ
    rw [mlExt_eq_null_lr ψ y]
    have hfun : (fun x => ψ x * lrFun y x) = fun x => (ψ x * blockLR y C x) * blockLR y Cᶜ x := by
      funext x
      rw [lrFun_eq_blockLR_mul y C x]
      ring
    have hU : DepOn C (fun x => ψ x * blockLR y C x) := by
      intro x x' h
      simp only [hdep ψ hψ x x' h, blockLR_depOn y C x x' h]
    rw [hfun, mlExt_mul_of_depOn disjoint_compl_right hU (blockLR_depOn y Cᶜ) 0, mlExt_blockLR, mul_one]
    congr 1
    funext x
    exact mul_comm _ _
  · have h := mlExt_blockLR_sub_sq y C
    rw [ten_mlExt_sub_sq (blockLR y C) 1, mlExt_blockLR] at h
    linarith

end GwExponent.Algebra
