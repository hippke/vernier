-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenThmT
import GwExponent.Algebra.TenOrthRow

/-!
# Determinants with rows on disjoint colour classes (package `TenDet`)

Let `F : Fin j → Fin j → (ι → Bool) → ℝ`, entry `(r, c)` a function of `x_{C r}` only, the classes `C r` pairwise
disjoint. Then:
* `detFun_mem_tenSpan`: `det (F r c x)` is a tensor piece for any row spaces `W r ∋ F r c` (Leibniz);
* `mlExt_detFun` (DETQ Lemma 1.1, first claim): `E_y det M = det (E_y M)` for every real `y`;
* `mlExt_detFun_sq` (Lemma 1.1, second claim, mixed-discriminant form):
  `E₀ (det M)² = ∑_{σ, τ} sgn σ sgn τ ∏_r G_r(σ r, τ r)`, `G_r(c, c') = E₀[F r c · F r c']`;
* `det_chi2` (Thm T for determinants): with `RowBound (rowSpace (F r)) y (e r)`, `e r ≥ 0`,
  `(E_y det - E₀ det)² ≤ Var₀ det · (∏_r (1 + e r) - 1)`. Nothing about the split rank (`2^{0.918 j}` for `det_j`)
  or the tensor rank enters.
Source: DETQ.md sect. 1, Lemma 1.1 and proof, Thm T, Instances. Checked numerically (DETQ `tensor_check.py`,
Lemma 1.1 rel. error `7e-16`; `ten_numerics/test_ten.py` for Thm T).

Proof plan.
* Leibniz over rows: `Matrix.det_apply'` gives `det M = ∑_σ ε σ ∏_i M (σ i) i`; reindex the product by `r = σ i`
  (`Equiv.prod_comp σ`), `∏_i M (σ i) i = ∏_r M r (σ⁻¹ r)` (`Equiv.Perm.apply_inv_self`). Write this as
  `detFun F x = ∑_σ (ε σ : ℝ) * ∏_r F r (σ⁻¹ r) x` (`detFun_leibniz`, first step of each proof below; `Int.cast`
  of `Units` via `Equiv.Perm.sign`, `Units.smul_def`, `zsmul_eq_mul`).
* `detFun_mem_tenSpan`: each term `∏_r F r (σ⁻¹ r)` is in `tenProds univ W` (witness `ψ r = F r (σ⁻¹ r)`), so the sum
  is in the span (`Submodule.sum_mem`, `Submodule.smul_mem`, `Submodule.subset_span`).
* `mlExt_detFun`: `mlExt` is linear (`ten_mlExt_add`/`lev_mlExt_lin`-style over `Finset.univ` of permutations,
  `mlExt` of a finite sum by `Finset.induction` or unfolding as sums and `Finset.sum_comm`), and
  `mlExt_prod_of_depOn` (ProdKProd) factorises `mlExt (∏_r F r (σ⁻¹ r)) y = ∏_r mlExt (F r (σ⁻¹ r)) y`; fold back with
  the Leibniz formula for the matrix `Matrix.of fun r c => mlExt (F r c) y`.
* `mlExt_detFun_sq`: `det² = ∑_σ ∑_τ ε σ ε τ ∏_r F r (σ⁻¹ r) F r (τ⁻¹ r)` (`sq`, `Finset.sum_mul_sum`,
  `Finset.prod_mul_distrib`), linearity, `mlExt_prod_of_depOn` with factors `F r _ * F r _` (`DepOn (C r)`), then
  reindex `σ ↦ σ⁻¹`, `τ ↦ τ⁻¹` (`Equiv.sum_comp (Equiv.inv _)`, `Equiv.Perm.sign_inv`).
* `det_chi2`: `tensor_chi2` with `s = univ`, `W r = rowSpace (F r)`, `RowDep` by `rowSpace_depOn`, `ConstIn` by
  `one_mem_rowSpace`, membership by `detFun_mem_tenSpan` (`F r c ∈ rowSpace (F r)`: `Submodule.subset_span`,
  `Set.mem_insert_of_mem`, `Set.mem_range_self`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leibniz formula for a matrix over `ℝ`, with the row index reindexed by the inverse permutation. -/
private theorem tdet_leibniz_inv {j : ℕ} (M : Matrix (Fin j) (Fin j) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, M r (σ⁻¹ r) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  have h := Equiv.prod_comp σ (fun r => M r (σ⁻¹ r))
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
  exact h

/-- The determinant as a function of `x`: the Leibniz sum of products of entries. -/
private theorem tdet_detFun_leibniz {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ) :
    detFun F = fun x => ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, F r (σ⁻¹ r) x := by
  funext x
  show (Matrix.of fun r c => F r c x).det = _
  exact tdet_leibniz_inv (Matrix.of fun r c => F r c x)

/-- The multilinear extension commutes with finite sums of functions. -/
private theorem tdet_mlExt_sum {α : Type*} (s : Finset α) (g : α → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ a ∈ s, g a x) y = ∑ a ∈ s, mlExt (g a) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A product of two functions that both depend only on `A` depends only on `A`. -/
private theorem tdet_depOn_mul {A : Finset ι} {f g : (ι → Bool) → ℝ} (hf : DepOn A f) (hg : DepOn A g) :
    DepOn A (fun x => f x * g x) := by
  intro x x' h
  show f x * g x = f x' * g x'
  rw [hf x x' h, hg x x' h]

/-- Reindexing a double sum over permutations by inversion. -/
private theorem tdet_sum_sum_inv {j : ℕ} (G : Equiv.Perm (Fin j) → Equiv.Perm (Fin j) → ℝ) :
    ∑ σ, ∑ τ, G σ⁻¹ τ⁻¹ = ∑ σ, ∑ τ, G σ τ :=
  Fintype.sum_equiv (Equiv.inv _) _ _ (fun σ => Fintype.sum_equiv (Equiv.inv _) _ _ (fun τ => rfl))

theorem detFun_mem_tenSpan {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ)
    (W : Fin j → Submodule ℝ ((ι → Bool) → ℝ)) (hW : ∀ r c, F r c ∈ W r) :
    detFun F ∈ tenSpan (univ : Finset (Fin j)) W := by
  unfold tenSpan
  have hfun : detFun F = ∑ σ : Equiv.Perm (Fin j),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • (fun x => ∏ r, F r (σ⁻¹ r) x) := by
    rw [tdet_detFun_leibniz F]
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [smul_eq_mul]
  rw [hfun]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun r => F r (σ⁻¹ r), fun r _ => hW r (σ⁻¹ r), rfl⟩

theorem mlExt_detFun {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ) (C : Fin j → Finset ι)
    (hdisj : ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint C)
    (hdep : ∀ r c, DepOn (C r) (F r c)) (y : ι → ℝ) :
    mlExt (detFun F) y = (Matrix.of fun r c => mlExt (F r c) y).det := by
  rw [tdet_detFun_leibniz F, tdet_mlExt_sum, tdet_leibniz_inv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ten_mlExt_smul, mlExt_prod_of_depOn univ C hdisj (fun r => F r (σ⁻¹ r))
    (fun r _ => hdep r (σ⁻¹ r)) y]
  simp [Matrix.of_apply]

theorem mlExt_detFun_sq {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ) (C : Fin j → Finset ι)
    (hdisj : ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint C)
    (hdep : ∀ r c, DepOn (C r) (F r c)) :
    mlExt (fun x => detFun F x ^ 2) 0 =
      ∑ σ : Equiv.Perm (Fin j), ∑ τ : Equiv.Perm (Fin j),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ r, mlExt (fun x => F r (σ r) x * F r (τ r) x) 0 := by
  have hexp : (fun x => detFun F x ^ 2) = fun x => ∑ σ : Equiv.Perm (Fin j), ∑ τ : Equiv.Perm (Fin j),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ r, (F r (σ⁻¹ r) x * F r (τ⁻¹ r) x) := by
    funext x
    rw [congrFun (tdet_detFun_leibniz F) x, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hterm : ∀ σ τ : Equiv.Perm (Fin j),
      mlExt (fun x => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ r, (F r (σ⁻¹ r) x * F r (τ⁻¹ r) x)) 0 =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ r, mlExt (fun x => F r (σ⁻¹ r) x * F r (τ⁻¹ r) x) 0 := by
    intro σ τ
    rw [ten_mlExt_smul, mlExt_prod_of_depOn univ C hdisj (fun r x => F r (σ⁻¹ r) x * F r (τ⁻¹ r) x)
      (fun r _ => tdet_depOn_mul (hdep r (σ⁻¹ r)) (hdep r (τ⁻¹ r))) 0]
  rw [hexp]
  simp only [tdet_mlExt_sum]
  simp only [hterm]
  refine Eq.trans ?_ (tdet_sum_sum_inv (fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
    ∏ r, mlExt (fun x => F r (σ r) x * F r (τ r) x) 0))
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [Equiv.Perm.sign_inv]

theorem det_chi2 {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ) (C : Fin j → Finset ι)
    (hdisj : ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint C)
    (hdep : ∀ r c, DepOn (C r) (F r c)) (y : ι → ℝ) (e : Fin j → ℝ) (he0 : ∀ r, 0 ≤ e r)
    (hrow : ∀ r, RowBound (rowSpace (F r)) y (e r)) :
    (mlExt (detFun F) y - mlExt (detFun F) 0) ^ 2 ≤ nullVar (detFun F) * (∏ r, (1 + e r) - 1) := by
  have hmem : ∀ r c, F r c ∈ rowSpace (F r) := fun r c =>
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self c))
  exact tensor_chi2 univ C hdisj (fun r => rowSpace (F r))
    (fun r _ φ hφ => rowSpace_depOn (fun c => hdep r c) hφ)
    (fun r _ => one_mem_rowSpace (F r)) y e (fun r _ => he0 r) (fun r _ => hrow r)
    (detFun_mem_tenSpan F (fun r => rowSpace (F r)) hmem)

end GwExponent.Algebra
