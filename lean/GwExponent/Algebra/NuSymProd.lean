-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymPos

/-!
# No Sym-cancellation for a product of two symmetric blocks (package `NuSymProd`, NORMN Lemma 6, `m = 2`)

Source: NORMN.md Lemma 6: `‖Sym(u ⊗ w)‖² ≥ ‖u‖² ‖w‖² / binom(j, |S|)` for symmetric `u`, `w` (`m = 2`). The case
`m ≥ 3` (induction over blocks) is not formalised (see report).

Statements.
* `nu_tNormSq_symT`: `‖Sym T‖² = ⟨T, Sym T⟩ = (1/j!) ∑_π ⟨T, T ∘ π⟩` (Sym is an orthogonal projection).
* `nu_sym_prod`: `‖u‖² ‖w‖² ≤ binom(k+l, k) ‖Sym(u ⊗ w)‖²`.
Numerics: `nu_numerics/out_test_nu.txt` (min ratio 1.046 over 60 random cases with `q ≤ 3`, `k, l ≤ 3`).

Proof plan.
* `nu_tNormSq_symT`: `tNormSq (symT T) = wInner (symT T) (symT T) = wInner T (symT (symT T))` (`wInner_self`,
  `nu_wInner_symT`) and `symT (symT T) = symT T` (`nu_symT_comp_perm` inside the sum, `Finset.sum_const`,
  `Fintype.card_perm`); then unfold `symT` in the second slot (`Finset.mul_sum`, `Finset.sum_div`, `Finset.sum_comm`).
* `nu_sym_prod`: by `nu_tNormSq_symT`, `‖Sym T‖² = (1/(k+l)!) ∑_π ⟨T, T∘π⟩`; all terms `≥ 0` (`nu_sym_pos`); keep only
  the `k! l!` block-preserving permutations `π = sumCongr σ₁ σ₂` transported by `finSumFinEquiv`
  (the map `(σ₁, σ₂) ↦ finSumFinEquiv.permCongr (Equiv.sumCongr σ₁ σ₂)` is injective:
  `Finset.sum_le_sum_of_subset_of_nonneg` on its image, `Finset.card_image_of_injective`, `Fintype.card_prod`,
  `Fintype.card_perm`); for them `T ∘ π = T` (`hu`, `hw`: `castAdd`/`natAdd` commute with the block permutation,
  `finSumFinEquiv_apply_left/right`), so each kept term is `⟨T, T⟩ = ‖u‖² ‖w‖²` (`tNormSq` of the product:
  `sum_append` from SpineWords via `Fin.append` splitting, `Fintype.sum_mul_sum`).
  Finally `k! l!/(k+l)! = 1/binom(k+l, k)` (`Nat.choose_mul_factorial_mul_factorial`, `Nat.cast_mul`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A permutation of the rows of a word is invariant under `symT`: `symT T (w ∘ π) = symT T w`. -/
private theorem symT_comp_perm_apply {j : ℕ} (T : (Fin j → ι) → ℝ) (w : Fin j → ι) (π : Equiv.Perm (Fin j)) :
    symT T (w ∘ π) = symT T w := by
  unfold symT
  congr 1
  calc ∑ τ : Equiv.Perm (Fin j), T ((w ∘ π) ∘ τ)
      = ∑ τ : Equiv.Perm (Fin j), (fun σ : Equiv.Perm (Fin j) => T (w ∘ σ)) (π * τ) :=
        Finset.sum_congr rfl fun τ _ => by
          simp only [Equiv.Perm.coe_mul, Function.comp_assoc]
    _ = ∑ σ : Equiv.Perm (Fin j), T (w ∘ σ) :=
        Equiv.sum_comp (Equiv.mulLeft π) (fun σ : Equiv.Perm (Fin j) => T (w ∘ σ))

omit [Fintype ι] [DecidableEq ι] in
/-- `Sym` is idempotent: `symT (symT T) = symT T`. -/
private theorem symT_symT {j : ℕ} (T : (Fin j → ι) → ℝ) : symT (symT T) = symT T := by
  funext w
  show (∑ π : Equiv.Perm (Fin j), symT T (w ∘ π)) / (j.factorial : ℝ) = symT T w
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [symT_comp_perm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem nu_tNormSq_symT {j : ℕ} (T : (Fin j → ι) → ℝ) :
    tNormSq (symT T) = (∑ π : Equiv.Perm (Fin j), wInner T (fun z => T (z ∘ π))) / (j.factorial : ℝ) := by
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [← wInner_self, nu_wInner_symT, symT_symT]
  unfold wInner symT
  simp only [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- The block permutation of `Fin (k + l)` built from `σ = (σ₁, σ₂)`: permute the first `k` and the last `l` rows. -/
private def blockPerm {k l : ℕ} (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) : Equiv.Perm (Fin (k + l)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ.1 σ.2)

omit [Fintype ι] [DecidableEq ι] in
/-- `blockPerm` sends the first block to itself, acting by `σ₁`. -/
private theorem blockPerm_castAdd {k l : ℕ} (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) (i : Fin k) :
    blockPerm σ (Fin.castAdd l i) = Fin.castAdd l (σ.1 i) := by
  unfold blockPerm
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- `blockPerm` sends the second block to itself, acting by `σ₂`. -/
private theorem blockPerm_natAdd {k l : ℕ} (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) (i : Fin l) :
    blockPerm σ (Fin.natAdd k i) = Fin.natAdd k (σ.2 i) := by
  unfold blockPerm
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- `blockPerm` is injective. -/
private theorem blockPerm_injective {k l : ℕ} : Function.Injective (@blockPerm k l) := by
  rintro ⟨σ1, σ2⟩ ⟨τ1, τ2⟩ h
  have h1 : σ1 = τ1 := by
    ext i
    have := congrFun (congrArg DFunLike.coe h) (Fin.castAdd l i)
    rw [blockPerm_castAdd, blockPerm_castAdd] at this
    exact congrArg Fin.val (Fin.castAdd_injective k l this)
  have h2 : σ2 = τ2 := by
    ext i
    have := congrFun (congrArg DFunLike.coe h) (Fin.natAdd k i)
    rw [blockPerm_natAdd, blockPerm_natAdd] at this
    exact congrArg Fin.val (Fin.natAdd_injective _ _ this)
  rw [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
/-- The product tensor `T z = u(z ∘ castAdd) w(z ∘ natAdd)` is invariant under every block permutation. -/
private theorem prod_comp_blockPerm {k l : ℕ} (u : (Fin k → ι) → ℝ) (w : (Fin l → ι) → ℝ)
    (hu : ∀ (σ : Equiv.Perm (Fin k)) x, u (x ∘ σ) = u x) (hw : ∀ (σ : Equiv.Perm (Fin l)) x, w (x ∘ σ) = w x)
    (σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) (z : Fin (k + l) → ι) :
    u (fun i => z (blockPerm σ (Fin.castAdd l i))) * w (fun i => z (blockPerm σ (Fin.natAdd k i)))
      = u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)) := by
  simp only [blockPerm_castAdd, blockPerm_natAdd]
  exact congrArg₂ (· * ·) (hu σ.1 (fun i => z (Fin.castAdd l i))) (hw σ.2 (fun i => z (Fin.natAdd k i)))

/-- Squared norm of the product tensor factorises: `‖T‖² = ‖u‖² ‖w‖²`. -/
private theorem tNormSq_prod {k l : ℕ} (u : (Fin k → ι) → ℝ) (w : (Fin l → ι) → ℝ) :
    tNormSq (fun z : Fin (k + l) → ι => u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)))
      = tNormSq u * tNormSq w := by
  rw [tNormSq_append]
  have hT : ∀ (a : Fin k → ι) (v : Fin l → ι),
      u (fun i => (Fin.append a v) (Fin.castAdd l i)) * w (fun i => (Fin.append a v) (Fin.natAdd k i))
        = u a * w v := by
    intro a v
    simp only [Fin.append_left, Fin.append_right]
  simp only [hT, mul_pow, tNormSq, Finset.sum_mul_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- Sub-sum over the block permutations of a nonnegative function on all permutations. -/
private theorem sum_blockPerm_le {k l : ℕ} (g : Equiv.Perm (Fin (k + l)) → ℝ) (hg : ∀ π, 0 ≤ g π) :
    ∑ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l), g (blockPerm σ) ≤ ∑ π : Equiv.Perm (Fin (k + l)), g π := by
  calc ∑ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l), g (blockPerm σ)
      = ∑ π ∈ (univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin l))).image blockPerm, g π :=
        (Finset.sum_image (fun a _ b _ h => blockPerm_injective h)).symm
    _ ≤ ∑ π : Equiv.Perm (Fin (k + l)), g π :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun π _ _ => hg π

theorem nu_sym_prod {k l : ℕ} (u : (Fin k → ι) → ℝ) (w : (Fin l → ι) → ℝ)
    (hu : ∀ (σ : Equiv.Perm (Fin k)) x, u (x ∘ σ) = u x) (hw : ∀ (σ : Equiv.Perm (Fin l)) x, w (x ∘ σ) = w x) :
    tNormSq u * tNormSq w ≤ ((k + l).choose k : ℝ) *
      tNormSq (symT (fun z : Fin (k + l) → ι => u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)))) := by
  set T : (Fin (k + l) → ι) → ℝ :=
    fun z => u (fun i => z (Fin.castAdd l i)) * w (fun i => z (Fin.natAdd k i)) with hTdef
  have hsum := nu_tNormSq_symT T
  have hP : tNormSq T = tNormSq u * tNormSq w := tNormSq_prod u w
  -- every term of the full permutation sum is nonnegative
  have hnn : ∀ π : Equiv.Perm (Fin (k + l)), 0 ≤ wInner T (fun z => T (z ∘ π)) :=
    fun π => nu_sym_pos u w hu hw π
  -- the block permutations fix `T`
  have hfix : ∀ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l), wInner T (fun z => T (z ∘ blockPerm σ)) = tNormSq T := by
    intro σ
    have : (fun z => T (z ∘ blockPerm σ)) = T := funext fun z => prod_comp_blockPerm u w hu hw σ z
    rw [this, wInner_self]
  -- the block permutations form a sub-sum of the full sum of nonnegative terms
  have hle := sum_blockPerm_le (fun π : Equiv.Perm (Fin (k + l)) => wInner T (fun z => T (z ∘ π))) hnn
  have hcard : ∑ σ : Equiv.Perm (Fin k) × Equiv.Perm (Fin l), wInner T (fun z => T (z ∘ blockPerm σ))
      = (k.factorial : ℝ) * (l.factorial : ℝ) * tNormSq T := by
    simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hbin : ((k + l).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) = ((k + l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hS : (k.factorial : ℝ) * (l.factorial : ℝ) * tNormSq T
      ≤ ∑ π : Equiv.Perm (Fin (k + l)), wInner T (fun z => T (z ∘ π)) := by
    rw [← hcard]
    exact hle
  have hC : (0 : ℝ) ≤ ((k + l).choose k : ℝ) := by positivity
  rw [hsum, ← hP, mul_div_assoc', le_div_iff₀ (by positivity)]
  calc tNormSq T * ((k + l).factorial : ℝ)
      = ((k + l).choose k : ℝ) * ((k.factorial : ℝ) * (l.factorial : ℝ) * tNormSq T) := by
        rw [← hbin]
        ring
    _ ≤ ((k + l).choose k : ℝ) * ∑ π : Equiv.Perm (Fin (k + l)), wInner T (fun z => T (z ∘ π)) :=
        mul_le_mul_of_nonneg_left hS hC

end GwExponent.Algebra
