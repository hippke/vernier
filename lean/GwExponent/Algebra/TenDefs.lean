-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tensor pieces (part `Ten`): shared definitions

Source: `DETQ.md` sect. 1 (Lemma 1.1, Thm T, Lemma F8, Cor T.1, Thm S) and sect. 6.
Definitions only, no theorems.

## Conventions

* **Cube model.** As in `Prod`/`Lev`: cube functions `(ι → Bool) → ℝ`, `mlExt f y` the expectation under the product
  law with means `y` (for every real `y`; it is a signed law if some `|yᵢ| > 1`, and every statement of this part
  holds for every real `y`), `mlExt f 0` the null expectation, `nullVar`, `shift μ f θ = mlExt f (μ θ) - mlExt f 0`.
* **Blocks.** `patch B z x` (ProdDefs) takes the bits of `z` on `B` and of `x` elsewhere. `tSlice B f x` is the
  function `z ↦ f (patch B z x)` of the `B`-bits (the other bits frozen at `x`), and `pE B y f` the partial
  expectation over the `B`-bits under the law with means `y`: `pE B y f x = mlExt (tSlice B f x) y`.
* **Tensor pieces (DETQ Thm T).** Rows `r ∈ s : Finset κ`, colour classes `C r : Finset ι` (pairwise disjoint on `s`),
  row spaces `W r : Submodule ℝ ((ι → Bool) → ℝ)` whose elements depend only on `C r` (`RowDep`) and which contain
  the constants (`ConstIn`). `tenProds s W` is the set of products `x ↦ ∏_{r ∈ s} ψ_r x` with `ψ_r ∈ W r`, and
  `tenSpan s W` its linear span `Ŵ_1 ⊗ ⋯ ⊗ Ŵ_j` (a tensor piece is any element; no bound on its tensor rank).
  For `s = ∅`, `tenProds ∅ W = {1}` and the tensor pieces are the constants.
* **Row responses.** `RowBound W y e`: every `φ ∈ W` has `(E_y φ - E₀ φ)² ≤ e · Var₀ φ`. The best such `e` is the
  `e_r` of the notes (sup form); every statement takes `e` as data with this hypothesis, so no supremum is needed.
  For an orthonormal centred basis `v` of the centred part of `W = rowSpace v`, `alphaSq μ v θ` (LevDefs) is such an
  `e` (TenOrthRow), and it is the best one (LevAlpha).
* **Row spaces from families.** `rowSpace v = span (1, v_1, …, v_R)`. `DegLe k0 f`: every Walsh coefficient of `f`
  of size `> k0` vanishes (degree `≤ k0`). `OrthRow C k0 v`: `v` is null-orthonormal, and every `v i` depends only on
  `C`, is null-centred and has degree `≤ k0` (centring is implied by orthonormality of the family together with
  `1`, but is stated separately for convenience).
* **Frame constant of Lemma F8.** `f8Const d k0 Kf = d⁸ k0¹⁵ ∑_{k=1}^{k0} Kf k / (k!)⁸`, where `Kf k` is the frame
  constant at word length `8k` (`FrameBound μ (8k) (Kf k)`). For the chirp, `Kf k = 729 Cbox8 h^{16k}/m⁶`, and
  `f8Const ≤ d⁸ k0¹⁶ (729 Cbox8/m⁶) H⁸`, `H = max_{k ≤ k0} h^{2k}/k!` (the notes' `C_0 d⁸ k_0¹⁶ H⁸ / N`).
* **Determinants.** `detFun F x = det (F r c x)_{r,c}` for an entry family `F : Fin j → Fin j → (ι → Bool) → ℝ`
  (row `r`, column `c`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section TenCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- The function `z ↦ f (patch B z x)` of the `B`-bits, the other bits frozen at `x`. -/
def tSlice (B : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : (ι → Bool) → ℝ :=
  fun z => f (patch B z x)

/-- Partial expectation over the bits in `B` under the product law with means `y`. -/
noncomputable def pE (B : Finset ι) (y : ι → ℝ) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun x => mlExt (tSlice B f x) y

/-- Products `x ↦ ∏_{r ∈ s} ψ_r x` with `ψ_r ∈ W r` for `r ∈ s`. -/
def tenProds (s : Finset κ) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) : Set ((ι → Bool) → ℝ) :=
  {Φ | ∃ ψ : κ → (ι → Bool) → ℝ, (∀ r ∈ s, ψ r ∈ W r) ∧ Φ = fun x => ∏ r ∈ s, ψ r x}

/-- The tensor product `Ŵ_1 ⊗ ⋯ ⊗ Ŵ_j` of the row spaces, realised as a space of cube functions. -/
noncomputable def tenSpan (s : Finset κ) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) :
    Submodule ℝ ((ι → Bool) → ℝ) :=
  Submodule.span ℝ (tenProds s W)

/-- Row response bound: `(E_y φ - E₀ φ)² ≤ e · Var₀ φ` for every `φ ∈ W`. -/
def RowBound (W : Submodule ℝ ((ι → Bool) → ℝ)) (y : ι → ℝ) (e : ℝ) : Prop :=
  ∀ φ ∈ W, (mlExt φ y - mlExt φ 0) ^ 2 ≤ e * nullVar φ

/-- Every element of the row space `W r` depends only on the colour class `C r`. -/
def RowDep (s : Finset κ) (C : κ → Finset ι) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) : Prop :=
  ∀ r ∈ s, ∀ φ ∈ W r, DepOn (C r) φ

/-- Every row space contains the constant function `1`. -/
def ConstIn (s : Finset κ) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) : Prop :=
  ∀ r ∈ s, (fun _ : ι → Bool => (1 : ℝ)) ∈ W r

/-- `span (1, v_1, …, v_R)`. -/
noncomputable def rowSpace {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) : Submodule ℝ ((ι → Bool) → ℝ) :=
  Submodule.span ℝ (insert (fun _ : ι → Bool => (1 : ℝ)) (Set.range v))

/-- Degree at most `k0`: every Walsh coefficient on a set of size `> k0` vanishes. -/
def DegLe (k0 : ℕ) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, walsh f S ≠ 0 → S.card ≤ k0

/-- Orthonormal centred row family on the class `C`, of degree `≤ k0`. -/
def OrthRow {R : ℕ} (C : Finset ι) (k0 : ℕ) (v : Fin R → (ι → Bool) → ℝ) : Prop :=
  NullOrthonormal v ∧ ∀ i, DepOn C (v i) ∧ mlExt (v i) 0 = 0 ∧ DegLe k0 (v i)

/-- Determinant of the matrix of cube functions `(F r c x)_{r,c}`. -/
noncomputable def detFun {j : ℕ} (F : Fin j → Fin j → (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (Matrix.of fun r c => F r c x).det

end TenCube

/-- Frame constant of Lemma F8: `d⁸ k0¹⁵ ∑_{k=1}^{k0} Kf k / (k!)⁸`. -/
noncomputable def f8Const (d k0 : ℕ) (Kf : ℕ → ℝ) : ℝ :=
  (d : ℝ) ^ 8 * (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8

end GwExponent.Algebra
