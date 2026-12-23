-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs
import GwExponent.Algebra.ProdDefs

/-!
# Level sets of spans and shared sums of products: shared definitions (part `Lev`)

Source: `LEVELSET.md` sect. 1, 2, 4.2 (Def 1.1, Thm A, Def 2.1, Lemma 2.2,
Cor 2.3, Thm 4.2, Cor 4.3 (a), Cor 4.4) and sect. 6 (unequal energies). Definitions only, no theorems.

## Conventions

* **Labels, masses.** `Θ` is a finite label type with the uniform law (`eθ` of `Defs`). A label set is a
  `Finset Θ`; `lmass E = |E| / |Θ|` is its mass, `offE E φ = E_θ[1_{E^c} φ]` the average of `φ` off `E`.
* **Cube model (Thm A, Cor 2.3).** Functions are cube functions `(ι → Bool) → ℝ`. The null expectation
  is `mlExt f 0` (as in `Cut`/`Prod`), `nullIp f g = E₀[f g]` the null inner product.
  `InL20 A f`: `f ∈ L²₀(A)` (depends only on the coordinates in `A`, null mean `0`).
  `NullOrthonormal v`: the family `v : Fin R → _` is orthonormal for `nullIp`.
  The response of `f` at `θ` is `shift μ f θ` (`u_f(θ)` of the notes).
* **Best per-label output of a subspace (Def 1.1).** For an orthonormal family `v` (a basis of
  `V = span v`), `alphaSq μ v θ = ∑_r u_{v_r}(θ)² = ‖α_V(θ)‖²`. `respSet μ V θ` is the set of squared
  responses `u_f(θ)²` of the elements `f ∈ V` with `E₀ f² ≤ 1`; `LevAlpha` proves that `alphaSq μ v θ` is
  the greatest element of `respSet μ (span v) θ` (the supremum form), hence depends only on the span;
  `LevProj` proves the projection form `u_f(θ) = E₀[f (L_θ - 1)]`, `L_θ = lrFun (μ θ)`.
* **Frame constant of a subspace.** `SubFrame μ V Γ`: `E_θ u_f² ≤ Γ E₀ f²` for every `f ∈ V`
  (an upper bound for `Γ(V)` of the notes, an explicit hypothesis, never hidden).
* **Coefficient-tensor model (level-set lemma for tensors).** For a family `e : Fin R → (α → ι) → ℝ` of
  coefficient tensors, `tAlphaSq μ e θ = ∑_k (tEval (e k) (μ θ))²`; for an orthonormal family this is
  `‖P_V m_θ‖²`, `m_θ(w) = ∏_a μ_θ(w a)` the label's moment tensor (`tEval a (μ θ) = ⟨a, m_θ⟩`).
  `OrthOrZero e`: pairwise orthogonal (coefficient inner product) and each `e k` is a unit vector or `0`
  (the output format of `exists_orth_factor`, `CutOrtho`).
* **Block tensors (Cor 4.4).** `e` Tucker blocks and one free block, each of `b` rows. A block tensor is
  `T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ` (`T w z`: `w t` is the word on Tucker block `t`, `z` the
  word on the free block). `mono y v = ∏_s y (v s)`, `bEval T y = ∑_{w,z} T w z ∏_t mono y (w t) · mono y z`
  (the polynomial), `bNormSq T = ∑ T²`. The colouring is `χ : ι → Fin (e+1) × Fin b` (row `(t, s)` =
  slot `s` of block `t`; the free block is `Fin.last e`). `BlkSec χ t v`: the word `v` on block `t` is a
  section. `BSetML χ T`: `T` vanishes unless every block word is a section (set-multilinear in the
  colour classes; then the monomials are distinct and `bNormSq T` is the null variance of `bEval T`).
  `IsBlockTucker T R p C`: `T w z = ∑_{i : Fin e → Fin R} ∏_t p t (i t) (w t) · C i z`, i.e.
  `T ∈ U_1 ⊗ ⋯ ⊗ U_e ⊗ (all tensors on the free block)` with `U_t = span (p t ·)`, `dim U_t ≤ R`
  (pieces arbitrary, the top combination `C` arbitrary). `BSpread μ T c K` is the spread condition of
  `IsSpread` written for the polynomial `bEval T` with null norm `√(bNormSq T)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Labels

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Mass of a label set under the uniform law. -/
noncomputable def lmass (E : Finset Θ) : ℝ := (E.card : ℝ) / Fintype.card Θ

/-- `E_θ[1_{E^c} φ]`. -/
noncomputable def offE (E : Finset Θ) (φ : Θ → ℝ) : ℝ := eθ (fun θ => if θ ∈ E then 0 else φ θ)

/-- `E_θ[1_E φ]`. -/
noncomputable def onE (E : Finset Θ) (φ : Θ → ℝ) : ℝ := eθ (fun θ => if θ ∈ E then φ θ else 0)

end Labels

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Null inner product `E₀[f g]`. -/
noncomputable def nullIp (f g : (ι → Bool) → ℝ) : ℝ := mlExt (fun x => f x * g x) 0

/-- `f ∈ L²₀(A)`: depends only on the coordinates in `A` and has null mean `0`. -/
def InL20 (A : Finset ι) (f : (ι → Bool) → ℝ) : Prop := DepOn A f ∧ mlExt f 0 = 0

/-- Orthonormal family for the null inner product. -/
def NullOrthonormal {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) : Prop :=
  ∀ r s, nullIp (v r) (v s) = if r = s then 1 else 0

/-- Squared multi-output response `‖α_V(θ)‖² = ∑_r u_{v_r}(θ)²` (Def 1.1, basis form). -/
noncomputable def alphaSq (μ : Θ → ι → ℝ) {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (θ : Θ) : ℝ :=
  ∑ r, shift μ (v r) θ ^ 2

/-- Squared responses of the elements of `V` with `E₀ f² ≤ 1` (Def 1.1, supremum form). -/
def respSet (μ : Θ → ι → ℝ) (V : Submodule ℝ ((ι → Bool) → ℝ)) (θ : Θ) : Set ℝ :=
  {x | ∃ f ∈ V, mlExt (fun y => f y ^ 2) 0 ≤ 1 ∧ x = shift μ f θ ^ 2}

/-- Frame bound `Γ` for the subspace `V`: `E_θ u_f² ≤ Γ E₀ f²` on `V`. -/
def SubFrame (μ : Θ → ι → ℝ) (V : Submodule ℝ ((ι → Bool) → ℝ)) (Γ : ℝ) : Prop :=
  ∀ f ∈ V, eθ (fun θ => shift μ f θ ^ 2) ≤ Γ * mlExt (fun y => f y ^ 2) 0

end Cube

section TensorModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `‖P_V m_θ‖² = ∑_k ⟨e_k, m_θ⟩²` for a family of coefficient tensors. -/
noncomputable def tAlphaSq {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {R : ℕ}
    (e : Fin R → (α → ι) → ℝ) (θ : Θ) : ℝ :=
  ∑ k, tEval (e k) (μ θ) ^ 2

/-- Pairwise orthogonal, each vector a unit vector or zero. -/
def OrthOrZero {β : Type*} [Fintype β] {R : ℕ} (e : Fin R → β → ℝ) : Prop :=
  (∀ k l, k ≠ l → ∑ a, e k a * e l a = 0) ∧ (∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0)

/-- Orthonormal family of coefficient tensors. -/
def TOrthonormal {β : Type*} [Fintype β] {R : ℕ} (e : Fin R → β → ℝ) : Prop :=
  ∀ k l, ∑ a, e k a * e l a = if k = l then 1 else 0

end TensorModel

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `∏_s y (v s)`. -/
noncomputable def mono {b : ℕ} (y : ι → ℝ) (v : Fin b → ι) : ℝ := ∏ s, y (v s)

/-- Polynomial of a block tensor. -/
noncomputable def bEval {e b : ℕ} (T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ w : Fin e → Fin b → ι, ∑ z : Fin b → ι, T w z * ((∏ t, mono y (w t)) * mono y z)

/-- Squared coefficient norm of a block tensor. -/
noncomputable def bNormSq {e b : ℕ} (T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ) : ℝ :=
  ∑ w : Fin e → Fin b → ι, ∑ z : Fin b → ι, T w z ^ 2

/-- The word `v` on block `t` is a section of the colouring. -/
def BlkSec {e b : ℕ} (χ : ι → Fin (e + 1) × Fin b) (t : Fin (e + 1)) (v : Fin b → ι) : Prop :=
  IsSecOn χ (fun s : Fin b => (t, s)) v

/-- Set-multilinear block tensor: vanishes unless every block word is a section. -/
def BSetML {e b : ℕ} (χ : ι → Fin (e + 1) × Fin b) (T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ) :
    Prop :=
  ∀ w z, T w z ≠ 0 → (∀ t : Fin e, BlkSec χ t.castSucc (w t)) ∧ BlkSec χ (Fin.last e) z

/-- Block-Tucker decomposition with `R` pieces per Tucker block and an arbitrary core. -/
def IsBlockTucker {e b : ℕ} (T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ) (R : ℕ)
    (p : Fin e → Fin R → (Fin b → ι) → ℝ) (C : (Fin e → Fin R) → (Fin b → ι) → ℝ) : Prop :=
  ∀ w z, T w z = ∑ i : Fin e → Fin R, (∏ t, p t (i t) (w t)) * C i z

/-- Spread condition for the polynomial of a block tensor (null norm `√(bNormSq T)`). -/
def BSpread {e b : ℕ} (μ : Θ → ι → ℝ) (T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ) (c K : ℝ) : Prop :=
  c * Real.sqrt (bNormSq T) ≤ eθ (fun θ => bEval T (μ θ)) ∧
    eθ (fun θ => bEval T (μ θ) ^ 2) ≤ K * eθ (fun θ => bEval T (μ θ)) ^ 2

/-- Section projection of a piece on block `t`. -/
noncomputable def blkProj {e b : ℕ} (χ : ι → Fin (e + 1) × Fin b) (t : Fin (e + 1))
    (a : (Fin b → ι) → ℝ) (v : Fin b → ι) : ℝ := by
  classical
  exact if BlkSec χ t v then a v else 0

end Blocks

end GwExponent.Algebra
