-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs
import GwExponent.Algebra.DbarDefs
import GwExponent.Algebra.CircDefs

/-!
# Part `Xd`: the determinant against split rank, shared definitions (no theorems, no sorry)

Sources: `MSR.md` sect. 3 (Lemma 3.1, Theorem D, Cor D.1), `CONJD.md` sect. 0-3
(window, Prop U, the tie discussion), parts `Sr` (`SrDefs`: `srClosure`, `srDim`, `srRank`), `Dbar` (`DbarDefs`:
`DLet`, `dbarGraph`, `dbarBlock`, `dbarCross`, `dbarWin`, `DbarChainOK`) and `Circ` (`CircDefs`: `Circuit`,
`realI`, `evalR`, `cubeFn`).

## The function
* Letters: an arbitrary finite type `ι` with an embedding `e : DLet J ↪ ι` (matrix entry `(a, c)` = letter `e (a, c)`).
  For `ι = DLet J` take `e = Function.Embedding.refl _`; for the chirp letters `ι = CIdx m` any embedding
  (exists when `J² ≤ 2 m³`).
* `xdY e y`: the `J × J` matrix `(a, c) ↦ y (e (a, c))`; `xdDetFn e x = det (xdY e (sgn ∘ x))`: the determinant of
  the sign matrix, a cube function `(ι → Bool) → ℝ` (letters outside the range of `e` are ignored).
* `XdMatchFull e f`: MSR's "matching-full" at degree `J`: a Walsh coefficient `f̂(S)` with `|S| = J` is nonzero iff
  `S = e(graph σ)` for a permutation `σ` (det and perm are examples; `XdBase` proves it for det).

## Gradings and witnesses (MSR Lemma 3.1 in Sr's word/size form)
* `XdPM τ`: `τ ⊆ DLet J` is a partial matching (rows and columns injective on `τ`).
* `XdHom e β S`: `S = e(τ')` for a partial matching `τ'` of weight `dbarBlock τ' = β`.
* `XdWit δ b jhi Q e k τ`: `|τ| = k` and some `g ∈ srClosure δ b jhi Q k` is of set form `G` with `G(e τ) ≠ 0` and
  every nonzero `G(S)`, `|S| = k`, homogeneous of the weight of `τ` ("`e τ` is reached at size `k`").

## The chain map of a split rule
* `xdBig d`: the larger child of an ordered datum, the FIRST child on ties (in case 1, `B = ∅`, so the first child).
  The tie-break is a function of the ordered datum `(F, A, B)`; Sr's closure sees the order (it slices the first and
  the second child separately), see the report on `CjdExtractOK`.
* `xdNx e b δ τ`: `e⁻¹(xdBig (δ (e τ)))` if `δ (e τ)` is admissible, else some subset of `τ` with one letter less
  (never used on chains of permutation graphs; it only makes `DbarChainOK` hold for all large `τ`).

## Faddeev-LeVerrier (the circuit)
* `xdFLB A k`: `B_0 = 1`, `B_{k+1} = A B_k + c_k • 1` with `c_k = xdFLc A k = -(tr (A B_k)) / (k+1)`.
  Theorem (`XdFL`): for `k < n`, `c_k` is the charpoly coefficient of `X^(n-1-k)`, and `det A = (-1)^n c_(n-1)`.
* `xdHorner A k = ∑_{i ≤ k} χ_(n-i) A^(k-i)` (Horner partial sums of the charpoly `χ = ∑ χ_l X^l`),
  `xdAdjS A = ∑_{k<n} X^(n-1-k) • xdHorner A k` (a matrix over `ℝ[X]`; equals `adjugate (charmatrix A)`).

## Straight-line programs over `Circuit`
* `xdVal gs o y`: value of the operand `o` after the gate list `gs` at the real point `y`.
* `XdOk t o`: `o` refers only to gates `< t`. `XdComp gs o F`: `o` is valid in `gs` and has value `F y` at every `y`.
  `XdReach gs F`: some operand computes `F` after `gs`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

/-- The matrix `(a, c) ↦ y (e (a, c))`. -/
def xdY (e : DLet J ↪ ι) (y : ι → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun a c => y (e (a, c))

/-- The determinant of the sign matrix, as a cube function. -/
noncomputable def xdDetFn (e : DLet J ↪ ι) (x : ι → Bool) : ℝ :=
  (xdY e (fun i => sgn (x i))).det

/-- Matching-full at degree `J`: `f̂(S) ≠ 0` (`|S| = J`) iff `S` is the image of a permutation graph. -/
def XdMatchFull (e : DLet J ↪ ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ S : Finset ι, S.card = J →
    (walsh f S ≠ 0 ↔ ∃ σ : Equiv.Perm (Fin J), S = (dbarGraph σ).map e)

/-- Partial matching: rows and columns are injective on `τ`. -/
def XdPM (τ : Finset (DLet J)) : Prop :=
  Set.InjOn Prod.fst (τ : Set (DLet J)) ∧ Set.InjOn Prod.snd (τ : Set (DLet J))

/-- `S` is the image of a partial matching of weight `β`. -/
def XdHom (e : DLet J ↪ ι) (β : Finset (Fin J) × Finset (Fin J)) (S : Finset ι) : Prop :=
  ∃ τ' : Finset (DLet J), S = τ'.map e ∧ XdPM τ' ∧ dbarBlock τ' = β

/-- `e τ` is reached at size `k` in the closure, by a homogeneous set-form member. -/
def XdWit (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (Q : (j : ℕ) → (Fin j → ι) → ℝ)
    (e : DLet J ↪ ι) (k : ℕ) (τ : Finset (DLet J)) : Prop :=
  τ.card = k ∧ ∃ g ∈ srClosure δ b jhi Q k, ∃ G : Finset ι → ℝ, SetForm g G ∧ G (τ.map e) ≠ 0 ∧
    ∀ S : Finset ι, S.card = k → G S ≠ 0 → XdHom e (dbarBlock τ) S

/-- The larger child of an ordered datum; the first child on ties. -/
def xdBig (d : SrDatum ι) : Finset ι := if d.B.card ≤ d.A.card then d.A else d.B

/-- The chain map of a split rule `δ`, pulled back along `e`. -/
noncomputable def xdNx (e : DLet J ↪ ι) (b : ℕ) (δ : Finset ι → SrDatum ι)
    (τ : Finset (DLet J)) : Finset (DLet J) := by
  classical
  exact if SrAdm b (τ.map e) (δ (τ.map e)) then
      (xdBig (δ (τ.map e))).preimage e e.injective.injOn
    else (Finset.exists_subset_card_eq (Nat.sub_le τ.card 1)).choose

end Det

section FL

open Polynomial

variable {n : ℕ}

/-- Faddeev-LeVerrier matrices: `B_0 = 1`, `B_{k+1} = A B_k - (tr (A B_k) / (k+1)) • 1`. -/
noncomputable def xdFLB (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => A * xdFLB A k + (-(((k : ℝ) + 1)⁻¹ * (A * xdFLB A k).trace)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Faddeev-LeVerrier scalars `c_k = -(tr (A B_k)) / (k+1)`. -/
noncomputable def xdFLc (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  -(((k : ℝ) + 1)⁻¹ * (A * xdFLB A k).trace)

/-- Horner partial sums of the characteristic polynomial: `∑_{i ≤ k} χ_(n-i) A^(k-i)`. -/
noncomputable def xdHorner (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i ∈ range (k + 1), (A.charpoly.coeff (n - i)) • A ^ (k - i)

/-- The candidate adjugate of the characteristic matrix: `∑_{k<n} X^(n-1-k) • xdHorner A k`. -/
noncomputable def xdAdjS (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  ∑ k ∈ range n, (X ^ (n - 1 - k) : ℝ[X]) • (xdHorner A k).map Polynomial.C

end FL

section SLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Value of an operand after the gate list `gs`, at the real point `y`. -/
def xdVal (gs : List (Gate ι)) (o : Opd ι) (y : ι → ℝ) : ℝ :=
  (realI y).opd ((realI y).pre gs gs.length) o

/-- The operand refers only to gates `< t`. -/
def XdOk (t : ℕ) : Opd ι → Prop
  | .var _ => True
  | .const _ => True
  | .gate k => k < t

/-- The operand `o` is valid after `gs` and computes `F`. -/
def XdComp (gs : List (Gate ι)) (o : Opd ι) (F : (ι → ℝ) → ℝ) : Prop :=
  XdOk gs.length o ∧ ∀ y, xdVal gs o y = F y

/-- Some operand computes `F` after `gs`. -/
def XdReach (gs : List (Gate ι)) (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ o, XdComp gs o F

end SLP

end GwExponent.Algebra
