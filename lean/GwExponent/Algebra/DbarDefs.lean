-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Determinant barrier (part `Dbar`): shared definitions

Source: `MSR.md` sect. 3 (matching-full polynomials, Lemma 3.1, Theorem D)
and sect. 8 (Lean notes). Definitions only, no theorems, no sorry.

## Letters, permutation graphs, the determinant's coefficients
* `DLet j = Fin j × Fin j`: letter `(a, c)` = entry in row `a`, column `c`.
* `dbarGraph σ = {(σ i, i) : i}`: the letter set of the monomial `∏_i X (σ i) i` of
  `Matrix.det_apply` (Mathlib's convention `det M = ∑ σ, sign σ • ∏ i, M (σ i) i`).
* `detCoef M = ∑_σ [dbarGraph σ = M] sign σ`: the coefficient of the squarefree monomial `∏_{l ∈ M} X_l`
  in `det_j` (graphs of distinct permutations are distinct, so at most one term is nonzero).
  `DbarPoly` proves that this is the `MvPolynomial` coefficient of Mathlib's `Matrix.det`.

## Flattenings
* `dbarFlat A`: the coefficient matrix of `det_j` across the bipartition `(A, Aᶜ)` of the letters:
  rows and columns are indexed by ALL letter sets; entry `(S, T)` is `detCoef (S ∪ T)` if `S ⊆ A` and
  `T ⊆ Aᶜ`, else `0` (the extra zero rows and columns do not change the rank).
* `dbarRows R`: the letters in the rows `R` (the "row-aligned" bipartition).

## Gradings (MSR Theorem D, `w(a, c) = (e_a, e'_c)`)
* `dbarBlock τ = (rows of τ, columns of τ)`: the weight of a letter set.
* `dbarBlocks A`: the weights `dbarBlock (graph σ ∩ A)` over all permutations `σ`.

## Chains (MSR Theorem D, "Chains" and "Crossing")
* `nx : Finset (DLet j) → Finset (DLet j)`: "the largest big part of `δ(τ)`" of a split rule, as data.
* `dbarCross nx κ n τ`: follow `τ ↦ nx τ` while the size is `> κ`, with fuel `n`.
* `dbarWin m0 b κ`: the window `W_κ = {k : max(m0, ⌈(κ - b + 2)/2⌉) ≤ k ≤ κ}` (MSR: `m0 = 8`), written
  without division: `m0 ≤ k`, `κ + 2 ≤ 2k + b`, `k ≤ κ`.
* `dbarHomPart g β`: the weight-`β` part of a coefficient vector `g : Finset (DLet j) → ℚ`.
-/

open Finset

namespace GwExponent.Algebra

/-- Letters of the `j × j` determinant: `(row, column)`. -/
abbrev DLet (j : ℕ) := Fin j × Fin j

variable {j : ℕ}

/-- Letter set of the monomial `∏ i, X (σ i) i` (Mathlib's `Matrix.det_apply` convention). -/
def dbarGraph (σ : Equiv.Perm (Fin j)) : Finset (DLet j) :=
  univ.image (fun i => (σ i, i))

/-- Coefficient of the squarefree monomial with letter set `M` in `det_j`. -/
def detCoef (M : Finset (DLet j)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin j), if dbarGraph σ = M then ((Equiv.Perm.sign σ : ℤˣ) : ℤ) else 0

/-- Coefficient matrix (flattening) of `det_j` across the bipartition `(A, Aᶜ)`. -/
def dbarFlat (A : Finset (DLet j)) : Matrix (Finset (DLet j)) (Finset (DLet j)) ℚ :=
  fun S T => if S ⊆ A ∧ T ⊆ univ \ A then ((detCoef (S ∪ T) : ℤ) : ℚ) else 0

/-- The letters in the rows `R`. -/
def dbarRows (R : Finset (Fin j)) : Finset (DLet j) :=
  univ.filter (fun l => l.1 ∈ R)

/-- Weight of a letter set: (row set, column set). -/
def dbarBlock (τ : Finset (DLet j)) : Finset (Fin j) × Finset (Fin j) :=
  (τ.image Prod.fst, τ.image Prod.snd)

/-- The weights of the `A`-parts of all permutation graphs. -/
def dbarBlocks (A : Finset (DLet j)) : Finset (Finset (Fin j) × Finset (Fin j)) :=
  univ.image (fun σ : Equiv.Perm (Fin j) => dbarBlock (dbarGraph σ ∩ A))

/-- Follow the chain `τ ↦ nx τ` while `|τ| > κ` (fuel `n`). -/
def dbarCross (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ) :
    ℕ → Finset (DLet j) → Finset (DLet j)
  | 0, τ => τ
  | n + 1, τ => if τ.card ≤ κ then τ else dbarCross nx κ n (nx τ)

/-- The window `W_κ = {k : max(m0, ⌈(κ - b + 2)/2⌉) ≤ k ≤ κ}`. -/
def dbarWin (m0 b κ : ℕ) : Finset ℕ :=
  (range (κ + 1)).filter (fun k => m0 ≤ k ∧ κ + 2 ≤ 2 * k + b)

/-- Weight-`β` part of a coefficient vector on letter sets. -/
def dbarHomPart (g : Finset (DLet j) → ℚ) (β : Finset (Fin j) × Finset (Fin j)) :
    Finset (DLet j) → ℚ :=
  fun τ => if dbarBlock τ = β then g τ else 0

/-- Hypotheses on the chain map `nx` (MSR Thm D, "Sizes"), for letter sets of size `≥ kL`:
`nx τ ⊆ τ`, `|nx τ| < |τ|`, `|nx τ| ≥ m0`, `2 |nx τ| ≥ |τ| - b + 1`. -/
def DbarChainOK (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL : ℕ) : Prop :=
  ∀ τ : Finset (DLet j), kL ≤ τ.card →
    nx τ ⊆ τ ∧ (nx τ).card < τ.card ∧ m0 ≤ (nx τ).card ∧ τ.card + 1 ≤ 2 * (nx τ).card + b

/-- Closure-as-data hypotheses of MSR Lemma 3.1 for a family `U k` of coefficient spaces:
(graded) every `U k` is closed under taking weight parts;
(generator) some `g ∈ U j` has `g (graph σ) ≠ 0` for every `σ` (matching-full `P_j`);
(transfer, Lemma 3.1 (b)) if `g ∈ U k`, `|τ| = k ≥ kL`, `g τ ≠ 0`, then `nx τ` is reached in `U |nx τ|`. -/
def DbarClosureOK (U : ℕ → Submodule ℚ (Finset (DLet j) → ℚ))
    (nx : Finset (DLet j) → Finset (DLet j)) (kL : ℕ) : Prop :=
  (∀ k, ∀ g ∈ U k, ∀ β, dbarHomPart g β ∈ U k) ∧
  (∃ g ∈ U j, ∀ σ : Equiv.Perm (Fin j), g (dbarGraph σ) ≠ 0) ∧
  (∀ k, kL ≤ k → ∀ g ∈ U k, ∀ τ : Finset (DLet j), τ.card = k → g τ ≠ 0 →
    ∃ h ∈ U (nx τ).card, h (nx τ) ≠ 0)

end GwExponent.Algebra
