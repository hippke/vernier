-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Part `Cjd`: the correlation theorem for the determinant (Conjecture D' of MSR): definitions

Source: `CONJD.md` sect. 1, 2 (Lemma C1, chains, Lemma C2, Theorem C, Cor C.1) and sect. 6.
Definitions only, no theorems, no sorry. Builds on part `Dbar` (`DLet j`, `dbarGraph`, `detCoef`, `dbarCross`,
`dbarWin`, `DbarChainOK`).

## Conventions
* Coefficient vectors `g : Finset (DLet j) → ℝ` (multilinear forms, coefficient inner product `g ⬝ᵥ h`).
  Real scalars (not `ℚ` as in `Dbar`): Theorem C needs orthonormal bases (`CjdOrtho`).
* A "matching-supported" polynomial is given by its coefficients `c : Equiv.Perm (Fin j) → ℝ`:
  `cjdPoly c M = ∑_σ [graph σ = M] c σ` (`c = sign` gives `det_j`, `CjdPolyNorm.cjd_poly_det`).
* The split rule enters only through the chain map `nx` ("the continuing big part of `δ(τ)`", as in `Dbar`)
  and `cjdCr nx κ M = dbarCross nx κ j M`, the crossing set of the size-`j` set `M` (the end `τ_m` of its path).
  CONJD's path weights `2^(-e)` (ties) are replaced by a deterministic `nx` (one path per `M`, weight `1`).

## Extraction (CONJD Lemma C1 composed along the path, (P5))
* `cjdExt nx κ D g α = g (α ∪ D)` if `α ∩ D = ∅`, `|α ∪ D| = j` and the crossing set of `α ∪ D` is `α`;
  else `0`. For a path type `t` with `rest(t) = D` this is CONJD's `c_t(g)`, summed over the types with the same
  union `D` (their supports are disjoint: `α` determines the path of `α ∪ D`).
* `CjdExtractOK U nx κ`: every `g ∈ U j` has `cjdExt nx κ D g ∈ U (j - |D|)` for every `D` (named hypothesis:
  CONJD Lemma C1 + (P5) for a `δ`-consistent family; not derived here).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- The matching-supported polynomial with coefficients `c σ` on the monomials `graph σ`. -/
def cjdPoly (c : Equiv.Perm (Fin j) → ℝ) : Finset (DLet j) → ℝ :=
  fun M => ∑ σ : Equiv.Perm (Fin j), if dbarGraph σ = M then c σ else 0

/-- The crossing set of a size-`j` letter set: follow `nx` while the size is `> κ` (fuel `j`). -/
def cjdCr (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ) (M : Finset (DLet j)) : Finset (DLet j) :=
  dbarCross nx κ j M

/-- Total extraction along the paths with rest set `D` (CONJD Lemma C1 composed, (P5)). -/
def cjdExt (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ) (D : Finset (DLet j))
    (g : Finset (DLet j) → ℝ) : Finset (DLet j) → ℝ :=
  fun α => if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α then g (α ∪ D) else 0

/-- Consistency of a family `U k` with the rule (CONJD Lemma C1 + (P5)), as a named hypothesis. -/
def CjdExtractOK (U : ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ) : Prop :=
  ∀ g ∈ U j, ∀ D : Finset (DLet j), cjdExt nx κ D g ∈ U (j - D.card)

end GwExponent.Algebra
