-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Laminar cut families: shared definitions (part Lam)

Source: `QCANCEL.md` sect. 2 (Thm L, Cor 2.2). Tensors, cuts, `CutRankLE`, `IsCutDecomp`, `nuR`
are those of `CutDefs` (rows `κ`, words `κ → ι`, cut = `A : Finset κ`).

Proof route (deviation: sharper than the notes). Orient every cut by a fixed row `c₀` (side `X_k` not containing `c₀`): pairwise
non-crossing cuts give a laminar family of sides. Process the terms in order of increasing `|X_k|` (`Tuple.sort`): then every
earlier side is contained in, or disjoint from, every later side (`NestOrdered`). Greedy step for the first term: let `e` be an
orthonormal-or-zero basis of the column space of `x_0` across `X_0`, `Π = P_e ⊗ I` (`projX`); put `t_0 = Π g` (rank `≤ R` on
`X_0`), replace `g` by `(1 - Π) g` and each later term `x_l` by `(1 - Π) x_l` (rank on `X_l` preserved because `X_0 ⊆ X_l` or
`X_0 ⊆ X_lᶜ`; `(1 - Π) x_0 = 0`). Pythagoras at each step gives `∑ ‖t_k‖² = ‖f‖²`, hence `∑ ‖t_k‖ ≤ √K ‖f‖` with **no depth
factor** (the notes' `√(L K)` is a lossy count of the same construction) and no need to merge repeated cuts.

Definitions.
* `Crosses A B`: all four of `A ∩ B`, `A ∩ Bᶜ`, `Aᶜ ∩ B`, `Aᶜ ∩ Bᶜ` nonempty.
* `NestOrdered X`: `∀ k < l, X k ⊆ X l ∨ Disjoint (X k) (X l)`.
* `orient c₀ A`: the side of `A` not containing the row `c₀`.
* `glue X a w`: the word `w` with its `X`-rows replaced by `a : SideA X → ι`.
* `projX X e S`: `(P_e ⊗ I) S`, `P_e = ∑_r e_r e_rᵀ` acting on the `X`-rows:
  `projX X e S w = ∑_r e_r(w|_X) ∑_a e_r(a) S(glue X a w)`.
* `OrthoZ e`: pairwise orthogonal, each `e r` a unit vector or `0` (the output form of `CutOrtho.exists_orth_factor`).
-/

open Finset

namespace GwExponent.Algebra

section Lam

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Two cuts cross: all four intersections of sides are nonempty. -/
def Crosses (A B : Finset κ) : Prop :=
  (A ∩ B).Nonempty ∧ (A ∩ Bᶜ).Nonempty ∧ (Aᶜ ∩ B).Nonempty ∧ (Aᶜ ∩ Bᶜ).Nonempty

/-- Every earlier side is contained in, or disjoint from, every later side. -/
def NestOrdered {K : ℕ} (X : Fin K → Finset κ) : Prop :=
  ∀ k l : Fin K, k < l → X k ⊆ X l ∨ Disjoint (X k) (X l)

/-- The side of the cut `A` that does not contain the row `c₀`. -/
def orient (c₀ : κ) (A : Finset κ) : Finset κ := if c₀ ∈ A then Aᶜ else A

/-- Replace the `X`-rows of `w` by `a`. -/
def glue (X : Finset κ) (a : SideA X → ι) (w : κ → ι) : κ → ι :=
  (splitW X).symm (a, (splitW X w).2)

/-- `(P_e ⊗ I) S` with `P_e = ∑_r e_r e_rᵀ` acting on the rows in `X`. -/
noncomputable def projX (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) (S : (κ → ι) → ℝ) :
    (κ → ι) → ℝ :=
  fun w => ∑ r, e r (splitW X w).1 * ∑ a, e r a * S (glue X a w)

end Lam

/-- Orthonormal-or-zero family. -/
def OrthoZ {α : Type*} [Fintype α] {R : ℕ} (e : Fin R → α → ℝ) : Prop :=
  (∀ k l, k ≠ l → ∑ a, e k a * e l a = 0) ∧ ∀ k, ∑ a, e k a ^ 2 = 1 ∨ e k = 0

end GwExponent.Algebra
