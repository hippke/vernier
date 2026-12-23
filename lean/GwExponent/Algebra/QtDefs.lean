-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.Defs

/-!
# Exact three-term identities of products of linear forms: definitions (part `Qt`)

Source: `QTERM.md` sect. 1 (Lemma E3) and sect. 6 item 1.
Definitions only, no theorems.

Setting: `σ` a finite letter set, `k` a field, polynomials in `MvPolynomial σ k`.
* `qtLin v = ∑ y, C (v y) * X y`: the homogeneous linear form with coefficient vector `v : σ → k`.
* `QtTerm w` (`w : Fin m → σ → k`): the `m` factors are nonzero and have pairwise DISJOINT supports
  (a "term along a partition" in the notes: the cells are the supports, padded arbitrarily; zero coefficients allowed).
* `qtProd w = ∏ i, qtLin (w i)`: the term itself (degree `m`).
* `qtSubst u x`: the `k`-algebra map `X x ↦ X x - (u x)⁻¹ • qtLin u`, `X y ↦ X y` (y ≠ x): "working modulo the form
  `qtLin u`" by eliminating the letter `x` (it kills `qtLin u` when `u x ≠ 0`).
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- The homogeneous linear form with coefficient vector `v`. -/
noncomputable def qtLin (v : σ → k) : MvPolynomial σ k := ∑ y, C (v y) * X y

/-- A term: nonzero linear factors with pairwise disjoint supports. -/
def QtTerm {m : ℕ} (w : Fin m → σ → k) : Prop :=
  (∀ i, w i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ y, w i y ≠ 0 → w j y = 0

/-- The product of the factors of a term. -/
noncomputable def qtProd {m : ℕ} (w : Fin m → σ → k) : MvPolynomial σ k := ∏ i, qtLin (w i)

/-- Elimination of the letter `x` modulo the form `qtLin u`. -/
noncomputable def qtSubst (u : σ → k) (x : σ) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval (fun y => if y = x then X x - C (u x)⁻¹ * qtLin u else X y)

/-! The quadratic identity `(x1+x2)(x3+x4) - (x1+x3)(x2+x4) - (x1-x4)(x3-x2) = 0` as three terms of degree 2 on the letters
`Fin 4` (letters `x1..x4` are `0..3`), along the three pairings `{01|23}`, `{02|13}`, `{03|12}`. -/

/-- `(x1 + x2) (x3 + x4)`. -/
def qtQ1 : Fin 2 → Fin 4 → k := ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- `(-x1 - x3) (x2 + x4)`. -/
def qtQ2 : Fin 2 → Fin 4 → k := ![![-1, 0, -1, 0], ![0, 1, 0, 1]]

/-- `(-x1 + x4) (-x2 + x3)`. -/
def qtQ3 : Fin 2 → Fin 4 → k := ![![-1, 0, 0, 1], ![0, -1, 1, 0]]

/-! ### Sign Hankel determinant (Lemma W1) -/

open GwExponent.Streaming

/-- The anti-diagonal index `a + b` of a `d × d` Hankel matrix, in `Fin (2d-1)`. -/
def qtHankIdx (d : ℕ) (a b : Fin d) : Fin (2 * d - 1) := ⟨a.val + b.val, by omega⟩

/-- The sign Hankel matrix `(sgn x_(a+b))_(a,b)`. -/
noncomputable def qtSignHankel (d : ℕ) (x : Fin (2 * d - 1) → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => sgn (x (qtHankIdx d a b))

/-- The anti-diagonals met an odd number of times by `σ`. -/
def qtOddSet (d : ℕ) (σ : Equiv.Perm (Fin d)) : Finset (Fin (2 * d - 1)) :=
  Finset.univ.filter fun l => Odd (Finset.univ.filter fun a => qtHankIdx d a (σ a) = l).card

end GwExponent.Algebra
