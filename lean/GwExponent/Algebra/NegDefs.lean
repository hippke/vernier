-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.QtDefs

/-!
# Three negative statements: definitions (part `Neg`)

Sources: `LSH3.md` sect. 1 (Thm CE), `FORMULA.md` sect. 4 (Prop C1),
`RESPFORM.md` sect. 2.2 (Prop J). Definitions only, no theorems.

(A) Thm CE. Letters `Fin 5`: `g = 0`, `e = 1`, `u = 2`, `v = 3`, `w = 4`. Partitions (first cell given, the second cell is the
complement): `π₁ = {g,e,w | u,v}`, `π₂ = {g,e,v | u,w}`, `π₃ = {g,u | v,w,e}`.
* `negMon i j`: the exponent of the monomial `X i * X j`.
* `negNormSq p`: squared coefficient `ℓ²` norm; `negNorm p` its square root.
* `NegAlong A p`: `p` is a product of two linear forms, the first supported in `A`, the second in the complement of `A`
  (a "term along the partition `{A | Aᶜ}`"; zero forms allowed).
* `negP1 η s = (g + η e)(u + s v)`, `negP2 η s = (g + η e)(-u + s w)`, `negP3 s = (-s g)(v + w)`.

(C) Prop J uses the existing Walsh character `chi S x = ∏_{l ∈ S} sgn (x l)` of `Defs.lean`.
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- Exponent of the monomial `X i * X j`. -/
noncomputable def negMon (i j : Fin 5) : Fin 5 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1

/-- Squared coefficient `ℓ²` norm. -/
noncomputable def negNormSq (p : MvPolynomial (Fin 5) ℝ) : ℝ := ∑ m ∈ p.support, p.coeff m ^ 2

/-- Coefficient `ℓ²` norm. -/
noncomputable def negNorm (p : MvPolynomial (Fin 5) ℝ) : ℝ := Real.sqrt (negNormSq p)

/-- `p` is a term along the two-cell partition `{A | Aᶜ}`. -/
def NegAlong (A : Finset (Fin 5)) (p : MvPolynomial (Fin 5) ℝ) : Prop :=
  ∃ a b : Fin 5 → ℝ, (∀ y, y ∉ A → a y = 0) ∧ (∀ y, y ∈ A → b y = 0) ∧ p = qtLin a * qtLin b

/-- First cell of `π₁ = {g,e,w | u,v}`. -/
def negPi1 : Finset (Fin 5) := {0, 1, 4}
/-- First cell of `π₂ = {g,e,v | u,w}`. -/
def negPi2 : Finset (Fin 5) := {0, 1, 3}
/-- First cell of `π₃ = {g,u | v,w,e}`. -/
def negPi3 : Finset (Fin 5) := {0, 2}

/-- `P₁ = (g + η e)(u + s v)`. -/
noncomputable def negP1 (η s : ℝ) : MvPolynomial (Fin 5) ℝ := qtLin ![1, η, 0, 0, 0] * qtLin ![0, 0, 1, s, 0]
/-- `P₂ = (g + η e)(-u + s w)`. -/
noncomputable def negP2 (η s : ℝ) : MvPolynomial (Fin 5) ℝ := qtLin ![1, η, 0, 0, 0] * qtLin ![0, 0, -1, 0, s]
/-- `P₃ = (-s g)(v + w)`. -/
noncomputable def negP3 (s : ℝ) : MvPolynomial (Fin 5) ℝ := qtLin ![-s, 0, 0, 0, 0] * qtLin ![0, 0, 0, 1, 1]

end GwExponent.Algebra
