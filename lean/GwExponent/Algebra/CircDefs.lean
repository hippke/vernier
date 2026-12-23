-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Arithmetic circuits and their balanced-cut decomposition: shared definitions (part `Circ`)

Sources: `LOWER.md` sect. 1.1 (model) and sect. 3.2 (Thm 3.2),
`DEGREE.md` sect. 3 and 5 (Thm 3.3, Thm 5.1),
`hamilton.txt` Lemma 3.3 (balanced cuts in a circuit).
Definitions only, no theorems.

## The model

* **Circuits.** An operand (`Opd`) is a sign variable `var i`, a real constant `const c`, or a reference
  `gate k` to gate number `k` (absolute index, counted from `0`). A gate (`Gate`) is `add a b` or `mul a b`
  (fan-in 2; fan-out is unrestricted because any later gate may refer to gate `k`). A circuit is a list of
  gates and an output operand. A reference `gate k` inside gate number `t` is meant to satisfy `k < t`
  (in the output: `k < size`); an invalid reference reads as `0`, so no well-formedness predicate is needed.
  `size C` = number of gates (inputs and constants are not counted).
* **Interpretations.** `Interp ι V` gives `+`, `×`, the inputs, the constants and a default value `0` in a
  value type `V`. `I.pre gs t` is the list of the values of the first `t` gates, `I.val gs k` the value of gate
  `k`, `I.run C` the value of the output. All semantics below are interpretations, and every comparison between
  two of them is a homomorphism argument (`CircInterp`).
  - `realI y` (values in `ℝ` at the point `y`), `evalR C y`, `cubeFn C x = evalR C (sgn ∘ x)` (the cube function
    the circuit computes, a `(ι → Bool) → ℝ` as in `Defs`);
  - `polyI` (formal polynomial in `MvPolynomial ι ℝ`), `toPoly C`, `IsML p` (multilinear: every exponent `≤ 1`;
    this is hypothesis H1 for `p = toPoly C`), `sqMono S` the squarefree monomial `∏_{i ∈ S} X_i`;
  - `sqI` (coefficients of the squarefree monomials only: `Finset ι → ℝ` with the subset convolution `sconv`
    as product; this is `ℝ[X]/(X_i²)`), `sqCoef C`;
  - `compI χ` (row components, for a colouring `χ : ι → Fin j`): the value at a row set `I` is the tensor
    `compMap χ F I w = F (I.image w)` if `w` is a section on `I` (`SecOn`), else `0`; product = row
    convolution `rconv` (split `I` into two disjoint row sets). This is hamilton's "component of row
    multidegree `1_I` at every gate".
  - `termI χ` (components and canonical cut terms): a value is a pair (components, terms), where the term
    `p.2 I A` is the part of the component at a large row set `I` (`Large j I : 2j < 3|I|`) whose parse trees
    stop at a gate with row set `A`. Product rule (`tmul`): split `I = I₁ ⊔ I₂`, follow the side with more rows
    (ties: the left operand); if that side's row set is still large, recurse into its terms, otherwise stop
    there (`stopPart`: the whole component, assigned to `A = I₁`). This is hamilton's stopping rule
    "the first gate with at most 2d/3 rows", written as a semantics.
* **Canonical decomposition.** `colCoef C χ = compMap χ (sqCoef C) univ` is the colourful (one variable per row)
  coefficient tensor of the output; under H1 it equals `colTensor (cubeFn C) χ` (`CircColour`).
  `canonTerm C χ A` is the canonical term on the cut `A` (`I = univ`), `balList j` the balanced cuts,
  `balAt j k` their enumeration, `canonTs C χ k = canonTerm C χ (balAt j k)` the terms as a `Fin`-family
  (the form of `IsCutDecomp` in `CutDefs`).
* **Span.** `InSpan U t A T`: `T = ∑_{h < t} U h A ⊗ Q_h` with every `Q_h` depending only on the rows outside
  `A`; with `U h A` the row-`A` component of gate `h`, this gives flattening rank `≤ t` across `A`.
* **Critical degree.** `Jcrit m h = min {j : λ_j ≥ 1}` (`sInf`, `0` if empty), LOWER's `J_crit`;
  `hPow a m = (log m³)^a` (the regime `h = L^a`), `jTop η J = ⌊(1 + η) J⌋` (top of Thm 3.2's window).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- An operand: a sign variable, a real constant, or a reference to an earlier gate. -/
inductive Opd (ι : Type*) where
  | var (i : ι)
  | const (c : ℝ)
  | gate (k : ℕ)

/-- A fan-in-2 gate. -/
inductive Gate (ι : Type*) where
  | add (a b : Opd ι)
  | mul (a b : Opd ι)

/-- An arithmetic circuit: gates in topological order (gate `t` may refer to gates `k < t`) and an output. -/
structure Circuit (ι : Type*) where
  gates : List (Gate ι)
  out : Opd ι

/-- Size = number of gates. -/
def Circuit.size {ι : Type*} (C : Circuit ι) : ℕ := C.gates.length

/-- An interpretation of the circuit operations in a value type `V`. -/
structure Interp (ι : Type*) (V : Type*) where
  add : V → V → V
  mul : V → V → V
  var : ι → V
  const : ℝ → V
  zero : V

namespace Interp

variable {ι V : Type*}

/-- Value of an operand, given the list `vs` of the values of the gates so far (invalid references read `zero`). -/
def opd (I : Interp ι V) (vs : List V) : Opd ι → V
  | .var i => I.var i
  | .const c => I.const c
  | .gate k => vs.getD k I.zero

/-- Value of a gate, given the values `vs` of the earlier gates. -/
def step (I : Interp ι V) (vs : List V) : Gate ι → V
  | .add a b => I.add (I.opd vs a) (I.opd vs b)
  | .mul a b => I.mul (I.opd vs a) (I.opd vs b)

/-- Values of the first `t` gates (a list of length `t`). -/
def pre (I : Interp ι V) (gs : List (Gate ι)) : ℕ → List V
  | 0 => []
  | t + 1 => I.pre gs t ++ [match gs[t]? with
      | some g => I.step (I.pre gs t) g
      | none => I.zero]

/-- Value of gate `k` (`zero` if `k ≥ gs.length`). -/
def val (I : Interp ι V) (gs : List (Gate ι)) (k : ℕ) : V := (I.pre gs (k + 1)).getD k I.zero

/-- Value of the output. -/
def run (I : Interp ι V) (C : Circuit ι) : V := I.opd (I.pre C.gates C.gates.length) C.out

end Interp

section Semantics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real evaluation at the point `y`. -/
def realI (y : ι → ℝ) : Interp ι ℝ where
  add := (· + ·)
  mul := (· * ·)
  var := y
  const := id
  zero := 0

/-- The value of the circuit at `y : ι → ℝ`. -/
def evalR (C : Circuit ι) (y : ι → ℝ) : ℝ := (realI y).run C

/-- The cube function computed by the circuit (inputs `sgn (x i) = ±1`). -/
noncomputable def cubeFn (C : Circuit ι) (x : ι → Bool) : ℝ := evalR C (fun i => sgn (x i))

/-- Formal evaluation in `MvPolynomial ι ℝ`. -/
noncomputable def polyI : Interp ι (MvPolynomial ι ℝ) where
  add := (· + ·)
  mul := (· * ·)
  var := MvPolynomial.X
  const := MvPolynomial.C
  zero := 0

/-- The formal polynomial of the circuit's output. -/
noncomputable def toPoly (C : Circuit ι) : MvPolynomial ι ℝ := polyI.run C

/-- Multilinear polynomial: every exponent of every monomial in the support is at most 1 (H1). -/
def IsML (p : MvPolynomial ι ℝ) : Prop := ∀ m ∈ p.support, ∀ i, m i ≤ 1

/-- The squarefree monomial `∏_{i ∈ S} X_i` as an exponent vector. -/
noncomputable def sqMono (S : Finset ι) : ι →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

/-- Subset convolution `(F ⋆ G)(S) = ∑_{T ⊆ S} F(T) G(S \ T)` (product in `ℝ[X]/(X_i²)`). -/
def sconv (F G : Finset ι → ℝ) (S : Finset ι) : ℝ := ∑ T ∈ S.powerset, F T * G (S \ T)

/-- Squarefree-coefficient semantics. -/
def sqI : Interp ι (Finset ι → ℝ) where
  add := fun F G S => F S + G S
  mul := sconv
  var := fun i S => if S = {i} then 1 else 0
  const := fun c S => if S = ∅ then c else 0
  zero := fun _ => 0

/-- Coefficients of the squarefree monomials of the output (`= coeff (sqMono S) (toPoly C)`, `CircPolyHom`). -/
def sqCoef (C : Circuit ι) : Finset ι → ℝ := sqI.run C

end Semantics

section Components

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- `w` is a section on the row set `I`: row `c ∈ I` carries a variable of colour `c`. -/
def SecOn (χ : ι → Fin j) (I : Finset (Fin j)) (w : Fin j → ι) : Prop := ∀ c ∈ I, χ (w c) = c

/-- Row-`I` component tensor of a squarefree coefficient vector `F`. -/
noncomputable def compMap (χ : ι → Fin j) (F : Finset ι → ℝ) (I : Finset (Fin j)) (w : Fin j → ι) : ℝ := by
  classical
  exact if SecOn χ I w then F (I.image w) else 0

/-- Row convolution: `(P ⋆ Q)(I) = ∑_{I₁ ⊆ I} P(I₁) Q(I \ I₁)` (pointwise in the word). -/
def rconv (P Q : Finset (Fin j) → (Fin j → ι) → ℝ) (I : Finset (Fin j)) (w : Fin j → ι) : ℝ :=
  ∑ I1 ∈ I.powerset, P I1 w * Q (I \ I1) w

/-- Row-component semantics (hamilton Lemma 3.3, first paragraph of the proof). -/
noncomputable def compI (χ : ι → Fin j) : Interp ι (Finset (Fin j) → (Fin j → ι) → ℝ) where
  add := fun P Q I w => P I w + Q I w
  mul := rconv
  var := fun i => compMap χ (sqI.var i)
  const := fun c => compMap χ (sqI.const c)
  zero := fun _ _ => 0

/-- A row set is large if it has more than `2j/3` rows. -/
def Large (j : ℕ) (I : Finset (Fin j)) : Prop := 2 * j < 3 * I.card

instance (j : ℕ) (I : Finset (Fin j)) : Decidable (Large j I) := by
  unfold Large; infer_instance

/-- Values of the term semantics: (components by row set, terms by (row set, stopping set)). -/
abbrev TVal (ι : Type*) (j : ℕ) :=
  (Finset (Fin j) → (Fin j → ι) → ℝ) × (Finset (Fin j) → Finset (Fin j) → (Fin j → ι) → ℝ)

/-- The contribution of one factor to the term at stopping set `A`: recurse if `I₁` is large, else stop here. -/
noncomputable def stopPart (p : TVal ι j) (I1 A : Finset (Fin j)) (w : Fin j → ι) : ℝ :=
  if Large j I1 then p.2 I1 A w else if A = I1 then p.1 I1 w else 0

/-- Product in the term semantics: follow the factor with more rows (ties: left). -/
noncomputable def tmul (p q : TVal ι j) : TVal ι j :=
  (rconv p.1 q.1, fun I A w =>
    if Large j I then
      ∑ I1 ∈ I.powerset,
        (if (I \ I1).card ≤ I1.card then stopPart p I1 A w * q.1 (I \ I1) w
          else p.1 I1 w * stopPart q (I \ I1) A w)
    else 0)

/-- Term semantics (hamilton Lemma 3.3, parse trees grouped by their stopping gate). -/
noncomputable def termI (χ : ι → Fin j) : Interp ι (TVal ι j) where
  add := fun p q => (fun I w => p.1 I w + q.1 I w, fun I A w => p.2 I A w + q.2 I A w)
  mul := tmul
  var := fun i => (compMap χ (sqI.var i), fun _ _ _ => 0)
  const := fun c => (compMap χ (sqI.const c), fun _ _ _ => 0)
  zero := (fun _ _ => 0, fun _ _ _ => 0)

/-- Colourful coefficient tensor of the output: `sqCoef C (image w)` on sections `w`, else `0`. -/
noncomputable def colCoef (C : Circuit ι) (χ : ι → Fin j) : (Fin j → ι) → ℝ :=
  compMap χ (sqCoef C) univ

/-- Canonical term of the output on the cut `A`. -/
noncomputable def canonTerm (C : Circuit ι) (χ : ι → Fin j) (A : Finset (Fin j)) : (Fin j → ι) → ℝ :=
  ((termI χ).run C).2 univ A

/-- Row-`A` component of gate `h` (the left factors of the canonical terms). -/
noncomputable def cval (C : Circuit ι) (χ : ι → Fin j) (h : ℕ) (A : Finset (Fin j)) : (Fin j → ι) → ℝ :=
  (compI χ).val C.gates h A

/-- `T = ∑_{h < t} U h A ⊗ Q_h`, each `Q_h` depending only on the rows outside `A`. -/
def InSpan (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (t : ℕ) (A : Finset (Fin j))
    (T : (Fin j → ι) → ℝ) : Prop :=
  ∃ Q : ℕ → (Fin j → ι) → ℝ, (∀ h, RowsDep Aᶜ (Q h)) ∧ ∀ w, T w = ∑ h ∈ range t, U h A w * Q h w

end Components

section Enumeration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The balanced cuts of `Fin j`. -/
noncomputable def balList (j : ℕ) : Finset (Finset (Fin j)) := by
  classical
  exact univ.filter (fun A : Finset (Fin j) => Balanced A)

/-- Number of balanced cuts. -/
noncomputable def nBal (j : ℕ) : ℕ := (balList j).card

/-- Enumeration of the balanced cuts. -/
noncomputable def balAt (j : ℕ) (k : Fin (nBal j)) : Finset (Fin j) := ((balList j).equivFin.symm k).1

/-- The canonical terms as a `Fin`-indexed family. -/
noncomputable def canonTs {j : ℕ} (C : Circuit ι) (χ : ι → Fin j) (k : Fin (nBal j)) :
    (Fin j → ι) → ℝ :=
  canonTerm C χ (balAt j k)

end Enumeration

/-- LOWER's critical degree `J_crit = min {j : λ_j ≥ 1}` (`0` if no such `j`). -/
noncomputable def Jcrit (m : ℕ) (h : ℝ) : ℕ := sInf {j : ℕ | 1 ≤ lamJ m h j}

/-- The chirp amplitude of the asymptotic regime: `h = L^a` with `L = log n`, `n = m³`. -/
noncomputable def hPow (a : ℝ) (m : ℕ) : ℝ := Real.log ((m : ℝ) ^ 3) ^ a

/-- Top of the degree window `⌊(1 + η) J⌋`. -/
noncomputable def jTop (η : ℝ) (J : ℕ) : ℕ := ⌊(1 + η) * (J : ℝ)⌋₊

end GwExponent.Algebra
