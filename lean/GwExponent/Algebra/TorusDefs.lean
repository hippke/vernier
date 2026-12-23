-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Part `Torus`: circuits with ill-conditioned constants (torus degenerations), shared definitions

Source: `DEBORDER.md` sect. 1 (Lemma 1.2, weight grading), sect. 2 (Construction 2.2),
sect. 3 (Thm 2, Prop 3), sect. 5 (Thm F). Definitions only, no theorems.

## Weights
`ω : ι → ℕ` are the torus weights of the letters, `λ(δ) = diag(δ^{ω_i})`. The weight of a word `w` on the row set `I`
is `wt ω I w = ∑_{k ∈ I} ω (w k)`. `wtComp ω q T` is the weight-`q` component of a tensor on `j` rows (all rows),
`scaleT ω δ T = λ(δ)^{⊗j} T` (`w ↦ δ^{wt w} T w`). Distinct weights have disjoint supports, which is the orthogonality
of DEBORDER sect. 1 ("weight grading").

## Construction 2.2 (torus grading) in the `Circ` model
Every gate `t` of `C1` gets a block of `grB Q = (Q+1)²` gates, at indices `grB Q · t + pos`, `pos < (Q+1)²`.
Inside the block, component `q ≤ Q` occupies the positions `q² … q² + 2q` (`q = Nat.sqrt pos`, `r = pos - q²`):
* `C1`-gate `mul a b`: positions `q² + l`, `l ≤ q`, hold the products `a^(l) × b^(q-l)`; positions `q² + q + l`,
  `1 ≤ l ≤ q`, hold the partial sums `s_l = s_{l-1} + m_l` (`s_0 = m_0` at `q²`). The result is at `q² + 2q`.
* `C1`-gate `add a b`: position `q² + 2q` holds `a^(q) + b^(q)`; the other positions are dummies `0 + 0`.
So the weight-`q` component of gate `t` is gate `grRes Q t q = grB Q · t + (q² + 2q)` in every case. Operands:
`(var i)^(q) = var i` if `ω i = q`, else the constant `0`; `(const c)^(0) = const c`, `(const c)^(q) = 0` for `q > 0`;
`(gate k)^(q) = gate (grRes Q k q)` if `k < t` (a valid reference of gate `t`), else `0` (an invalid reference reads `0`
in `C1` as well). The graded circuit `grCirc C1 ω Q q` has these `(Q+1)² · size C1` gates and output `out^(q)`.

## Assembly circuits
* `catCirc gs C`: the gates `gs` followed by the gates of `C`, references of `C` shifted by `|gs|`, output = output of
  `C`. It computes what `C` computes (every interpretation), and its own spaces contain those of any circuit with gates
  `gs` (the bond generators of a prefix do not change). DEBORDER's repaired circuit is `catCirc (grGates C1 ω Q) C`:
  the graded gates next to the original circuit (the notes' version, graded gates plus one output gate
  `∑_q δ^q out^(q)`, computes only a truncation of `p(δ)`, see the design report).
* `scaleCirc C1 ω δ`: `C1` composed with the rescaling `x_i ↦ δ^{ω_i} x_i`: `|ι|` prefix gates
  `mul (const δ^{ω_i}) (var i)` (enumerated by `Fintype.equivFin ι`), then the gates of `C1` with `var i` replaced by a
  reference to its prefix gate and gate references shifted by `|ι|`. Size `|ι| + size C1`.
-/

open Finset

namespace GwExponent.Algebra

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of the word `w` on the row set `I`: `∑_{k ∈ I} ω (w k)`. -/
def wt {j : ℕ} (ω : ι → ℕ) (I : Finset (Fin j)) (w : Fin j → ι) : ℕ := ∑ k ∈ I, ω (w k)

/-- Weight-`q` component of a tensor on `j` rows. -/
def wtComp {j : ℕ} (ω : ι → ℕ) (q : ℕ) (T : (Fin j → ι) → ℝ) (w : Fin j → ι) : ℝ :=
  if wt ω univ w = q then T w else 0

/-- `λ(δ)^{⊗j} T`: `w ↦ δ^{wt w} T w`. -/
def scaleT {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (T : (Fin j → ι) → ℝ) (w : Fin j → ι) : ℝ :=
  δ ^ wt ω univ w * T w

end Weights

section Grading

variable {ι : Type*}

/-- Block length `(Q+1)²` of the torus-graded circuit. -/
def grB (Q : ℕ) : ℕ := (Q + 1) * (Q + 1)

/-- Index of the weight-`q` component of gate `t`: `grB Q · t + (q² + 2q)`. -/
def grRes (Q t q : ℕ) : ℕ := grB Q * t + (q * q + 2 * q)

/-- Weight-`q` component of an operand of gate `t` (Construction 2.2). -/
def grOpd (ω : ι → ℕ) (Q t : ℕ) : Opd ι → ℕ → Opd ι
  | .var i, q => if ω i = q then .var i else .const 0
  | .const c, q => if q = 0 then .const c else .const 0
  | .gate k, q => if k < t then .gate (grRes Q k q) else .const 0

/-- Gate at position `pos` of the block of gate `t` (Construction 2.2, layout in the header). -/
def grGate (C1 : Circuit ι) (ω : ι → ℕ) (Q t pos : ℕ) : Gate ι :=
  match C1.gates[t]? with
  | some (.mul a b) =>
    if pos - Nat.sqrt pos * Nat.sqrt pos ≤ Nat.sqrt pos then
      .mul (grOpd ω Q t a (pos - Nat.sqrt pos * Nat.sqrt pos))
        (grOpd ω Q t b (Nat.sqrt pos - (pos - Nat.sqrt pos * Nat.sqrt pos)))
    else
      .add (.gate (if pos - Nat.sqrt pos * Nat.sqrt pos = Nat.sqrt pos + 1
          then grB Q * t + Nat.sqrt pos * Nat.sqrt pos else grB Q * t + pos - 1))
        (.gate (grB Q * t + Nat.sqrt pos * Nat.sqrt pos + (pos - Nat.sqrt pos * Nat.sqrt pos - Nat.sqrt pos)))
  | some (.add a b) =>
    if pos - Nat.sqrt pos * Nat.sqrt pos = 2 * Nat.sqrt pos then
      .add (grOpd ω Q t a (Nat.sqrt pos)) (grOpd ω Q t b (Nat.sqrt pos))
    else .add (.const 0) (.const 0)
  | none => .add (.const 0) (.const 0)

/-- The gates of the torus-graded circuit: gate `n` is `grGate (n / grB Q) (n % grB Q)`. -/
def grGates (C1 : Circuit ι) (ω : ι → ℕ) (Q : ℕ) : List (Gate ι) :=
  (List.range (C1.size * grB Q)).map (fun n => grGate C1 ω Q (n / grB Q) (n % grB Q))

/-- Weight-`q` component of the output operand. -/
def grOut (C1 : Circuit ι) (ω : ι → ℕ) (Q q : ℕ) : Opd ι := grOpd ω Q C1.size C1.out q

/-- The torus-graded circuit `C1^gr` with output `out^(q)`. -/
def grCirc (C1 : Circuit ι) (ω : ι → ℕ) (Q q : ℕ) : Circuit ι := ⟨grGates C1 ω Q, grOut C1 ω Q q⟩

end Grading

section Assembly

variable {ι : Type*}

/-- Shift gate references by `n` (inputs and constants unchanged). -/
def shO (n : ℕ) : Opd ι → Opd ι
  | .var i => .var i
  | .const c => .const c
  | .gate k => .gate (n + k)

/-- Shift both operands of a gate. -/
def shG (n : ℕ) : Gate ι → Gate ι
  | .add a b => .add (shO n a) (shO n b)
  | .mul a b => .mul (shO n a) (shO n b)

/-- The gates `gs` followed by the circuit `C` (shifted); the output is that of `C`. -/
def catCirc (gs : List (Gate ι)) (C : Circuit ι) : Circuit ι :=
  ⟨gs ++ C.gates.map (shG gs.length), shO gs.length C.out⟩

variable [Fintype ι]

/-- Operand of `C1` inside `scaleCirc`: inputs read their prefix scaling gate, references shift by `|ι|`. -/
noncomputable def scO : Opd ι → Opd ι
  | .var i => .gate (Fintype.equivFin ι i)
  | .const c => .const c
  | .gate k => .gate (Fintype.card ι + k)

/-- Gate of `C1` inside `scaleCirc`. -/
noncomputable def scG : Gate ι → Gate ι
  | .add a b => .add (scO a) (scO b)
  | .mul a b => .mul (scO a) (scO b)

/-- The prefix scaling gates `mul (const δ^{ω_i}) (var i)`, in the order of `Fintype.equivFin ι`. -/
noncomputable def scPre (ω : ι → ℕ) (δ : ℝ) : List (Gate ι) :=
  (List.finRange (Fintype.card ι)).map
    (fun k => .mul (.const (δ ^ ω ((Fintype.equivFin ι).symm k))) (.var ((Fintype.equivFin ι).symm k)))

/-- `C1(λ(δ) x)` as a circuit of the `Circ` model. -/
noncomputable def scaleCirc (C1 : Circuit ι) (ω : ι → ℕ) (δ : ℝ) : Circuit ι :=
  ⟨scPre ω δ ++ C1.gates.map scG, scO C1.out⟩

/-- The interpretation `I` with every input `x_i` replaced by `δ^{ω_i} · x_i` (computed by `I`'s own operations). -/
def scVarI {V : Type*} (I : Interp ι V) (ω : ι → ℕ) (δ : ℝ) : Interp ι V :=
  { I with var := fun i => I.mul (I.const (δ ^ ω i)) (I.var i) }

end Assembly

end GwExponent.Algebra
