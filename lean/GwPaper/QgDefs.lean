-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Group Qg: definitions of the gate model, Grover search and the BBHT schedule (`QgDefs`)

Source: paper, Appendix C ("A fault-tolerant quantum computer can beat the
D^12 scaling: a randomised Grover search (Boyer et al. 1998) over the O(L^5) spin columns, ..."), and
the quantum-search notes sect. 2.  All definitions here are complete (no `sorry`).

## The gate model (minimal and honest)
* Wires form a finite type `W`; a computational basis state is `y : W → Bool`; the state space is
  `Qstate W = EuclideanSpace ℂ (W → Bool)` (dimension `2 ^ card W`; the design notes' `EuclideanSpace ℂ (Fin (2^k))` with the
  basis indexed by bit strings instead of by their binary value).
* Gates (a finite set for every finite `W`): the classical reversible gates NOT, CNOT, Toffoli (`CGate`) and the
  Hadamard gate `had a`.  `Gate.apply` gives the action on states by an explicit formula; unitarity is a theorem
  (`QgLinear`).  A circuit is a list of gates, applied from the head of the list; its gate count is its length.
* Measurement: measuring all wires of a unit state `ψ` in the computational basis gives `y` with probability `‖ψ y‖²`
  (Born rule); `probGood f ψ` is the probability that the input register of the outcome is marked by `f`.

## Grover search (circuit level)
Wires `Fin n ⊕ A`: `n` input wires, ancillas `A` with a designated flag wire `fl`.  A classical circuit `C`
*computes* `f : (Fin n → Bool) → Bool` on output wire `o` (`Computes`) if from input `x` and all ancillas `0` it leaves
`f x` on `o`, and it never touches `fl`.  `bennett C o fl = C ++ [CNOT o fl] ++ reverse C` (compute, copy, uncompute).
`groverCircuit Cf Cz of oz fl j` = preparation (NOT fl, H fl, H on all inputs) followed by `j` Grover iterations
`bennett Cf; H^n; bennett Cz; H^n`, where `Cz` computes the zero test `x = 0`.

## Randomised schedules (BBHT 1998)
A stage with `M` choices draws `j` uniformly in `{0, ..., M-1}`, runs `groverCircuit ... j`, measures, and checks the
outcome classically (cost `j + 1` oracle evaluations: `j` quantum calls and one classical check).  `traceWeight`,
`traceCost`, `expCost`, `probNotFound` define the finite probability space of the first `S` stages and the
expectations on it, explicitly as finite sums over all traces.
-/

open scoped BigOperators

namespace GwPaper.Qg

/-! ## Classical reversible gates -/

/-- Classical reversible gates on wires of type `α`. `cnot a b` toggles `b` by `a`; `tof a b c` toggles `c` by
`a ∧ b`. Degenerate wire choices (target equal to a control) act as the identity. -/
inductive CGate (α : Type*) where
  | not (a : α)
  | cnot (a b : α)
  | tof (a b c : α)
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

/-- Action of a classical gate on a bit string. -/
def CGate.act : CGate α → (α → Bool) → (α → Bool)
  | .not a, x => Function.update x a (!x a)
  | .cnot a b, x => if a = b then x else Function.update x b (xor (x b) (x a))
  | .tof a b c, x => if c = a ∨ c = b then x else Function.update x c (xor (x c) (x a && x b))

/-- The wires a classical gate mentions. -/
def CGate.wires : CGate α → List α
  | .not a => [a]
  | .cnot a b => [a, b]
  | .tof a b c => [a, b, c]

/-- The (only) wire a classical gate may change. -/
def CGate.target : CGate α → α
  | .not a => a
  | .cnot _ b => b
  | .tof _ _ c => c

/-- Relabel the wires of a classical gate. -/
def CGate.map {β : Type*} (e : α → β) : CGate α → CGate β
  | .not a => .not (e a)
  | .cnot a b => .cnot (e a) (e b)
  | .tof a b c => .tof (e a) (e b) (e c)

/-- Classical reversible circuits: lists of gates, applied from the head. -/
abbrev CCircuit (α : Type*) := List (CGate α)

/-- Action of a classical circuit (first gate of the list first). -/
def CCircuit.act (C : CCircuit α) (x : α → Bool) : α → Bool :=
  C.foldl (fun y g => g.act y) x

/-! ## Quantum states, gates and circuits -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The state space of `card W` qubits. -/
abbrev Qstate (W : Type*) [Fintype W] := EuclideanSpace ℂ (W → Bool)

/-- Computational basis state `|x⟩`. -/
noncomputable def ket (x : W → Bool) : Qstate W := EuclideanSpace.single x 1

/-- The all-zero bit string. -/
def zeroStr (W : Type*) : W → Bool := fun _ => false

/-- Quantum gates: classical reversible gates and the Hadamard gate. -/
inductive Gate (W : Type*) where
  | cl (g : CGate W)
  | had (a : W)

/-- Action of a gate on a state, by explicit formula.
* classical gate `g` (an involution on bit strings): `(U ψ) y = ψ (g.act y)`, i.e. `U |x⟩ = |g x⟩`;
* Hadamard on wire `a`: `(H ψ) y = (ψ (y[a:=0]) + (-1)^{y a} ψ (y[a:=1])) / √2`. -/
noncomputable def Gate.apply : Gate W → Qstate W → Qstate W
  | .cl g, ψ => WithLp.toLp 2 (fun y => ψ (g.act y))
  | .had a, ψ => WithLp.toLp 2 (fun y =>
      ((Real.sqrt 2)⁻¹ : ℂ) * (ψ (Function.update y a false) +
        (if y a then (-1 : ℂ) else 1) * ψ (Function.update y a true)))

/-- Quantum circuits: lists of gates, applied from the head; the gate count is the length. -/
abbrev Circuit (W : Type*) := List (Gate W)

/-- Run a circuit on a state. -/
noncomputable def Circuit.run (C : Circuit W) (ψ : Qstate W) : Qstate W :=
  C.foldl (fun φ g => g.apply φ) ψ

/-- A classical circuit as a quantum circuit. -/
def CCircuit.toQ (C : CCircuit W) : Circuit W := C.map Gate.cl

/-! ## Registers for Grover search: inputs `Fin n`, ancillas `A` -/

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- The input part of a basis string on `Fin n ⊕ A`. -/
def inPart (y : Fin n ⊕ A → Bool) : Fin n → Bool := fun i => y (Sum.inl i)

/-- The ancilla part of a basis string on `Fin n ⊕ A`. -/
def ancPart (y : Fin n ⊕ A → Bool) : A → Bool := fun a => y (Sum.inr a)

/-- Born-rule probability that a computational-basis measurement of `ψ` gives an outcome whose input register is
marked by `f`. -/
noncomputable def probGood (f : (Fin n → Bool) → Bool) (ψ : Qstate (Fin n ⊕ A)) : ℝ :=
  ∑ y, if f (inPart y) then ‖ψ y‖ ^ 2 else 0

/-- `C` computes `f` on output wire `o`, with flag wire `fl`: `o ≠ fl`, no gate of `C` mentions `fl`, and from input
`x` with all ancillas `0` the circuit leaves `f x` on `o` (other ancillas may hold garbage). -/
def Computes (C : CCircuit (Fin n ⊕ A)) (f : (Fin n → Bool) → Bool) (o fl : A) : Prop :=
  o ≠ fl ∧ (∀ g ∈ C, Sum.inr fl ∉ g.wires) ∧
    ∀ x : Fin n → Bool, C.act (Sum.elim x (fun _ => false)) (Sum.inr o) = f x

/-- Ancilla string: `0` everywhere except `b` on the flag. -/
def clean (fl : A) (b : Bool) : A → Bool := Function.update (fun _ => false) fl b

/-- Bennett's compute-copy-uncompute circuit: `C`, then CNOT from `o` to the flag, then `C` reversed. -/
def bennett (C : CCircuit (Fin n ⊕ A)) (o fl : A) : CCircuit (Fin n ⊕ A) :=
  C ++ [CGate.cnot (Sum.inr o) (Sum.inr fl)] ++ C.reverse

/-- The zero-test predicate `x = 0`. -/
def zeroPred (x : Fin n → Bool) : Bool := decide (∀ i, x i = false)

/-- An explicit classical circuit for the zero test on work wires `w 0, ..., w n` (output `w n`):
NOT every input, set `w 0 := 1`, then `w (i+1) := w i ∧ ¬x i` by Toffoli gates.  `2 n + 1` gates. -/
def zeroTest (w : Fin (n + 1) → A) : CCircuit (Fin n ⊕ A) :=
  (List.finRange n).map (fun i => CGate.not (Sum.inl i)) ++
  [CGate.not (Sum.inr (w 0))] ++
  (List.finRange n).map (fun i => CGate.tof (Sum.inr (w i.castSucc)) (Sum.inl i) (Sum.inr (w i.succ)))

/-- Hadamard gates on all input wires. -/
def hadLayer (n : ℕ) (A : Type*) : Circuit (Fin n ⊕ A) :=
  (List.finRange n).map (fun i => Gate.had (Sum.inl i))

/-- Preparation: flag to `|−⟩` (NOT, then H), inputs to the uniform superposition. -/
def prep (fl : A) : Circuit (Fin n ⊕ A) :=
  [Gate.cl (CGate.not (Sum.inr fl)), Gate.had (Sum.inr fl)] ++ hadLayer n A

/-- One Grover iteration: phase oracle of `f`, then `H^n`, phase flip of `x = 0`, `H^n`. -/
def groverIter (Cf Cz : CCircuit (Fin n ⊕ A)) (of oz fl : A) : Circuit (Fin n ⊕ A) :=
  (bennett Cf of fl).toQ ++ hadLayer n A ++ (bennett Cz oz fl).toQ ++ hadLayer n A

/-- The Grover circuit with `j` iterations (run on `ket (zeroStr _)`). -/
def groverCircuit (Cf Cz : CCircuit (Fin n ⊕ A)) (of oz fl : A) (j : ℕ) : Circuit (Fin n ⊕ A) :=
  prep fl ++ (List.replicate j (groverIter Cf Cz of oz fl)).flatten

/-! ## The input space and its operators -/

/-- State space of the input register alone. -/
abbrev InSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- Embedding of an input-register state: `φ ⊗ |0…0⟩ ⊗ |−⟩` (all ancillas `0` except the flag, which is in
`|−⟩ = (|0⟩ - |1⟩)/√2`). -/
noncomputable def embed (fl : A) (φ : InSpace n) : Qstate (Fin n ⊕ A) :=
  WithLp.toLp 2 (fun y =>
    if (∀ a, a ≠ fl → y (Sum.inr a) = false) then
      φ (inPart y) * ((if y (Sum.inr fl) then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ))
    else 0)

/-- Phase oracle `|x⟩ ↦ (-1)^{f x} |x⟩` on the input space. -/
noncomputable def phaseOr (f : (Fin n → Bool) → Bool) (φ : InSpace n) : InSpace n :=
  WithLp.toLp 2 (fun x => (if f x then (-1 : ℂ) else 1) * φ x)

/-- Walsh-Hadamard transform `H^{⊗n}`: `(H φ) y = 2^{-n/2} ∑_x (-1)^{x·y} φ x`. -/
noncomputable def walsh (φ : InSpace n) : InSpace n :=
  WithLp.toLp 2 (fun y => ((Real.sqrt (2 ^ n))⁻¹ : ℂ) *
    ∑ x, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * φ x)

/-- The uniform superposition `|s⟩`. -/
noncomputable def unif (n : ℕ) : InSpace n :=
  WithLp.toLp 2 (fun _ => ((Real.sqrt (2 ^ n))⁻¹ : ℂ))

/-- Number of marked inputs. -/
def markedCount (f : (Fin n → Bool) → Bool) : ℕ := (Finset.univ.filter (fun x => f x = true)).card

/-- Grover angle: `sin² θ = t / N`. -/
noncomputable def groverAngle (t N : ℕ) : ℝ := Real.arcsin (Real.sqrt ((t : ℝ) / N))

/-! ## Abstract Grover iterate (any complex inner product space) -/

/-- Reflection about `s`: `D v = 2 ⟨s, v⟩ s - v`. -/
noncomputable def reflAbout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s v : E) : E :=
  (2 * inner ℂ s v) • s - v

/-! ## Randomised schedules: the finite trace space of the first `S` stages -/

/-- Traces of `S` stages: in stage `s` the choice `j < M s` and the outcome (`true` = the measured column is marked). -/
abbrev Trace (M : ℕ → ℕ) (S : ℕ) := (s : Fin S) → Fin (M s) × Bool

/-- Probability of a trace: `∏_s (1 / M s) · (p(j_s)` if success, `1 - p(j_s)` otherwise`)`, where `p j` is the
success probability of one run with `j` iterations.  (Stages after the first success are dummy coordinates; their
weights sum to one.) -/
noncomputable def traceWeight (M : ℕ → ℕ) (p : ℕ → ℝ) {S : ℕ} (ω : Trace M S) : ℝ :=
  ∏ s : Fin S, ((M s : ℝ)⁻¹ * (if (ω s).2 then p (ω s).1 else 1 - p (ω s).1))

/-- Cost of a trace: `∑ (j_s + 1)` over the stages up to and including the first success (all stages if none). -/
def traceCost (M : ℕ → ℕ) {S : ℕ} (ω : Trace M S) : ℕ :=
  ∑ s : Fin S, if (∀ r : Fin S, r < s → (ω r).2 = false) then ((ω s).1 : ℕ) + 1 else 0

/-- A trace found a marked column. -/
def traceFound (M : ℕ → ℕ) {S : ℕ} (ω : Trace M S) : Prop := ∃ s, (ω s).2 = true

/-- Expected cost (oracle evaluations) of the first `S` stages. -/
noncomputable def expCost (M : ℕ → ℕ) (p : ℕ → ℝ) (S : ℕ) : ℝ :=
  ∑ ω : Trace M S, traceWeight M p ω * traceCost M ω

/-- Probability that the first `S` stages find nothing. -/
noncomputable def probNotFound (M : ℕ → ℕ) (p : ℕ → ℝ) (S : ℕ) : ℝ :=
  ∑ ω : Trace M S, if (∀ s, (ω s).2 = false) then traceWeight M p ω else 0

/-- The BBHT schedule with `λ = 6/5`: stage `s` draws `j < ⌈min (λ^s, √N)⌉` (at least one choice). -/
noncomputable def bbhtM (N : ℕ) (s : ℕ) : ℕ := max 1 ⌈min ((6 / 5 : ℝ) ^ s) (Real.sqrt N)⌉₊

/-- The fixed schedule of the quantum-search notes sect. 2: every stage draws `j < ⌈√P⌉`. -/
noncomputable def fixedM (P : ℕ) (_s : ℕ) : ℕ := max 1 ⌈Real.sqrt P⌉₊

/-- Success probability of stage `s` (average over its `M s` choices of `j`). -/
noncomputable def stageP (M : ℕ → ℕ) (p : ℕ → ℝ) (s : ℕ) : ℝ :=
  (M s : ℝ)⁻¹ * ∑ j ∈ Finset.range (M s), p j

end GwPaper.Qg
