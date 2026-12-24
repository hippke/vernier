-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs

/-!
# Group Qg: straight-line programs on fixed-point words and their reversible compilation (`QgSlpDefs`)

Source: the quantum-search notes sect. 2, "What the gate count includes" (the column predicate is
a deterministic fixed-point computation: phasors, an ordinary radix FFT on fixed-point registers, a threshold scan,
compiled reversibly; data are classical constants compiled into the circuit; no QRAM).  All definitions complete.

## Programs
`Instr K` is one instruction of a straight-line program (SSA form: instruction number `k` writes register `k`; operands
are numbers of earlier registers).  `K` is a type of named constants (data samples, twiddles, coefficients, ...).
`Interp K V` interprets the instructions in a value type `V`; `evalProg` returns the list of all register values.
* `bvInterp p x κ`: words are `BitVec p` (two's complement), constants are the integers `κ c`, `inp s w` reads the input
  bits `x s, ..., x (s+w-1)` (little endian, zero-extended), `sar` is the arithmetic right shift, `ge0 v = 1` iff the sign
  bit of `v` is clear, `bnot/band/bor` are bitwise.
* `outBit`: bit 0 of the last register under `bvInterp` (the predicate value).

## Compilation (gate level)
Wires are natural numbers.  Wires `0, ..., nIn-1` hold the input bits; instruction `k` owns the block of `Q p` wires
starting at `nIn + k * Q p` (its output register = the first `p` wires, the rest scratch).  `gadget` emits NOT/CNOT/
Toffoli gates that write the instruction's value into its own (initially zero) block and touch no other wire:
ripple-carry adder (6 gates per bit), subtraction `a + ¬b + 1`, schoolbook multiplier (masked shifted copies and
`p` additions, `7p² + p` gates), copies, shifts, bitwise gates, constant loads (one NOT per one-bit of the constant).
`compile` concatenates the gadgets.  `predCircuit` relabels the wires into `Fin n ⊕ Option (Fin (KA p n P))` (inputs,
ancillas, flag `none`) for use as `Cf` in `groverCircuit`.
-/

open scoped BigOperators

namespace GwPaper.Qg

/-! ## Straight-line programs -/

/-- Instructions of a straight-line program over named constants `K`; register operands are earlier instruction
numbers. -/
inductive Instr (K : Type*) where
  | inp (start width : ℕ)
  | cnst (c : K)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  | sar (a k : ℕ)
  | ge0 (a : ℕ)
  | bnot (a : ℕ)
  | band (a b : ℕ)
  | bor (a b : ℕ)

/-- An interpretation of the instructions in a value type `V`. -/
structure Interp (K V : Type*) where
  inp : ℕ → ℕ → V
  cnst : K → V
  add : V → V → V
  sub : V → V → V
  mul : V → V → V
  sar : V → ℕ → V
  ge0 : V → V
  bnot : V → V
  band : V → V → V
  bor : V → V → V
  dflt : V

variable {K V : Type*}

/-- Value of one instruction given the values `vs` of the earlier registers. -/
def Interp.step (I : Interp K V) (vs : List V) : Instr K → V
  | .inp s w => I.inp s w
  | .cnst c => I.cnst c
  | .add a b => I.add (vs.getD a I.dflt) (vs.getD b I.dflt)
  | .sub a b => I.sub (vs.getD a I.dflt) (vs.getD b I.dflt)
  | .mul a b => I.mul (vs.getD a I.dflt) (vs.getD b I.dflt)
  | .sar a k => I.sar (vs.getD a I.dflt) k
  | .ge0 a => I.ge0 (vs.getD a I.dflt)
  | .bnot a => I.bnot (vs.getD a I.dflt)
  | .band a b => I.band (vs.getD a I.dflt) (vs.getD b I.dflt)
  | .bor a b => I.bor (vs.getD a I.dflt) (vs.getD b I.dflt)

/-- Values of all registers of a program (register `k` = value of instruction `k`). -/
def evalProg (I : Interp K V) (P : List (Instr K)) : List V :=
  P.foldl (fun vs ins => vs ++ [I.step vs ins]) []

/-- Input word: bits `x s, ..., x (s + w - 1)` of the input, little endian, zero-extended to `p` bits. -/
def inWord (p : ℕ) (x : ℕ → Bool) (s w : ℕ) : BitVec p :=
  BitVec.ofFnLE (fun j : Fin p => decide (j.val < w) && x (s + j.val))

/-- Fixed-point (two's complement) interpretation on `p`-bit words with integer constants `κ`. -/
def bvInterp (p : ℕ) (x : ℕ → Bool) (κ : K → ℤ) : Interp K (BitVec p) where
  inp s w := inWord p x s w
  cnst c := BitVec.ofInt p (κ c)
  add u v := u + v
  sub u v := u - v
  mul u v := u * v
  sar u k := u.sshiftRight k
  ge0 u := if u.msb then 0 else 1
  bnot u := ~~~u
  band u v := u &&& v
  bor u v := u ||| v
  dflt := 0

/-- The predicate value of a program: bit 0 of its last register. -/
def outBit (p : ℕ) (x : ℕ → Bool) (κ : K → ℤ) (P : List (Instr K)) : Bool :=
  ((evalProg (bvInterp p x κ) P).getLastD 0).getLsbD 0

/-- Operands of instruction number `k` refer to earlier registers; input fields lie in `[0, nIn)`. -/
def Instr.ok (nIn k : ℕ) : Instr K → Prop
  | .inp s w => s + w ≤ nIn
  | .cnst _ => True
  | .add a b => a < k ∧ b < k
  | .sub a b => a < k ∧ b < k
  | .mul a b => a < k ∧ b < k
  | .sar a _ => a < k
  | .ge0 a => a < k
  | .bnot a => a < k
  | .band a b => a < k ∧ b < k
  | .bor a b => a < k ∧ b < k

/-- Well-formed program. -/
def WF (nIn : ℕ) (P : List (Instr K)) : Prop :=
  ∀ k (h : k < P.length), (P[k]'h).ok nIn k

/-- Well-formedness of a program piece whose first instruction has number `s`. -/
def WFfrom (nIn s : ℕ) (P : List (Instr K)) : Prop :=
  ∀ k (h : k < P.length), (P[k]'h).ok nIn (s + k)

/-! ## Gadgets (wires are natural numbers) -/

/-- Block size per instruction. -/
def Q (p : ℕ) : ℕ := 4 * p * p + 4 * p + 4

/-- Register `[r, r + p)` is disjoint from the block `[o, o + Q p)`. -/
def Sep (p o r : ℕ) : Prop := r + p ≤ o ∨ o + Q p ≤ r

/-- Value of the `p`-bit register at wires `r, ..., r + p - 1` (little endian). -/
def readReg (p : ℕ) (x : ℕ → Bool) (r : ℕ) : BitVec p := BitVec.ofFnLE (fun j : Fin p => x (r + j.val))

/-- Ripple-carry adder: `o := a + b + cin` (mod `2^p`), carries on wires `c, ..., c + p` (initially `0`). -/
def gAddCore (p o a b c : ℕ) (cin : Bool) : CCircuit ℕ :=
  (if cin then [CGate.not c] else []) ++
  (List.range p).flatMap (fun j =>
    [CGate.tof (a + j) (b + j) (c + j + 1), CGate.tof (a + j) (c + j) (c + j + 1),
     CGate.tof (b + j) (c + j) (c + j + 1),
     CGate.cnot (a + j) (o + j), CGate.cnot (b + j) (o + j), CGate.cnot (c + j) (o + j)])

/-- Multiplier `o := a * b` (mod `2^p`): masked shifted copies `M_i = (a << i) ∧ b_i` and accumulators
`Acc_{i+1} = Acc_i + M_i` in the scratch area starting at `o + p`, then a copy of `Acc_p` into `o`. -/
def gMul (p o a b : ℕ) : CCircuit ℕ :=
  let M := fun i => o + p + i * p
  let Acc := fun i => o + p + p * p + i * p
  let Cr := fun i => o + p + p * p + (p + 1) * p + i * (p + 1)
  (List.range p).flatMap (fun i =>
    ((List.range p).filter (fun j => i ≤ j)).map (fun j => CGate.tof (a + (j - i)) (b + i) (M i + j)) ++
    gAddCore p (Acc (i + 1)) (Acc i) (M i) (Cr i) false) ++
  (List.range p).map (fun j => CGate.cnot (Acc p + j) (o + j))

/-- The gadget of one instruction, output block at wire `o`, register `a` at wire `rb a`, constants `κ`. -/
def gadget (p : ℕ) (κ : K → ℤ) (o : ℕ) (rb : ℕ → ℕ) : Instr K → CCircuit ℕ
  | .inp s w => ((List.range p).filter (fun j => j < w)).map (fun j => CGate.cnot (s + j) (o + j))
  | .cnst c => ((List.range p).filter (fun j => (BitVec.ofInt p (κ c)).getLsbD j)).map (fun j => CGate.not (o + j))
  | .add a b => gAddCore p o (rb a) (rb b) (o + p) false
  | .sub a b => (List.range p).flatMap (fun j => [CGate.cnot (rb b + j) (o + p + j), CGate.not (o + p + j)]) ++
      gAddCore p o (rb a) (o + p) (o + 2 * p) true
  | .mul a b => gMul p o (rb a) (rb b)
  | .sar a k => (List.range p).map (fun j => CGate.cnot (rb a + min (j + k) (p - 1)) (o + j))
  | .ge0 a => [CGate.cnot (rb a + (p - 1)) o, CGate.not o]
  | .bnot a => (List.range p).flatMap (fun j => [CGate.cnot (rb a + j) (o + j), CGate.not (o + j)])
  | .band a b => (List.range p).map (fun j => CGate.tof (rb a + j) (rb b + j) (o + j))
  | .bor a b => (List.range p).flatMap (fun j =>
      [CGate.cnot (rb a + j) (o + j), CGate.cnot (rb b + j) (o + j), CGate.tof (rb a + j) (rb b + j) (o + j)])

/-- Base wire of register `k`. -/
def regBase (p nIn k : ℕ) : ℕ := nIn + k * Q p

/-- Compile a program: the gadgets of all instructions in order. -/
def compile (p nIn : ℕ) (κ : K → ℤ) (P : List (Instr K)) : CCircuit ℕ :=
  (List.range P.length).flatMap (fun k =>
    match P[k]? with
    | some ins => gadget p κ (regBase p nIn k) (regBase p nIn) ins
    | none => [])

/-! ## Relabelling into the Grover register layout -/

/-- Number of ancilla wires (besides the flag) used for the predicate program `P` and the zero test. -/
def KA (p n : ℕ) (P : List (Instr K)) : ℕ := P.length * Q p + n + 1

/-- Wire map: inputs to `inl`, compiled ancillas to `inr (some _)`, everything else to the flag `inr none`
(never used by a well-formed program, see `QgRelabel`). -/
def wireMap (n Ka : ℕ) (w : ℕ) : Fin n ⊕ Option (Fin Ka) :=
  if h : w < n then Sum.inl ⟨w, h⟩ else if h2 : w - n < Ka then Sum.inr (some ⟨w - n, h2⟩) else Sum.inr none

/-- The predicate circuit of a program on the Grover layout. -/
def predCircuit (p n : ℕ) (κ : K → ℤ) (P : List (Instr K)) : CCircuit (Fin n ⊕ Option (Fin (KA p n P))) :=
  (compile p n κ P).map (CGate.map (wireMap n (KA p n P)))

/-- Its output wire (bit 0 of the last register). -/
def predOut (p n : ℕ) (P : List (Instr K)) : Option (Fin (KA p n P)) :=
  some ⟨(P.length - 1) * Q p, by
    unfold KA
    have h1 : (P.length - 1) * Q p ≤ P.length * Q p := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega⟩

/-- The predicate a program defines on `n` input bits. -/
def progPred (p n : ℕ) (κ : K → ℤ) (P : List (Instr K)) (x : Fin n → Bool) : Bool :=
  outBit p (fun w => if h : w < n then x ⟨w, h⟩ else false) κ P

/-- Zero-test work wires inside the same ancilla type: `w i = some (P.length * Q p + i)`. -/
def ztWires (p n : ℕ) (P : List (Instr K)) : Fin (n + 1) → Option (Fin (KA p n P)) :=
  fun i => some ⟨P.length * Q p + i.val, by unfold KA; omega⟩

end GwPaper.Qg
