-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs
import GwExponent.Algebra.NuDefs
import GwExponent.Algebra.PipeDefs

/-!
# Programs with exact arithmetic and branching on comparisons: shared definitions (part `Adt`)

Source: `ADT.md` (Def 1.1, Def 1.2, Thm 2.1, Prop 2.3, Prop 2.4, Thm 3.3, Cor 3.4,
Def 4.1, Thm 4.2, Lemma 4.2, Cor 4.3). Definitions only, no theorems, every definition complete.

## Conventions (read this before using the file)

* **Comparison trees (ADT Def 1.1).** `CmpTree ι`: `arith g k` computes a new value with the `Circ` gate `g`
  (`Gate.add` / `Gate.mul`; operands are inputs `var i`, real constants, or `gate k` = the `k`-th value computed
  earlier on the same root path, absolute index from `0`; invalid references read `0`); `cmp o t k1 k0` tests
  `t ≤ value(o)` and continues with `k1` (true) or `k0` (false); `leaf b` outputs `b`. The input is a real point
  `y : ι → ℝ`; on the cube `y = sgn ∘ x`. Affine gates `α a + β b` of the notes cost up to 3 `Circ` gates
  (two multiplications by constants and an addition); this only changes constants.
  `run y T []`, `opsCount`, `cmpCount` (arithmetic / comparison nodes on the path taken by `y`).
  `InputCmpOnly T`: no arithmetic node, every comparison compares an input `var i` with `0` (Thm 2.1).
* **Designated path (ADT Def 4.1).** A designation of a tree is `des : ℕ → Bool`, the designated outcome of the
  `c`-th comparison met along the designated path `π₀` (counted from `0`). Since `π₀` is one path, this is as
  general as a choice at every node. `dLeaf des T 0` is the output of the leaf of `π₀`, `dCount des T 0` the number
  of comparisons on `π₀`; `dCmps des y T [] 0` the list of pairs (compared value at input `y`, threshold) along
  `π₀` (the values are the straight-line program of `π₀` evaluated at `y`, whatever path `y` itself takes);
  `devAt des T i y` = "comparison `i` of `π₀` takes the non-designated branch at `y`" (`false` for `i ≥ dCount`).
* **Boolean circuits (ADT Prop 2.3).** `BCirc ι`: gates `and`, `or`, `not` (fan-in ≤ 2) over inputs `inp i`
  (the bit `x i`) and earlier wires `wire k`. `BCirc.eval B x`. The arithmetisation `arithOf B` is a `Circ` circuit:
  for every input (fixed enumeration `Fintype.equivFin`) two gates computing `b_i = (x_i + 1) · 1/2 ∈ {0,1}`,
  then exactly four gates per Boolean gate (`AND = a b`, `NOT = 1 - a`, `OR = a + b - a b`, padded with `+ 0`),
  the value of Boolean wire `k` in arithmetic gate `2|ι| + 4k + 3`. Size `4 S + 2 |ι|` (notes: `3 S + 2n` with
  one affine gate per input and per NOT; `Circ` has no affine gate).
* **Oracle programs (ADT Def 1.2).** `OProg ι`: `query new o k` appends the gate list `new` to the circuit built
  so far, queries the node `o` (gate, input or constant) of the extended circuit, and continues with `k v` for the
  real answer `v`; `leaf b` outputs `b`. `toSQ gs A` is the same algorithm as an `SQTree` over cube functions
  (query = the function `cubeFn ⟨gs ++ new, o⟩` computed by the node), so all of part `SQ` applies.
  The null oracle is `e0Q f = mlExt f 0 = E₀ f`; `nullGates gs A` is the circuit `Γ` built along the null run,
  `nullSize A = |Γ|` (cost of Thm 3.3), `nullQueries gs A` the queried (circuit so far, node) pairs on the null run.
  `accProbO ρ A a` = acceptance probability against the oracle `a`.
* **Thm 3.3 data.** `lowBad μ τ k f` = labels where the low-degree part `∑_{1 ≤ r ≤ k} f_r(μ_θ)` exceeds
  `τ sd(f)`; `kappaLow C0 h τ j0 = sqEps (r ↦ C0 h^{2 q_r r}) (j0 - 1) (τ/2)` (the `ε_{j0-1}(τ/2)` of SQ.md Thm 2 with the
  frame constants `C0 h^{2ℓ}` of `Spine`, `C0` contains the `1/N`); `kappaMid C0 τ N h j0 jhi = ∑_{j0 ≤ j ≤ jhi}
  (j+1)^{d_j} d_j C0 / τ_j` with `τ_j = tauJ (4τ) W N h j d_j` (= `min 1 ((τ √(j!)/(2 W N h^j))^{2/d_j})`, `W = jhi - j0 + 1`,
  `d_j = dSp j = ⌊log₃(j/8)⌋`). `QueryOK j0 jhi N gs o`: the queried node is (i) of Walsh degree `≤ j0 - 1`, or (ii) of
  Walsh degree `≤ jhi` with its degree-`j` Walsh tensor in the circuit's own chain spaces (`Nu.OwnDecomp`) with
  cost `≤ N √(j!) sd` for `j0 ≤ j ≤ jhi`. `adtJ0 m = max 24 ⌈ln ln n⌉` (Cor 3.4).
* **Alarms (ADT Lemma 4.2).** `linBad μ w η = {θ : η ‖w‖ < |⟨w, μ_θ⟩|}`; `linRate w b t η` = the Hoeffding rate of
  the event `⟨w, x⟩ + b ≥ t`: `exp(-((t - b)/‖w‖ - η)₊²/2)` for `w ≠ 0`, `[t ≤ b]` for `w = 0`.
  `alarmRate w b t η d` = rate of the non-designated outcome (`d = true`: designated `≥`, alarm `<`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Comparison trees -/

/-- A comparison tree with exact arithmetic (ADT Def 1.1). -/
inductive CmpTree (ι : Type*) where
  | leaf : Bool → CmpTree ι
  | arith : Gate ι → CmpTree ι → CmpTree ι
  | cmp : Opd ι → ℝ → CmpTree ι → CmpTree ι → CmpTree ι

namespace CmpTree

/-- Output on the real input `y`; `vs` = values computed so far on the path. -/
noncomputable def run (y : ι → ℝ) : CmpTree ι → List ℝ → Bool
  | leaf b, _ => b
  | arith g k, vs => run y k (vs ++ [(realI y).step vs g])
  | cmp o t k1 k0, vs => if t ≤ (realI y).opd vs o then run y k1 vs else run y k0 vs

/-- Number of arithmetic nodes on the path taken by `y`. -/
noncomputable def opsCount (y : ι → ℝ) : CmpTree ι → List ℝ → ℕ
  | leaf _, _ => 0
  | arith g k, vs => opsCount y k (vs ++ [(realI y).step vs g]) + 1
  | cmp o t k1 k0, vs => if t ≤ (realI y).opd vs o then opsCount y k1 vs else opsCount y k0 vs

/-- Number of comparison nodes on the path taken by `y`. -/
noncomputable def cmpCount (y : ι → ℝ) : CmpTree ι → List ℝ → ℕ
  | leaf _, _ => 0
  | arith g k, vs => cmpCount y k (vs ++ [(realI y).step vs g])
  | cmp o t k1 k0, vs => (if t ≤ (realI y).opd vs o then cmpCount y k1 vs else cmpCount y k0 vs) + 1

/-- No arithmetic; every comparison compares an input coordinate with the threshold `0`. -/
def InputCmpOnly : CmpTree ι → Prop
  | leaf _ => True
  | arith _ _ => False
  | cmp o t k1 k0 => (∃ i, o = Opd.var i) ∧ t = 0 ∧ InputCmpOnly k1 ∧ InputCmpOnly k0

/-- Output of the leaf of the designated path (`c` = comparisons passed so far). -/
def dLeaf (des : ℕ → Bool) : CmpTree ι → ℕ → Bool
  | leaf b, _ => b
  | arith _ k, c => dLeaf des k c
  | cmp _ _ k1 k0, c => if des c then dLeaf des k1 (c + 1) else dLeaf des k0 (c + 1)

/-- Number of comparisons on the designated path. -/
def dCount (des : ℕ → Bool) : CmpTree ι → ℕ → ℕ
  | leaf _, _ => 0
  | arith _ k, c => dCount des k c
  | cmp _ _ k1 k0, c => (if des c then dCount des k1 (c + 1) else dCount des k0 (c + 1)) + 1

/-- (compared value at `y`, threshold) along the designated path. -/
noncomputable def dCmps (des : ℕ → Bool) (y : ι → ℝ) : CmpTree ι → List ℝ → ℕ → List (ℝ × ℝ)
  | leaf _, _, _ => []
  | arith g k, vs, c => dCmps des y k (vs ++ [(realI y).step vs g]) c
  | cmp o t k1 k0, vs, c => ((realI y).opd vs o, t) ::
      (if des c then dCmps des y k1 vs (c + 1) else dCmps des y k0 vs (c + 1))

/-- Comparison `i` of the designated path takes the non-designated branch at `y`. -/
noncomputable def devAt (des : ℕ → Bool) (T : CmpTree ι) (i : ℕ) (y : ι → ℝ) : Bool :=
  match (dCmps des y T [] 0)[i]? with
  | some p => decide (p.2 ≤ p.1) != des i
  | none => false

end CmpTree

/-- The decision tree of Thm 2.1 on the variable list `l`: compare `x_i ≥ 0` for `i ∈ l` in order, then answer. -/
noncomputable def cubeTree : List ι → ((ι → Bool) → Bool) → CmpTree ι
  | [], g => CmpTree.leaf (g (fun _ => true))
  | i :: l, g => CmpTree.cmp (Opd.var i) 0 (cubeTree l (fun x => g (Function.update x i true)))
      (cubeTree l (fun x => g (Function.update x i false)))

/-! ### Boolean circuits and their arithmetisation -/

/-- Operand of a Boolean gate: an input bit or an earlier wire. -/
inductive BOpd (ι : Type*) where
  | inp (i : ι)
  | wire (k : ℕ)

/-- Boolean gates of fan-in at most 2. -/
inductive BGate (ι : Type*) where
  | and (a b : BOpd ι)
  | or (a b : BOpd ι)
  | not (a : BOpd ι)

/-- A Boolean circuit: gates in topological order and an output. -/
structure BCirc (ι : Type*) where
  gates : List (BGate ι)
  out : BOpd ι

/-- Size = number of Boolean gates. -/
def BCirc.size {ι : Type*} (B : BCirc ι) : ℕ := B.gates.length

/-- Value of a Boolean operand (invalid wires read `false`). -/
def bOpd {ι : Type*} (x : ι → Bool) (vs : List Bool) : BOpd ι → Bool
  | .inp i => x i
  | .wire k => vs.getD k false

/-- Value of a Boolean gate. -/
def bStep {ι : Type*} (x : ι → Bool) (vs : List Bool) : BGate ι → Bool
  | .and a b => bOpd x vs a && bOpd x vs b
  | .or a b => bOpd x vs a || bOpd x vs b
  | .not a => !bOpd x vs a

/-- Values of the first `t` wires. -/
def bPre {ι : Type*} (x : ι → Bool) (gs : List (BGate ι)) : ℕ → List Bool
  | 0 => []
  | t + 1 => bPre x gs t ++ [match gs[t]? with
      | some g => bStep x (bPre x gs t) g
      | none => false]

/-- Output of the Boolean circuit. -/
def BCirc.eval {ι : Type*} (B : BCirc ι) (x : ι → Bool) : Bool :=
  bOpd x (bPre x B.gates B.gates.length) B.out

/-- Index of the input `i` (fixed enumeration). -/
noncomputable def inIdx (i : ι) : ℕ := (Fintype.equivFin ι i).val

/-- Arithmetic operand holding a Boolean operand (`b_i` in gate `2 idx + 1`, wire `k` in gate `2|ι| + 4k + 3`). -/
noncomputable def arOpd : BOpd ι → Opd ι
  | .inp i => .gate (2 * inIdx i + 1)
  | .wire k => .gate (2 * Fintype.card ι + 4 * k + 3)

/-- The two input gates `x_i + 1` and `(x_i + 1) · 1/2` for the input with index `p`. -/
noncomputable def inGates : List (Gate ι) :=
  (List.finRange (Fintype.card ι)).flatMap (fun p =>
    [Gate.add (.var ((Fintype.equivFin ι).symm p)) (.const 1), Gate.mul (.gate (2 * p.val)) (.const (1 / 2))])

/-- The four arithmetic gates of Boolean gate number `k` (base index `2|ι| + 4k`). -/
noncomputable def arGate (k : ℕ) : BGate ι → List (Gate ι)
  | .and a b =>
    let base := 2 * Fintype.card ι + 4 * k
    [.mul (arOpd a) (arOpd b), .add (.gate base) (.const 0), .add (.gate (base + 1)) (.const 0),
      .add (.gate (base + 2)) (.const 0)]
  | .not a =>
    let base := 2 * Fintype.card ι + 4 * k
    [.mul (.const (-1)) (arOpd a), .add (.gate base) (.const 1), .add (.gate (base + 1)) (.const 0),
      .add (.gate (base + 2)) (.const 0)]
  | .or a b =>
    let base := 2 * Fintype.card ι + 4 * k
    [.mul (arOpd a) (arOpd b), .mul (.const (-1)) (.gate base), .add (arOpd a) (arOpd b),
      .add (.gate (base + 2)) (.gate (base + 1))]

/-- Arithmetic gates of a list of Boolean gates, the first one numbered `k`. -/
noncomputable def arList : ℕ → List (BGate ι) → List (Gate ι)
  | _, [] => []
  | k, g :: gs => arGate k g ++ arList (k + 1) gs

/-- The arithmetisation of a Boolean circuit (no branching, one final threshold at `1/2`). -/
noncomputable def arithOf (B : BCirc ι) : Circuit ι :=
  ⟨inGates ++ arList 0 B.gates, arOpd B.out⟩

/-! ### Oracle programs that build one circuit -/

/-- An adaptive oracle program (ADT Def 1.2): append gates, query a node, branch on the real answer. -/
inductive OProg (ι : Type*) where
  | leaf : Bool → OProg ι
  | query : List (Gate ι) → Opd ι → (ℝ → OProg ι) → OProg ι

namespace OProg

/-- The program as an SQ algorithm over cube functions; `gs` = the circuit built so far. -/
noncomputable def toSQ : List (Gate ι) → OProg ι → SQTree ((ι → Bool) → ℝ)
  | _, leaf b => SQTree.leaf b
  | gs, query new o k => SQTree.node (cubeFn ⟨gs ++ new, o⟩) (fun v => toSQ (gs ++ new) (k v))

/-- The circuit built along the null run. -/
noncomputable def nullGates : List (Gate ι) → OProg ι → List (Gate ι)
  | gs, leaf _ => gs
  | gs, query new o k => nullGates (gs ++ new) (k (mlExt (cubeFn ⟨gs ++ new, o⟩) 0))

/-- The queried (circuit so far, node) pairs along the null run. -/
noncomputable def nullQueries : List (Gate ι) → OProg ι → List (List (Gate ι) × Opd ι)
  | _, leaf _ => []
  | gs, query new o k =>
    (gs ++ new, o) :: nullQueries (gs ++ new) (k (mlExt (cubeFn ⟨gs ++ new, o⟩) 0))

/-- Cost of Thm 3.3: number of gates of the null-run circuit. -/
noncomputable def nullSize (A : OProg ι) : ℕ := (nullGates [] A).length

end OProg

/-- The null oracle `f ↦ E₀ f`. -/
noncomputable def e0Q (f : (ι → Bool) → ℝ) : ℝ := mlExt f 0

/-- Acceptance probability of a randomized oracle program against the oracle `a`. -/
noncomputable def accProbO {R : Type*} [Fintype R] (ρ : R → ℝ) (A : R → OProg ι)
    (a : ((ι → Bool) → ℝ) → ℝ) : ℝ :=
  accProb ρ (fun r => (A r).toSQ []) a

/-- Union of the bad sets of the queries asked on the run of `t` against `a`. -/
def pathBad {Q Θ : Type*} [DecidableEq Θ] (bad : Q → Finset Θ) (t : SQTree Q) (a : Q → ℝ) : Finset Θ :=
  (t.path a).foldr (fun P s => bad P ∪ s) ∅

/-! ### Thm 3.3 data -/

section Coverage

variable {Θ : Type*} [Fintype Θ]

/-- Labels on which the degree-`1..k` part of `f` moves by more than `τ sd(f)`. -/
noncomputable def lowBad (μ : Θ → ι → ℝ) (τ : ℝ) (k : ℕ) (f : (ι → Bool) → ℝ) : Finset Θ :=
  univ.filter (fun θ => τ * Real.sqrt (nullVar f) < |∑ r ∈ Icc 1 k, degPart f r (μ θ)|)

/-- `κ_low = ε_{j0-1}(τ/2)` with frame constants `C0 h^{2 q_r r}`. -/
noncomputable def kappaLow (C0 h τ : ℝ) (j0 : ℕ) : ℝ :=
  sqEps (fun r => C0 * h ^ (2 * (qExp r * r))) (j0 - 1) (τ / 2)

/-- `κ_mid = ∑_{j0 ≤ j ≤ jhi} (j+1)^{d_j} d_j C0 / τ_j`, `τ_j = tauJ (4τ) (jhi - j0 + 1) N h j d_j`. -/
noncomputable def kappaMid (C0 τ N h : ℝ) (j0 jhi : ℕ) : ℝ :=
  ∑ j ∈ Icc j0 jhi, spineMass j (dSp j) 1 C0 (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j))

/-- Admissible queried node (ADT Thm 3.3 (i) or (ii), (ii) in the existence form `Nu.OwnDecomp`). -/
def QueryOK (j0 jhi : ℕ) (N : ℝ) (gs : List (Gate ι)) (o : Opd ι) : Prop :=
  (∀ S : Finset ι, j0 - 1 < S.card → walsh (cubeFn ⟨gs, o⟩) S = 0) ∨
    ((∀ S : Finset ι, jhi < S.card → walsh (cubeFn ⟨gs, o⟩) S = 0) ∧
      ∀ j ∈ Icc j0 jhi, OwnDecomp ⟨gs, o⟩ j (dSp j) (walshT (cubeFn ⟨gs, o⟩) j)
        (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn ⟨gs, o⟩))))

/-- Admissible queried node in the chain-norm form (H1 + MLS (N)). -/
def QueryOKML (j0 jhi : ℕ) (N : ℝ) (gs : List (Gate ι)) (o : Opd ι) : Prop :=
  (∀ S : Finset ι, j0 - 1 < S.card → walsh (cubeFn ⟨gs, o⟩) S = 0) ∨
    (IsML (toPoly ⟨gs, o⟩) ∧ (∀ S : Finset ι, jhi < S.card → walsh (cubeFn ⟨gs, o⟩) S = 0) ∧
      ∀ j ∈ Icc j0 jhi, polTensor ⟨gs, o⟩ j ≠ 0 →
        ∑ ch ∈ chains j (dSp j), tNorm (chainTerm ⟨gs, o⟩ ch) ≤ N * tNorm (polTensor ⟨gs, o⟩ j))

end Coverage

/-- Bottom of the window of Cor 3.4: `max 24 ⌈ln ln n⌉`, `n = m³`. -/
noncomputable def adtJ0 (m : ℕ) : ℕ := max 24 ⌈Real.log (Real.log ((m : ℝ) ^ 3))⌉₊

/-! ### Alarm footprints -/

section Alarm

variable {Θ : Type*} [Fintype Θ]

/-- Exceptional set of the linear alarm with weights `w`: `η ‖w‖ < |⟨w, μ_θ⟩|`. -/
noncomputable def linBad (μ : Θ → ι → ℝ) (w : ι → ℝ) (η : ℝ) : Finset Θ :=
  univ.filter (fun θ => η * Real.sqrt (∑ i, w i ^ 2) < |∑ i, w i * μ θ i|)

/-- Hoeffding rate of `⟨w, x⟩ + b ≥ t` off `linBad`. -/
noncomputable def linRate (w : ι → ℝ) (b t η : ℝ) : ℝ :=
  if ∑ i, w i ^ 2 = 0 then (if t ≤ b then 1 else 0)
  else Real.exp (-(max 0 ((t - b) / Real.sqrt (∑ i, w i ^ 2) - η)) ^ 2 / 2)

/-- Rate of the non-designated outcome of the comparison `t ≤ ⟨w, x⟩ + b` with designated outcome `d`. -/
noncomputable def alarmRate (w : ι → ℝ) (b t η : ℝ) (d : Bool) : ℝ :=
  if d then linRate (fun i => -w i) (-b) (-t) η else linRate w b t η

/-- Direction `k` of the `K`-net of a quadrature pair: `w_k = u cos(2πk/K) + v sin(2πk/K)`. -/
noncomputable def quadW (u v : ι → ℝ) (K : ℕ) (k : Fin K) (i : ι) : ℝ :=
  u i * Real.cos (2 * Real.pi * k / K) + v i * Real.sin (2 * Real.pi * k / K)

end Alarm

end GwExponent.Algebra
