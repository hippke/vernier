-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs
import GwExponent.Algebra.RereadDefs

/-!
# Part `Yl`: one-tape machines and fixed circuit layouts (shared definitions)

Source: `LOCALITY.md` sect. 1 (one-tape machines, circuit layouts) and sect. 3
(scope), resting on the communication lemma of `STREAMING.md` (in Lean: `Streaming.weak_block` and its
chirp form `NuSketchChirpCore.nus_chirp_rect`).

Everything is finite on the input side: inputs are sign vectors `x : ι → Bool` (`Fintype ι`), laws are the product
laws `prodLaw μ` of `Streaming/Defs.lean`. All analytic inputs are hypotheses of the theorems, never part of a
definition.

## 1. Local-access systems (`YlLocSys`)
An abstract machine whose memory is split among parties `κ`: a configuration is a *control* `k : K` together with
one local memory `σ π : L` per party. The party holding the control is `pty k`. A step from a non-halted control reads
and rewrites only the memory of `pty k`: `(k', l') = F k (σ (pty k))`, `σ' = update σ (pty k) l'`
(`gstep`; halted controls, `hlt k = true`, are fixed points). A *crossing* at time `t` is a step that changes the
party (`crossB`). The transcript `trans c C` is the list of the first `C` crossing messages `msg k k'` (control
before and after the crossing step), padded with `none`, and the outcome: `some (outB k_final)` if there are at most
`C` crossings before halting, `none` ("time-out") otherwise. `Decodable`: the control after a crossing is determined
by the party before it and the message. Package `YlLsRect` proves that for block-local initial memories this
transcript is a rectangle transcript (`RectTranscript`), i.e. the blackboard protocol "the party holding the head
simulates it until it leaves; the message is written on the board".

## 2. One-tape machines (`YlTape`)
A head with finite state set `St` (`S = log₂|St|` bits) on an unbounded tape `ℤ → Γ` over an *arbitrary* alphabet
`Γ` (a cell may hold any amount of data). The input sign `x j` is placed at the fixed cell `pos j`; the initial
content `init p x` of cell `p` depends only on the signs placed at `p` (`init_local`); cells without signs may hold
arbitrary data-independent content. The head starts at `start` in state `q0`; in a non-halting state `s`
(`out s = none`) reading `a` it moves to state `(δ s a).1`, writes `(δ s a).2.1` and moves by `(δ s a).2.2 ∈ {-1,0,1}`
(`SignType`). Halting states carry their output `out s = some b`. Reading, writing, revisiting and branching are
arbitrary. `Halts`: halts on every input; `haltTime x` = number of steps `W(x)`; `acc x` = indicator of output `true`.
`crossings q o x` = number of steps before halting that cross a cut of the partition of `ℤ` into the intervals
`[o + π q, o + π q + q)` (`ylParty q o p = ⌊(p - o)/q⌋`). Randomised machines are finite mixtures of these
(public coins: any coin-dependent transition table, tape content or placement; per-step coins are written into the
cells' initial content).

`ylTapeSys M q o` is the tape machine as a local-access system: control `(state, head cell)`, parties = intervals,
local memory of party `π` = the tape restricted to its interval (`ℤ → Option Γ`, `none` off the interval), message
`(new state, direction)`. `ylTapeTrans M q o C` is its transcript, `ylTapeA`/`ylTapeB` read off "accepted within the
budget" and "time-out".

## 3. Fixed circuit layouts (`YlLayout`)
Gates at fixed, data-independent sites `pos ∈ ℤ^d`; input terminals at the fixed sites `ipos j`. Gate number `k`
(position in the list `gates`) has `arity` argument slots; slot `i` is fed by a wire from the input terminal `j`
(`src i = inl j`) or from gate `k'` (`src i = inr k'`), and computes an arbitrary Boolean function `fn` of its argument
bits. Every wire carries one bit; gates are evaluated in list (topological) order (`gval`); a reference to a gate
`k' ≥ k` is the constant `false` and has length `0`. A wire is a pair (gate, slot) (`Wire`); its length is the
Manhattan distance between its source and its gate (`ylL1`); `wireLen` = total wire length. Fan-out is free in the
sense that a branching net is modelled by identity gates at its branch points (gates are free), so charging each
(source, sink) pair is not an over-charge. The output is the value of the last gate (`false` for no gates).
`ylCube s o p` = the cube of side `s` (offset `o`) containing `p`; `cutW s o` = the wires whose ends lie in different
cubes; `cutTrans s o x` = (bits on the cut wires, output) is the blackboard transcript of the parties "one per cube".

## 4. Constants
`ylTapeC Δ = Δ³ rereadC(Δ/3)/345600` (one-tape bound), with `rereadC` from `RereadDefs`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Block maps into a finite type -/

/-- The block map `blk` with values in the (finite) image of `blk`. -/
def ylImg {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) (j : ι) :
    {c // c ∈ (univ : Finset ι).image blk} :=
  ⟨blk j, Finset.mem_image_of_mem blk (Finset.mem_univ j)⟩

/-- The input that agrees with `y` on block `b` and with `x` elsewhere (the mixed input of `RectTranscript`). -/
def ylMix {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (b : κ) (x y : ι → Bool) : ι → Bool :=
  fun j => if blk j = b then y j else x j

/-! ### 1. Local-access systems -/

/-- A local-access system: controls `K`, parties `κ`, local memories `L`, messages `Msg`. -/
structure YlLocSys (K κ L Msg : Type*) where
  /-- the party holding the control -/
  pty : K → κ
  /-- one step on the control and the memory of its party -/
  F : K → L → K × L
  /-- halted controls -/
  hlt : K → Bool
  /-- the message of a crossing step (control before, control after) -/
  msg : K → K → Msg
  /-- the output read off a (halted) control -/
  outB : K → Bool

namespace YlLocSys

variable {K κ L Msg : Type*} [DecidableEq κ] (S : YlLocSys K κ L Msg)

/-- One global step: halted configurations are fixed; otherwise only the memory of `pty k` changes. -/
def gstep (c : K × (κ → L)) : K × (κ → L) :=
  if S.hlt c.1 then c
  else ((S.F c.1 (c.2 (S.pty c.1))).1,
    Function.update c.2 (S.pty c.1) (S.F c.1 (c.2 (S.pty c.1))).2)

/-- The configuration after `t` steps. -/
def run (c : K × (κ → L)) (t : ℕ) : K × (κ → L) := S.gstep^[t] c

/-- The local step on (control, memory of its party). -/
def lstep (c : K × L) : K × L := if S.hlt c.1 then c else S.F c.1 c.2

/-- Step `t` is a crossing: not halted and the party changes. -/
def crossB (c : K × (κ → L)) (t : ℕ) : Bool :=
  !S.hlt (S.run c t).1 && decide (S.pty (S.run c (t + 1)).1 ≠ S.pty (S.run c t).1)

open Classical in
/-- Halting time (`0` if the run never halts). -/
noncomputable def haltT (c : K × (κ → L)) : ℕ :=
  if h : ∃ t, S.hlt (S.run c t).1 = true then Nat.find h else 0

/-- Number of crossings before halting. -/
noncomputable def nCross (c : K × (κ → L)) : ℕ := Nat.count (fun t => S.crossB c t = true) (S.haltT c)

/-- Time of crossing number `i` (`0`-based). -/
noncomputable def crossTime (c : K × (κ → L)) (i : ℕ) : ℕ := Nat.nth (fun t => S.crossB c t = true) i

/-- Message of crossing number `i`. -/
noncomputable def msgAt (c : K × (κ → L)) (i : ℕ) : Msg :=
  S.msg (S.run c (S.crossTime c i)).1 (S.run c (S.crossTime c i + 1)).1

/-- Start time of segment `i`: `0`, or one step after crossing number `i - 1`. -/
noncomputable def segStart (c : K × (κ → L)) (i : ℕ) : ℕ :=
  if i = 0 then 0 else S.crossTime c (i - 1) + 1

/-- The transcript with budget `C`: the first `C` messages (padded with `none`) and the outcome
(`none` = more than `C` crossings). -/
noncomputable def trans (c : K × (κ → L)) (C : ℕ) : (Fin C → Option Msg) × Option Bool :=
  (fun i => if (i : ℕ) < S.nCross c then some (S.msgAt c i) else none,
   if S.nCross c ≤ C then some (S.outB (S.run c (S.haltT c)).1) else none)

/-- The control after a crossing step is determined by the party before it and the message. -/
def Decodable : Prop :=
  ∀ (k₁ k₂ : K) (l₁ l₂ : L), S.pty k₁ = S.pty k₂ → S.hlt k₁ = false → S.hlt k₂ = false →
    S.pty (S.F k₁ l₁).1 ≠ S.pty k₁ → S.pty (S.F k₂ l₂).1 ≠ S.pty k₂ →
    S.msg k₁ (S.F k₁ l₁).1 = S.msg k₂ (S.F k₂ l₂).1 → (S.F k₁ l₁).1 = (S.F k₂ l₂).1

end YlLocSys

/-! ### 2. One-tape machines -/

/-- A one-tape machine with input signs at fixed cells. -/
structure YlTape (ι St Γ : Type*) where
  /-- the cell of each input sign -/
  pos : ι → ℤ
  /-- initial content of each cell -/
  init : ℤ → (ι → Bool) → Γ
  /-- the initial content of cell `p` depends only on the signs placed at `p` -/
  init_local : ∀ (p : ℤ) (x y : ι → Bool), (∀ j, pos j = p → x j = y j) → init p x = init p y
  /-- start cell -/
  start : ℤ
  /-- start state -/
  q0 : St
  /-- transition: new state, written symbol, move -/
  δ : St → Γ → St × Γ × SignType
  /-- halting states and their outputs -/
  out : St → Option Bool

/-- Cut partition of `ℤ` into intervals of length `q` with offset `o`: the interval index of cell `p`. -/
def ylParty (q : ℕ) (o p : ℤ) : ℤ := (p - o) / (q : ℤ)

namespace YlTape

variable {ι St Γ : Type*} (M : YlTape ι St Γ)

/-- One step of the machine on (state, head cell) and tape. -/
def step (c : (St × ℤ) × (ℤ → Γ)) : (St × ℤ) × (ℤ → Γ) :=
  if (M.out c.1.1).isSome then c
  else (((M.δ c.1.1 (c.2 c.1.2)).1, c.1.2 + (((M.δ c.1.1 (c.2 c.1.2)).2.2 : SignType) : ℤ)),
    Function.update c.2 c.1.2 (M.δ c.1.1 (c.2 c.1.2)).2.1)

/-- Initial configuration on input `x`. -/
def initCfg (x : ι → Bool) : (St × ℤ) × (ℤ → Γ) := ((M.q0, M.start), fun p => M.init p x)

/-- Configuration after `t` steps. -/
def cfg (x : ι → Bool) (t : ℕ) : (St × ℤ) × (ℤ → Γ) := M.step^[t] (M.initCfg x)

/-- The machine halts on every input. -/
def Halts : Prop := ∀ x : ι → Bool, ∃ t, (M.out (M.cfg x t).1.1).isSome = true

open Classical in
/-- Number of steps `W(x)` (`0` if the machine does not halt on `x`). -/
noncomputable def haltTime (x : ι → Bool) : ℕ :=
  if h : ∃ t, (M.out (M.cfg x t).1.1).isSome = true then Nat.find h else 0

/-- Acceptance indicator: the output at halting is `true`. -/
noncomputable def acc (x : ι → Bool) : ℝ :=
  if M.out (M.cfg x (M.haltTime x)).1.1 = some true then 1 else 0

/-- Number of steps before halting that cross a cut of the partition `(q, o)`. -/
noncomputable def crossings (q : ℕ) (o : ℤ) (x : ι → Bool) : ℕ :=
  ((range (M.haltTime x)).filter
    (fun t => ylParty q o (M.cfg x (t + 1)).1.2 ≠ ylParty q o (M.cfg x t).1.2)).card

/-- At most `D` input signs per cell. -/
def DensityLe [Fintype ι] (D : ℕ) : Prop := ∀ p : ℤ, (univ.filter (fun j => M.pos j = p)).card ≤ D

end YlTape

/-- The tape machine as a local-access system for the partition `(q, o)`. -/
def ylTapeSys {ι St Γ : Type*} (M : YlTape ι St Γ) (q : ℕ) (o : ℤ) :
    YlLocSys (St × ℤ) ℤ (ℤ → Option Γ) (St × Bool) where
  pty k := ylParty q o k.2
  F k l := match l k.2 with
    | some a => (((M.δ k.1 a).1, k.2 + (((M.δ k.1 a).2.2 : SignType) : ℤ)),
        Function.update l k.2 (some (M.δ k.1 a).2.1))
    | none => (k, l)
  hlt k := (M.out k.1).isSome
  msg k k' := (k'.1, decide (k.2 < k'.2))
  outB k := decide (M.out k.1 = some true)

/-- Encoding of a tape configuration: party `π` holds the tape on its interval. -/
def ylTapeEnc {St Γ : Type*} (q : ℕ) (o : ℤ) (c : (St × ℤ) × (ℤ → Γ)) :
    (St × ℤ) × (ℤ → ℤ → Option Γ) :=
  (c.1, fun π p => if ylParty q o p = π then some (c.2 p) else none)

/-- Initial configuration of `ylTapeSys`. -/
def ylTapeInit {ι St Γ : Type*} (M : YlTape ι St Γ) (q : ℕ) (o : ℤ) (x : ι → Bool) :
    (St × ℤ) × (ℤ → ℤ → Option Γ) :=
  ylTapeEnc q o (M.initCfg x)

/-- The crossing transcript of the tape machine with budget `C`. -/
noncomputable def ylTapeTrans {ι St Γ : Type*} (M : YlTape ι St Γ) (q : ℕ) (o : ℤ) (C : ℕ) (x : ι → Bool) :
    (Fin C → Option (St × Bool)) × Option Bool :=
  (ylTapeSys M q o).trans (ylTapeInit M q o x) C

/-- Decision "accepted within the budget". -/
def ylTapeA {C : ℕ} {Msg : Type*} (t : (Fin C → Option Msg) × Option Bool) : ℝ :=
  if t.2 = some true then 1 else 0

/-- Decision "time-out" (more crossings than the budget). -/
def ylTapeB {C : ℕ} {Msg : Type*} (t : (Fin C → Option Msg) × Option Bool) : ℝ :=
  if t.2 = none then 1 else 0

/-! ### 3. Fixed circuit layouts -/

/-- A gate: site, argument sources (input terminal or gate index), arbitrary Boolean function. -/
structure YlGate (ι : Type*) (d : ℕ) where
  /-- site of the gate -/
  pos : Fin d → ℤ
  /-- number of argument slots -/
  arity : ℕ
  /-- source of each slot -/
  src : Fin arity → ι ⊕ ℕ
  /-- the gate function -/
  fn : (Fin arity → Bool) → Bool

/-- A circuit with a fixed layout in `ℤ^d`. -/
structure YlLayout (ι : Type*) (d : ℕ) where
  /-- sites of the input terminals -/
  ipos : ι → Fin d → ℤ
  /-- gates in topological order -/
  gates : List (YlGate ι d)

/-- Manhattan distance. -/
def ylL1 {d : ℕ} (a b : Fin d → ℤ) : ℕ := ∑ i, (a i - b i).natAbs

/-- The cube of side `s` and offset `o` containing `p`. -/
def ylCube {d : ℕ} (s : ℕ) (o p : Fin d → ℤ) : Fin d → ℤ := fun i => (p i - o i) / (s : ℤ)

namespace YlLayout

variable {ι : Type*} {d : ℕ} (C : YlLayout ι d)

/-- Value of gate `k` (`false` if `k` is not a gate); references to gates `k' ≥ k` read `false`. -/
def gval (x : ι → Bool) (k : ℕ) : Bool :=
  if hk : k < C.gates.length then
    (C.gates[k]).fn (fun i => match (C.gates[k]).src i with
      | Sum.inl j => x j
      | Sum.inr k' => if h : k' < k then gval x k' else false)
  else false
termination_by k

/-- Wires: (gate, argument slot). -/
abbrev Wire := Σ k : Fin C.gates.length, Fin (C.gates.get k).arity

/-- The bit carried by a wire. -/
def wval (x : ι → Bool) (w : C.Wire) : Bool :=
  match (C.gates.get w.1).src w.2 with
  | Sum.inl j => x j
  | Sum.inr k' => if k' < (w.1 : ℕ) then C.gval x k' else false

/-- Site of the source of a wire (the gate's own site for a constant reference). -/
def srcPos (w : C.Wire) : Fin d → ℤ :=
  match (C.gates.get w.1).src w.2 with
  | Sum.inl j => C.ipos j
  | Sum.inr k' => if h : k' < (w.1 : ℕ) then (C.gates.get ⟨k', lt_trans h w.1.isLt⟩).pos
      else (C.gates.get w.1).pos

/-- Site of the gate a wire feeds. -/
def dstPos (w : C.Wire) : Fin d → ℤ := (C.gates.get w.1).pos

/-- Total Manhattan wire length. -/
def wireLen : ℕ := ∑ w : C.Wire, ylL1 (C.srcPos w) (C.dstPos w)

/-- Output: the value of the last gate (`false` if there are no gates). -/
def output (x : ι → Bool) : Bool := C.gval x (C.gates.length - 1)

/-- Acceptance indicator. -/
def acc (x : ι → Bool) : ℝ := if C.output x then 1 else 0

/-- Wires cut by the cube partition `(s, o)`. -/
def cutW (s : ℕ) (o : Fin d → ℤ) : Finset C.Wire :=
  univ.filter (fun w => ylCube s o (C.srcPos w) ≠ ylCube s o (C.dstPos w))

/-- Blackboard transcript of the cube parties: bits on the cut wires and the output. -/
def cutTrans (s : ℕ) (o : Fin d → ℤ) (x : ι → Bool) : (C.cutW s o → Bool) × Bool :=
  (fun w => C.wval x w.1, C.output x)

/-- At most `D` input terminals per site. -/
def DensityLe [Fintype ι] (D : ℕ) : Prop := ∀ p : Fin d → ℤ, (univ.filter (fun j => C.ipos j = p)).card ≤ D

end YlLayout

/-! ### 4. Constants -/

/-- Constant of the one-tape bound: `Δ³ rereadC(Δ/3)/345600`. -/
noncomputable def ylTapeC (Δ : ℝ) : ℝ := Δ ^ 3 * rereadC (Δ / 3) / 345600

end GwExponent.Algebra
