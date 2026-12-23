-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs
import GwExponent.Algebra.FreshDefs

/-!
# Machines that re-read their input: definitions (part `Reread`)

Sources: `REREAD.md` sect. 2 and 4 (Thm 2, Thm 3),
`PIPE2.md` sect. 2 (Thm 2.1, Cor. 2.2), `TWOPASS.md` Prop. A4 (a), (b).

Everything is finite; laws are the product laws `prodLaw μ` of `Streaming/Defs.lean`.

## Oblivious machines (`OMachine`)
An oblivious machine is a *program*: a list of instructions `(a, f)`, where `a : Option ι` is the address
read at that step (`none` = an internal step that reads nothing) and `f : St → Bool → St` the transition
(for `none` the bit argument is `false`). The address sequence is fixed (input-independent) and the
transitions may depend on the time (the position in the list): this is REREAD's oblivious model
("`a_t(v) = a_t` independent of `v`", transitions `δ_t`), with internal steps allowed.
* A multi-stage streaming pipeline (stage `t` = one pass of a streaming machine `M_t` over an order `L_t`,
  all on a common state type, the state at the end of a pass handed to the next stage) is the program
  `pipeline` (PIPE2 sect. 2: "the state at the end of a pass is the start of the next"). The ordinary
  `p`-pass machine of `Streaming.Main` is `pipeline` with `p` copies of `(M, order)`.
* `hardwire C c O` fixes the bits on `C` to the values `c`: reads of `C` become internal steps.
* The rectangle-transcript lemma (`RereadOTrace`) cuts the program at the changes of block along
  `O.reads`; it is the only place where the program structure is used.

## Adaptive machines with bounded re-read gap (REREAD Thm 3)
`AMachine` of part `Fresh` (every step reads; step index = time). `GapBounded M T w`: on every input, two
consecutive reads of the same address within the horizon `T` are at most `w` steps apart.
The simulation keeps a FIFO `Cache ι w` of the last `w` (address, value) pairs (slot 0 newest) and the time.
`simTree M T k b t s c` is the decision tree that simulates at most `k` steps of `M` from time `t`, state `s`,
cache `c`, probing the input only on cache misses and at most `b` times; its leaves are the configurations
`(time, state, cache)` where it stopped. `cacheEpoch M T w q` is the epoch machine whose epochs are these trees
with budget `q` (cut after every `q` probes; the time is part of the boundary state).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Oblivious machines -/

/-- An oblivious machine: a fixed program of (address or internal step, transition) instructions. -/
structure OMachine (ι St : Type*) where
  init : St
  prog : List (Option ι × (St → Bool → St))
  accept : St → Bool

namespace OMachine

variable {ι St : Type*}

/-- The bit an instruction sees: `x j` for a read of `j`, `false` for an internal step. -/
def bitAt (x : ι → Bool) : Option ι → Bool
  | some j => x j
  | none => false

/-- Running a program from state `s`. -/
def runFrom (x : ι → Bool) : List (Option ι × (St → Bool → St)) → St → St
  | [], s => s
  | af :: P, s => runFrom x P (af.2 s (bitAt x af.1))

/-- Final state. -/
def run (O : OMachine ι St) (x : ι → Bool) : St := runFrom x O.prog O.init

/-- Acceptance indicator. -/
def acc (O : OMachine ι St) (x : ι → Bool) : ℝ := if O.accept (O.run x) then 1 else 0

/-- The address sequence (reads only, in order; repetitions allowed). -/
def reads (O : OMachine ι St) : List ι := O.prog.filterMap Prod.fst

/-- Overwrite the bits on `C` by `c`. -/
def merge [DecidableEq ι] (C : Finset ι) (c x : ι → Bool) : ι → Bool :=
  fun j => if j ∈ C then c j else x j

/-- Hard-wire the bits on `C` to the values `c`: reads of `C` become internal steps. -/
def hardwire [DecidableEq ι] (C : Finset ι) (c : ι → Bool) (O : OMachine ι St) : OMachine ι St where
  init := O.init
  prog := O.prog.map (fun af => match af.1 with
    | some j => if j ∈ C then ((none : Option ι), fun s _ => af.2 s (c j)) else af
    | none => af)
  accept := O.accept

/-- Multi-stage streaming pipeline: stage `(M, L)` is one pass of the streaming machine `M` over the
order `L`; the stages run one after another on a common state type. -/
def pipeline (init : St) (stages : List (Machine ι St × List ι)) (accept : St → Bool) :
    OMachine ι St where
  init := init
  prog := stages.flatMap (fun ML => ML.2.map (fun j => ((some j : Option ι), fun s b => ML.1.step s j b)))
  accept := accept

end OMachine

/-- Acceptance gap of an oblivious machine under means `μ`: mixture minus null. -/
noncomputable def oGap {ι St Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] (μ : Θ → ι → ℝ)
    (O : OMachine ι St) : ℝ :=
  mixExpect μ O.acc - expect nullLaw O.acc

/-- Chirp means with the central window `|t| < w` and the extra set `C` switched off. -/
noncomputable def zeroMean (m : ℕ) (h w : ℝ) (C : Finset (CIdx m)) (θ : Label m) (j : CIdx m) : ℝ :=
  if j ∈ C then 0 else truncMean m h w θ j

/-! ### Scan orders (PIPE2 Cor. 2.2, TWOPASS Prop. A4) -/

/-- Both sign bits of a time, in quadrature order. -/
def bothBits {m : ℕ} (l : Fin (m ^ 3)) : List (CIdx m) := [(l, 0), (l, 1)]

/-- Time order (row-major order of the grid `q₁ × q₂`, `q₁ q₂ = n`). -/
def timeOrder (m : ℕ) : List (CIdx m) := (List.finRange (m ^ 3)).flatMap bothBits

/-- Column-major order of the grid `q₁ × q₂` (time `l = a q₂ + b` is row `a`, column `b`): columns
`b = 0, …, q₂-1` one after another, each column in increasing row `a`. Times `≥ n` (only if `q₁ q₂ ≠ n`)
are skipped. -/
def colOrder (m q₁ q₂ : ℕ) : List (CIdx m) :=
  (List.range q₂).flatMap (fun b => (List.range q₁).flatMap (fun a =>
    if h : a * q₂ + b < m ^ 3 then bothBits ⟨a * q₂ + b, h⟩ else []))

/-- Decimation order: residue classes of the time mod `d` one after another, each in increasing time. -/
def decOrder (m d : ℕ) : List (CIdx m) :=
  (List.range d).flatMap (fun r => ((List.finRange (m ^ 3)).filter (fun l : Fin (m ^ 3) => (l : ℕ) % d = r)).flatMap bothBits)

/-- Grid blocks: row class `⌊a k/q₁⌋` and column class `⌊b k/q₂⌋` of the time `l = a q₂ + b`
(clamped to `Fin (k + 1)`; the clamp is inactive when `q₁ q₂ = n`). -/
def gridBlk (m q₁ q₂ k : ℕ) (j : CIdx m) : Fin (k + 1) × Fin (k + 1) :=
  (⟨min (((j.1 : ℕ) / q₂) * k / q₁) k, by omega⟩, ⟨min (((j.1 : ℕ) % q₂) * k / q₂) k, by omega⟩)

/-- Interval blocks of the time axis: `⌊l K/n⌋` (in `Fin (K + 1)`; it is `< K` for `K ≥ 1`). -/
def intBlk (m K : ℕ) (j : CIdx m) : Fin (K + 1) := ⟨min ((j.1 : ℕ) * K / m ^ 3) K, by omega⟩

/-! ### Re-read spans and epoch crossing (REREAD Thm 2) -/

/-- First position of `j` in the address list (`= length` if absent). -/
def firstPos {ι : Type*} [DecidableEq ι] (L : List ι) (j : ι) : ℕ := L.idxOf j

/-- Last position of `j` in the address list (`0` if absent). -/
def lastPos {ι : Type*} [DecidableEq ι] (L : List ι) (j : ι) : ℕ :=
  ((List.range L.length).filter (fun t => L[t]? = some j)).foldr max 0

/-- Re-read span `w_j = last - first` (`0` if `j` is read at most once). -/
def span {ι : Type*} [DecidableEq ι] (L : List ι) (j : ι) : ℕ :=
  if j ∈ L then lastPos L j - firstPos L j else 0

/-- Total span `W = ∑_j w_j`. -/
def totalSpan {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) : ℕ := ∑ j, span L j

/-- Epoch of position `t` for epoch length `q` and offset `U`: `⌊(t + U)/q⌋`. -/
def epochOf (q U t : ℕ) : ℕ := (t + U) / q

/-- Coordinates whose reads lie in at least two epochs. -/
def crossSet {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) (q U : ℕ) : Finset ι :=
  univ.filter (fun j => j ∈ L ∧ epochOf q U (firstPos L j) ≠ epochOf q U (lastPos L j))

/-- Blocks for REREAD Thm 2: a coordinate that is read and not crossing goes to the block of its epoch
(clamped to `Fin (len + 1)`), every other coordinate to its own singleton block. -/
def epochBlk {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) (q U : ℕ) (j : ι) :
    ι ⊕ Fin (L.length + 1) :=
  if j ∈ L ∧ j ∉ crossSet L q U then
    Sum.inr ⟨min (epochOf q U (firstPos L j)) L.length, by omega⟩
  else Sum.inl j

/-! ### Bounded re-read gap and the cache simulation (REREAD Thm 3) -/

namespace AMachine

variable {ι St : Type*}

/-- Consecutive reads of the same address are at most `w` steps apart, on every input, within `T` steps. -/
def GapBounded (M : AMachine ι St) (T w : ℕ) : Prop :=
  ∀ x : ι → Bool, ∀ i k : ℕ, ∀ hk : k < ((M.unroll 0 T M.init).reads x).length, i < k →
    ((M.unroll 0 T M.init).reads x)[i]? = some (((M.unroll 0 T M.init).reads x)[k]) →
    (∀ l, i < l → l < k → ((M.unroll 0 T M.init).reads x)[l]? ≠
      some (((M.unroll 0 T M.init).reads x)[k])) → k - i ≤ w

end AMachine

/-- FIFO cache of (address, value) pairs; slot `0` is the newest. -/
abbrev Cache (ι : Type*) (w : ℕ) := Fin w → Option (ι × Bool)

namespace Cache

variable {ι : Type*} {w : ℕ}

/-- The empty cache. -/
def empty : Cache ι w := fun _ => none

/-- Push a new entry: it goes to slot `0`, every other entry moves one slot back, the oldest drops out. -/
def push (c : Cache ι w) (e : ι × Bool) : Cache ι w :=
  fun i => if h : (i : ℕ) = 0 then some e else c ⟨(i : ℕ) - 1, by omega⟩

/-- The cache holding the last `w` entries of a history `P` (slot `i` = the `i`-th entry from the end). -/
def ofList (P : List (ι × Bool)) : Cache ι w := fun i => P.reverse[(i : ℕ)]?

/-- Look up the value of address `j` (newest entry first). -/
def find [DecidableEq ι] (c : Cache ι w) (j : ι) : Option Bool :=
  (((List.finRange w).filterMap c).find? (fun e => decide (e.1 = j))).map Prod.snd

end Cache

/-- Explicit constant of the switch-number bounds: `7 Δ² c₂²/19200`, `c₂ = min (Δ²/128) (1/2)`
(the central window is `w = c₂/h²`, as in `Streaming.Main` and `freshC`). -/
noncomputable def rereadC (Δ : ℝ) : ℝ := 7 * Δ ^ 2 * (min (Δ ^ 2 / 128) (1 / 2)) ^ 2 / 19200

/-- Clamp a time to `Fin (T + 1)`. -/
def clampT (T t : ℕ) : Fin (T + 1) := ⟨min t T, by omega⟩

namespace AMachine

variable {ι St : Type*}

/-- Cache simulation of at most `k` steps of `M` from time `t`, state `s`, cache `c`, with at most `b`
probes: a cache hit uses the stored value, a miss probes the input (a tree node). Leaves are the
configurations where the simulation stopped: out of steps, `M` halted, or a miss with no probe left. -/
def simTree [DecidableEq ι] {w : ℕ} (M : AMachine ι St) (T : ℕ) :
    ℕ → ℕ → ℕ → St → Cache ι w → QTree ι (Fin (T + 1) × St × Cache ι w)
  | 0, _, t, s, c => QTree.leaf (clampT T t, s, c)
  | k + 1, b, t, s, c =>
      match M.query t s with
      | none => QTree.leaf (clampT T t, s, c)
      | some j =>
          match c.find j with
          | some v => simTree M T k b (t + 1) (M.step t s v) (c.push (j, v))
          | none =>
              match b with
              | 0 => QTree.leaf (clampT T t, s, c)
              | b + 1 => QTree.node j
                  (simTree M T k b (t + 1) (M.step t s false) (c.push (j, false)))
                  (simTree M T k b (t + 1) (M.step t s true) (c.push (j, true)))

/-- The cache machine cut after every `q` probes: boundary states `(time, state, cache)`. -/
def cacheEpoch [DecidableEq ι] (M : AMachine ι St) (T w q : ℕ) :
    EpochMachine ι (Fin (T + 1) × St × Cache ι w) where
  init := (clampT T 0, M.init, Cache.empty)
  epoch _ σ := M.simTree T (T - σ.1) q σ.1 σ.2.1 σ.2.2
  accept σ := M.accept σ.2.1

end AMachine

end GwExponent.Algebra
