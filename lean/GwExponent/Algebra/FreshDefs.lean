-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# Adaptive read-once machines and fresh epochs: definitions (part `Fresh`)

Source: `FRESH.md` (all of it), with the weak-block machinery of
`STREAMING.md` sect. 1-2 (already in Lean: `GwExponent.Streaming.*`).

Everything is finite. Inputs are bit vectors `x : ι → Bool` (`Fintype ι`), laws are the explicit
product laws `prodLaw μ` of `Streaming/Defs.lean` (bit `true ↦ +1`).

## Representation (why decision trees)

Adaptivity makes the set of bits read path-dependent. We represent every adaptive computation that
reads finitely many bits as a **decision tree** `QTree ι α` (`node i t₀ t₁` queries bit `i` and
continues in `t₀` if it is `false`, in `t₁` if it is `true`; `leaf a` outputs `a`). Two semantics:

* the **input semantics**: `T.eval x`, `T.path x` (the list of `(index, answer)` pairs on the path of
  `x`), `T.reads x` (the indices on that path);
* the **fresh semantics** `freshE μ T Φ`, defined by recursion on the tree: every query is answered
  by a *fresh* independent sign with mean `μ i`. It is the expectation of a path functional
  `Φ : List (ι × Bool) → α → ℝ` for a machine whose every query is fresh.

"The next bit is fresh and fair given the past" is then a **lemma**, not an assumption:
`FreshBridge.freshE_eq_expect` says that the two semantics agree,
`expect (prodLaw μ) (fun x => Φ (T.path x) (T.eval x)) = freshE μ T Φ`,
whenever no index is read twice on any input (`∀ x, (T.reads x).Nodup`).

Composition of trees is `bind` (graft `f a` at every leaf `a`); in the fresh semantics it is the
composition of Markov kernels (`FreshLawBind.law_bind`). This gives the Markov property of the
epoch-boundary states (FRESH.md, "the epoch's conditional transition law is exactly that of the
computation started from the stated memory with a fresh product input").

## Machines

* `EpochMachine ι St`: start state, for every epoch `e` and boundary state `s` an arbitrary adaptive
  computation `epoch e s : QTree ι St` (internal work and memory are free inside an epoch; only the
  boundary state in `St` is passed on), and an acceptance map. `tree p` is the whole `p`-epoch run
  as one tree (`bind` of the epochs), `run p x` the final boundary state, `reads p x` the bits read.
  `Fresh p`: no bit is read twice in the whole run on any input (in particular no cross-epoch
  re-read). `EpochDepth q`: every epoch program reads at most `q` bits on every path.
* `AMachine ι St`: an adaptive machine with at most `|St|` states per step (S = log₂|St| bits). At
  read number `r` in state `s` it either queries bit `query r s = some i` and moves to
  `step r s (x i)`, or halts (`none`). The step index is the number of reads so far (a nonuniform,
  leveled branching program; a time-independent machine / ordinary read-once branching program is
  the special case where `query`, `step` ignore `r`). `unroll r k s` is the `k`-step computation as a
  decision tree with leaves `(state, halted)`. `ReadOnce T`: no bit is read twice in `T` steps, on
  any input. `toEpoch q` cuts the run after every `q` reads; its boundary states are
  `St × Bool` (state and halt flag), which is where `S + 1` comes from.

## Fresh moments (recursive, null fresh semantics)

For the per-epoch estimate of FRESH.md we need the null moments of the adaptive likelihood ratio
`L = ∏_{(j,b) ∈ path} (1 + μ_j sgn b)` (`pathLR`) and of its linear part (`pathLin`). They are
defined by recursion on the tree with a multiplier/offset parameter, which makes each martingale
estimate of FRESH.md a short induction:

* `nR T`        = `E₀ τ` (expected number of reads),
* `vM μ c T`    = `E₀ (c L - 1)²`,
* `uM μ c T`    = `E₀ ∑_{k<τ} (c L_k - 1)²` (`L_k` the partial products),
* `wM μ c T`    = `E₀ ∑_{k<τ} c² L_k²`,
* `eM μ c a T`  = `E₀ (c L - a - S)²`, `S = pathLin μ` the linear term,
* `yM a s T`    = `E₀ ∑_{k<τ} (s + A_k)²`, `A = pathLin a`,
* `fM a s T`    = `E₀ (s + A)⁴`.
`FreshMomBridge` identifies the recursive definitions with `freshE 0 T` of the path functionals.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Decision trees over input bits `ι` with outputs in `α`. -/
inductive QTree (ι α : Type*) where
  | leaf : α → QTree ι α
  | node : ι → QTree ι α → QTree ι α → QTree ι α

namespace QTree

variable {ι α β : Type*}

/-- Output on input `x`. -/
def eval (x : ι → Bool) : QTree ι α → α
  | leaf a => a
  | node i t₀ t₁ => if x i then eval x t₁ else eval x t₀

/-- The path of `x`: the list of queried indices with their answers. -/
def path (x : ι → Bool) : QTree ι α → List (ι × Bool)
  | leaf _ => []
  | node i t₀ t₁ => (i, x i) :: (if x i then path x t₁ else path x t₀)

/-- The indices read on input `x`. -/
def reads (x : ι → Bool) (T : QTree ι α) : List ι := (T.path x).map Prod.fst

/-- Syntactic depth (longest root-leaf path). -/
def depth : QTree ι α → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max (depth t₀) (depth t₁) + 1

/-- Grafting: replace every leaf `a` by the tree `f a`. -/
def bind : QTree ι α → (α → QTree ι β) → QTree ι β
  | leaf a, f => f a
  | node i t₀ t₁, f => node i (bind t₀ f) (bind t₁ f)

/-- Fresh semantics: expectation of the path functional `Φ` when every query `i` is answered by a
fresh independent sign with mean `μ i` (weights `(1 + μ i sgn b)/2`). -/
noncomputable def freshE (μ : ι → ℝ) : QTree ι α → (List (ι × Bool) → α → ℝ) → ℝ
  | leaf a, Φ => Φ [] a
  | node i t₀ t₁, Φ =>
      (1 + μ i * sgn false) / 2 * freshE μ t₀ (fun p a => Φ ((i, false) :: p) a) +
      (1 + μ i * sgn true) / 2 * freshE μ t₁ (fun p a => Φ ((i, true) :: p) a)

/-- Output law in the fresh semantics. -/
noncomputable def law [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α) (a : α) : ℝ :=
  freshE μ T (fun _ b => if b = a then 1 else 0)

/-- Expected number of reads, null fresh semantics: `E₀ τ`. -/
noncomputable def nR : QTree ι α → ℝ
  | leaf _ => 0
  | node _ t₀ t₁ => 1 + (nR t₀ + nR t₁) / 2

/-- `E₀ (c L - 1)²` for the adaptive likelihood ratio `L` (null fresh semantics). -/
noncomputable def vM (μ : ι → ℝ) : ℝ → QTree ι α → ℝ
  | c, leaf _ => (c - 1) ^ 2
  | c, node i t₀ t₁ =>
      (vM μ (c * (1 + μ i * sgn false)) t₀ + vM μ (c * (1 + μ i * sgn true)) t₁) / 2

/-- `E₀ ∑_{k<τ} (c L_k - 1)²` (partial products `L_k`, null fresh semantics). -/
noncomputable def uM (μ : ι → ℝ) : ℝ → QTree ι α → ℝ
  | _, leaf _ => 0
  | c, node i t₀ t₁ =>
      (c - 1) ^ 2 + (uM μ (c * (1 + μ i * sgn false)) t₀ + uM μ (c * (1 + μ i * sgn true)) t₁) / 2

/-- `E₀ ∑_{k<τ} c² L_k²` (null fresh semantics). -/
noncomputable def wM (μ : ι → ℝ) : ℝ → QTree ι α → ℝ
  | _, leaf _ => 0
  | c, node i t₀ t₁ =>
      c ^ 2 + (wM μ (c * (1 + μ i * sgn false)) t₀ + wM μ (c * (1 + μ i * sgn true)) t₁) / 2

/-- `E₀ (c L - a - S)²`, `S` the adaptive linear term `∑_{(j,b) ∈ path} μ_j sgn b`. -/
noncomputable def eM (μ : ι → ℝ) : ℝ → ℝ → QTree ι α → ℝ
  | c, a, leaf _ => (c - a) ^ 2
  | c, a, node i t₀ t₁ =>
      (eM μ (c * (1 + μ i * sgn false)) (a + μ i * sgn false) t₀ +
        eM μ (c * (1 + μ i * sgn true)) (a + μ i * sgn true) t₁) / 2

/-- `E₀ ∑_{k<τ} (s + A_k)²`, `A_k` the partial sums of `∑ a_j sgn b` along the path. -/
noncomputable def yM (a : ι → ℝ) : ℝ → QTree ι α → ℝ
  | _, leaf _ => 0
  | s, node i t₀ t₁ =>
      s ^ 2 + (yM a (s + a i * sgn false) t₀ + yM a (s + a i * sgn true) t₁) / 2

/-- `E₀ (s + A)⁴`, `A = ∑_{(j,b) ∈ path} a_j sgn b`. -/
noncomputable def fM (a : ι → ℝ) : ℝ → QTree ι α → ℝ
  | s, leaf _ => s ^ 4
  | s, node i t₀ t₁ => (fM a (s + a i * sgn false) t₀ + fM a (s + a i * sgn true) t₁) / 2

end QTree

/-- Likelihood ratio of a path: `∏_{(j,b)} (1 + μ_j sgn b)`. -/
noncomputable def pathLR {ι : Type*} (μ : ι → ℝ) (p : List (ι × Bool)) : ℝ :=
  (p.map (fun jb => 1 + μ jb.1 * sgn jb.2)).prod

/-- Linear term of a path: `∑_{(j,b)} a_j sgn b`. -/
noncomputable def pathLin {ι : Type*} (a : ι → ℝ) (p : List (ι × Bool)) : ℝ :=
  (p.map (fun jb => a jb.1 * sgn jb.2)).sum

/-- Drift of `log L` along a path: `∑_{(j,b)} -log(1 - μ_j²)/2 ≥ 0`. -/
noncomputable def pathDrift {ι : Type*} (μ : ι → ℝ) (p : List (ι × Bool)) : ℝ :=
  (p.map (fun jb => -Real.log (1 - μ jb.1 ^ 2) / 2)).sum

/-- The atanh coefficients `a_j = (log(1+μ_j) - log(1-μ_j))/2`, so that
`log(1 + μ s) = a s - (-log(1-μ²)/2)` for `s = ±1`. -/
noncomputable def atanhCoef {ι : Type*} (μ : ι → ℝ) (j : ι) : ℝ :=
  (Real.log (1 + μ j) - Real.log (1 - μ j)) / 2

/-! ### Epoch machines -/

/-- A machine run in epochs: in epoch `e` from boundary state `s` it runs the adaptive computation
`epoch e s` (arbitrary internal work, any number of reads), whose output is the next boundary
state. -/
structure EpochMachine (ι St : Type*) where
  init : St
  epoch : ℕ → St → QTree ι St
  accept : St → Bool

namespace EpochMachine

variable {ι St : Type*}

/-- The first `p` epochs as one decision tree. -/
def tree (M : EpochMachine ι St) : ℕ → QTree ι St
  | 0 => QTree.leaf M.init
  | e + 1 => (tree M e).bind (M.epoch e)

/-- Boundary state after `p` epochs. -/
def run (M : EpochMachine ι St) (p : ℕ) (x : ι → Bool) : St := (M.tree p).eval x

/-- All bits read in the first `p` epochs, in order. -/
def reads (M : EpochMachine ι St) (p : ℕ) (x : ι → Bool) : List ι := (M.tree p).reads x

/-- Freshness: no bit is read twice in the first `p` epochs, on any input. -/
def Fresh (M : EpochMachine ι St) (p : ℕ) : Prop := ∀ x, (M.reads p x).Nodup

/-- Every epoch program reads at most `q` bits on every path. -/
def EpochDepth (M : EpochMachine ι St) (q : ℕ) : Prop := ∀ e s, (M.epoch e s).depth ≤ q

/-- Acceptance indicator after `p` epochs. -/
def acc (M : EpochMachine ι St) (p : ℕ) (x : ι → Bool) : ℝ :=
  if M.accept (M.run p x) then 1 else 0

end EpochMachine

/-! ### Adaptive machines (leveled branching programs) -/

/-- An adaptive machine: at read number `r` in state `s` it queries `query r s` (`none` = halt) and
moves to `step r s b` on answer `b`. -/
structure AMachine (ι St : Type*) where
  init : St
  query : ℕ → St → Option ι
  step : ℕ → St → Bool → St
  accept : St → Bool

namespace AMachine

variable {ι St : Type*}

/-- The `k`-step computation from read number `r` and state `s`, as a decision tree with leaves
`(state, halted)`. -/
def unroll (M : AMachine ι St) : ℕ → ℕ → St → QTree ι (St × Bool)
  | _, 0, s => QTree.leaf (s, false)
  | r, k + 1, s =>
      match M.query r s with
      | none => QTree.leaf (s, true)
      | some i => QTree.node i (unroll M (r + 1) k (M.step r s false))
          (unroll M (r + 1) k (M.step r s true))

/-- State after (at most) `T` steps. -/
def state (M : AMachine ι St) (T : ℕ) (x : ι → Bool) : St := ((M.unroll 0 T M.init).eval x).1

/-- Read-once on every input within `T` steps. -/
def ReadOnce (M : AMachine ι St) (T : ℕ) : Prop := ∀ x, ((M.unroll 0 T M.init).reads x).Nodup

/-- Acceptance indicator after `T` steps. -/
def acc (M : AMachine ι St) (T : ℕ) (x : ι → Bool) : ℝ :=
  if M.accept (M.state T x) then 1 else 0

/-- The machine stopped after `T₀` reads (`query = none` from read number `T₀` on). -/
def cut (M : AMachine ι St) (T₀ : ℕ) : AMachine ι St where
  init := M.init
  query r s := if r < T₀ then M.query r s else none
  step := M.step
  accept := M.accept

/-- Cut the run after every `q` reads: boundary states are `(state, halted)`. -/
def toEpoch (M : AMachine ι St) (q : ℕ) : EpochMachine ι (St × Bool) where
  init := (M.init, false)
  epoch e sh := if sh.2 then QTree.leaf sh else M.unroll (e * q) q sh.1
  accept sh := M.accept sh.1

end AMachine

/-- Explicit constant of the epoch bound: with `c₂ = min (Δ²/128) (1/2)` (the central window is
`w = c₂/h²`, as in `Streaming.Main`), `freshC Δ = min (1/4) (min (Δ²/64) (9 Δ² c₂² / 38400))`. -/
noncomputable def freshC (Δ : ℝ) : ℝ :=
  min (1 / 4) (min (Δ ^ 2 / 64) (9 * Δ ^ 2 * (min (Δ ^ 2 / 128) (1 / 2)) ^ 2 / 38400))

end GwExponent.Algebra
