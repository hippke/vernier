-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Defs

/-!
# Group Ph: physical-limit statements of the GW paper -- shared definitions

Paper, Appendix C:
* "the Theorem S2 data-access bound grows only as D^2.1";
* "clock rates, the quantum speed limit (Margolus-Levitin 1998) and Landauer dissipation (Landauer 1961) only shift
  bounds in time, and light-travel constraints steepen the data-access floor to at most D^2.8";
* "unbounded spatial parallelism would relax the exponent toward D^3.5".
Source notes: the physical-limits notes (sect. 2.1-2.4, Table 3).

## Machine model (all physical assumptions are visible structure fields or hypotheses)
* Space is `ℝ³` (`P3 = ℝ × ℝ × ℝ`) with the Euclidean distance `dist3`.
* Bounded storage density / bounded processor size: the stored values (or processors, or circuit nodes) sit at
  points that are pairwise at least `a > 0` apart (`Separated a`), i.e. each occupies its own ball of radius `a/2`.
* Signals travel at speed at most `c > 0`: an event at point `y` and time `s` can influence an event at point `x` and
  time `t` only if `dist3 y x ≤ c * (t - s)`.
* The counting tool is the cubic lattice `Z3 = ℤ × ℤ × ℤ` with the sup distance `supDistZ`, and the cell map
  `cell b p` (lattice cell of side `b` containing `p`); with `b = a/2` distinct separated points get distinct cells.

No definition below contains a conclusion: the structures `ParRead`, `SerRead`, `ReuseRun` and the predicate
`ValidSched` only record positions, times and the light-speed / sequentiality constraints of the model.
-/

noncomputable section

open scoped BigOperators

namespace GwPaper.Ph

/-! ### Geometry -/

/-- Points of physical space. -/
abbrev P3 := ℝ × ℝ × ℝ

/-- Euclidean distance in `ℝ³`. -/
def dist3 (p q : P3) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- The origin of `ℝ³`. -/
def origin3 : P3 := (0, 0, 0)

/-- Bounded density: the points `y i` are pairwise at Euclidean distance at least `a`. -/
def Separated (a : ℝ) {ι : Type*} (y : ι → P3) : Prop :=
  ∀ i j, i ≠ j → a ≤ dist3 (y i) (y j)

/-- Integer lattice points. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Sup (Chebyshev) distance of two lattice points. -/
def supDistZ (u v : Z3) : ℕ :=
  max (max (u.1 - v.1).natAbs (u.2.1 - v.2.1).natAbs) (u.2.2 - v.2.2).natAbs

/-- Lattice cell of side `b` containing the point `p`. -/
def cell (b : ℝ) (p : P3) : Z3 :=
  (⌊p.1 / b⌋, ⌊p.2.1 / b⌋, ⌊p.2.2 / b⌋)

/-- The lattice point `u` scaled by the spacing `a`, as a point of space. -/
def embedZ (a : ℝ) (u : Z3) : P3 :=
  (a * u.1, a * u.2.1, a * u.2.2)

/-- Mixed-radix enumeration of the cube `{0,…,s-1}³`: index `i` goes to `(i mod s, (i / s) mod s, i / s²)`. -/
def cubePt (s i : ℕ) : Z3 :=
  (((i % s : ℕ) : ℤ), (((i / s) % s : ℕ) : ℤ), ((i / (s * s) : ℕ) : ℤ))

/-- The side of the smallest cube of lattice points holding `S` points: least `s` with `S ≤ s³`. -/
def cubeSide (S : ℕ) : ℕ :=
  Nat.find (⟨S, Nat.le_self_pow (by norm_num) S⟩ : ∃ s : ℕ, S ≤ s ^ 3)

/-! ### Physical constants -/

/-- Constants of the machine model: minimal separation `a` of stored values, processors or circuit nodes
(bounded density), and the signal speed limit `c`. -/
structure Phys where
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c

/-! ### Data access with light-travel constraints -/

/-- Parallel data access. `M` data values that the decision depends on are stored at separated points `site i`;
the computation starts at time `0` (no value is known anywhere before), and the decision is produced at point `out`
at time `T`. Light-speed causality: since the decision depends on value `i`, a signal from `site i` (sent at a time
`≥ 0`) reaches `out` by time `T`, i.e. `dist3 (site i) out ≤ c * T`. Unbounded parallelism is allowed. -/
structure ParRead (P : Phys) (M : ℕ) where
  site : Fin M → P3
  sep : Separated P.a site
  out : P3
  T : ℝ
  hT : 0 ≤ T
  causal : ∀ i, dist3 (site i) out ≤ P.c * T

/-- Serial (unpipelined, pointer-chasing) data access. A processor at `proc` reads `M` distinct stored values, listed
in the order of reading, stored at separated points `site i`. Read `i` is a request-reply round trip: issued at time
`issue i ≥ 0`, its reply arrives at `reply i ≥ issue i + 2 * dist3 (site i) proc / c` (light-speed round trip). Read `j`
is issued only after the reply of every earlier read `i < j` arrived (its address depends on the earlier values). All
replies arrive by time `T ≥ 0`. -/
structure SerRead (P : Phys) (M : ℕ) where
  site : Fin M → P3
  sep : Separated P.a site
  proc : P3
  issue : Fin M → ℝ
  reply : Fin M → ℝ
  T : ℝ
  hT : 0 ≤ T
  h0 : ∀ i, 0 ≤ issue i
  roundtrip : ∀ i, issue i + 2 * dist3 (site i) proc / P.c ≤ reply i
  sequential : ∀ i j, i < j → reply i ≤ issue j
  done : ∀ i, reply i ≤ T

/-- Cost of a sequential trace on a machine with stored values at `site` and the processor at the origin: every step
costs the gate delay `τ`, and a step that reads value `i` (`acc k = some i`) costs in addition the light-speed round
trip `2 * dist3 (site i) origin3 / c`. -/
def traceCost (P : Phys) (τ : ℝ) {S W : ℕ} (site : Fin S → P3) (acc : Fin W → Option (Fin S)) : ℝ :=
  ∑ k, (τ + (acc k).elim 0 (fun i => 2 * dist3 (site i) origin3 / P.c))

/-! ### Circuits with unbounded spatial parallelism -/

/-- A finite directed acyclic graph (a circuit) on nodes `Fin W`; `pred v` are the inputs of node `v`. -/
structure Dag (W : ℕ) where
  pred : Fin W → Finset (Fin W)
  acyclic : ∀ v, ∀ u ∈ pred v, u < v

/-- Edge relation of a circuit: `u` is an input of `v`. -/
def Dag.Edge {W : ℕ} (G : Dag W) (u v : Fin W) : Prop := u ∈ G.pred v

/-- Physically valid schedule of a circuit with one site per node: node `v` sits at `pos v` and finishes at time
`tf v`; every node takes at least the gate delay `τ` after the computation starts at time `0`, and a node starts only
after the signal of each of its inputs `u` has arrived (`tf u + dist3 (pos u) (pos v) / c`). -/
def ValidSched (P : Phys) (τ : ℝ) {W : ℕ} (G : Dag W) (pos : Fin W → P3) (tf : Fin W → ℝ) : Prop :=
  (∀ v, τ ≤ tf v) ∧ ∀ v, ∀ u ∈ G.pred v, tf u + dist3 (pos u) (pos v) / P.c + τ ≤ tf v

/-- Parallel run with processor reuse. `W` elementary operations are executed on `N` processors of bounded size
(separated sites `proc`); operation `k` runs on processor `pr k` at time `tm k ∈ [0, T]`; one processor executes two
operations at least `τ > 0` apart (bounded speed of a bounded-size processor); every operation influences the result
produced at `out` at time `T`, so light-speed causality gives `dist3 (proc (pr k)) out ≤ c * (T - tm k)`. -/
structure ReuseRun (P : Phys) (W N : ℕ) where
  proc : Fin N → P3
  sep : Separated P.a proc
  pr : Fin W → Fin N
  tm : Fin W → ℝ
  τ : ℝ
  hτ : 0 < τ
  out : P3
  T : ℝ
  hT : 0 ≤ T
  htm : ∀ k, 0 ≤ tm k ∧ tm k ≤ T
  gap : ∀ k l, k ≠ l → pr k = pr l → τ ≤ |tm k - tm l|
  cone : ∀ k, dist3 (proc (pr k)) out ≤ P.c * (T - tm k)

/-! ### Rate limits -/

/-- A fixed-resource machine (all physics as visible fields). In a run of duration `T` it executes `W` elementary
operations, each of which erases at least `β ≥ 0` bits irreversibly (`β = 0` for reversible logic).
* clock: at most `rate` operations per unit time (`rate` = lanes x clock frequency);
* Margolus-Levitin (1998): every operation is a transition to an orthogonal state, which takes at least `h / (4E)`
  for a system of mean energy `E > 0` above its ground state (`h` the Planck constant);
* Landauer (1961): each erased bit dissipates at least `kB * Θ * log 2` at bath temperature `Θ`, and the machine
  dissipates at most the power `Pw > 0`. -/
structure RateMachine where
  W : ℝ
  T : ℝ
  rate : ℝ
  hrate : 0 < rate
  clock : W ≤ rate * T
  h : ℝ
  E : ℝ
  hE : 0 < E
  ml : W * (h / (4 * E)) ≤ T
  β : ℝ
  hβ : 0 ≤ β
  kB : ℝ
  Θ : ℝ
  Pw : ℝ
  hPw : 0 < Pw
  landauer : W * β * (kB * Θ * Real.log 2) ≤ Pw * T

/-! ### Local power-law exponent -/

/-- Local (secant) exponent of `f` between `D₁` and `D₂` on log-log axes: `f(D₂)/f(D₁) = (D₂/D₁)^localExp`. -/
def localExp (f : ℝ → ℝ) (D₁ D₂ : ℝ) : ℝ :=
  (Real.log (f D₂) - Real.log (f D₁)) / (Real.log D₂ - Real.log D₁)

end GwPaper.Ph
