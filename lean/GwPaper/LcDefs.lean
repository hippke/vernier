-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic
import GwExponent.Algebra.XpDefs
import GwExponent.Algebra.XqDefs

/-!
# Part Lc: real pipelines as members of the formal classes — shared definitions (package `LcDefs`, no sorry)

Sources: paper Appendix C (search theorem `exponent_twelve`: positive quadratic tests activated by positive Boolean
combinations of earlier passes "covering pruning trees, shared work, early alarms and Vernier's survivor caps";
segment-power tests "which covers Hough number counts"; symmetric threshold tests "as in cross-correlation with signed
weights"), Sect. 3.3 (ladder family, FrequencyHough peakmaps, PyStoch cross term); Vernier `src/select/select.c`
(survivor caps, policy `declare`), `src/exec/exec.c` (declared clusters are reported as flagged candidates).

## 1. Staged searches (`StagedSearch`)
The paper's search model `GwExponent.Search` with the evaluation ORDER replaced by a stage function: the set `E x` of
evaluated gates, and every evaluated gate has a witness clause of evaluated passing gates of strictly smaller stage.
`LcStaged` shows that every staged search is a `Search` (evaluate stage by stage) with the same cost `#E x`.

## 2. The ladder (`Ladder d K V`)
Stages `k = 0, …, K`; template type `V` (finite); stage banks `bank k`; children `ch k p ⊆ bank (k+1)` of a stage-`k`
template; the stage statistic of `v` at stage `k` is the positive quadratic gate `gate k v` (score
`xᵀ A x - tr A ≥ b`, `A ⪰ 0`, `b ≥ 0`: coherent or semicoherent F-statistic-type sums of segment powers, normalised;
`LcGate` builds such gates from `A ⪰ 0, A ≠ 0` and a threshold `η ≥ tr A`); an optional early-alarm gate
`egate k v`; a tile map `tile : V → ℕ`; a cap `cap k : Option ℕ` per stage and a declaration rule
`decl k S st ⊆ S` (declared survivors, as a function of the survivor set `S` and the statistics `st`).
Run on data `x`:
* `lcSurv k E x`: evaluated templates `E` passing their stage-`k` gate; `lcDeclared k E x = decl k (lcSurv k E x) st`;
  the parents of stage `k + 1` are the undeclared survivors (Vernier: "declared members are not parents of the next
  stage"); stage `k + 1` evaluates the children of the parents (only if `k + 1 ≤ K` and not stopped).
* `lcAlarmAt k E x`: a declaration at stage `k`, or an early-alarm gate of an evaluated template passes, or
  (`k = K`) a final survivor exists. `stopEarly = true`: no stage is evaluated after the first alarm.
* `lcState k x = (evaluated set of stage k, alarm raised at a stage ≤ k)`; `lcEval`, `Ladder.alarm`.
The cap rule (`Ladder.CapRule`, a HYPOTHESIS of the theorems, not a field): a declaration at stage `k` happens only if
some tile holds more than `c` survivors, `cap k = some c`. Vernier's rule (declare every cluster with more than
`cap_per_cluster` members, clusters lying inside one tile; then declare further clusters while the tile has more than
`cap_per_tile` undeclared survivors) satisfies it with `c = min(cap_per_cluster, cap_per_tile)` (`LcVernierCap`).

## 3. The ladder as a positive-activation search
Gate indices `LcIdx K V = Fin (K+1) × V × Bool` (`false`: the stage gate, `true`: the early-alarm gate).
* `lcAnc k v`: the ancestor chains of `v` at stage `k`: sets `{(0, v₀), …, (k-1, v_{k-1})}` of stage gates with
  `v₀ ∈ bank 0`, `v_{j+1} ∈ ch j v_j`, `v ∈ ch (k-1) v_{k-1}` (for `k = 0`: the empty chain if `v ∈ bank 0`).
  Activation `lcAct (k, v, b)`: some ancestor chain passes (no clause for an absent early-alarm gate).
* `lcFull k v`: chains including `(k, v)`; `lcEFull k v`: chains plus the early-alarm gate `(k, v, true)`;
  `lcUnionChains k C`: unions of one full chain per member of `C`; `lcDeclCl k`: for `cap k = some c`, the unions of
  full chains of `c + 1` stage-`k` templates of one tile (the witness of an overflow).
* `lcAlarmEv`: final full chains ∪ early-alarm chains ∪ declaration witnesses (all stages).
* `lcEvalGates x`: the evaluated gates (stage gates of evaluated templates and their present early-alarm gates).

## 4. Work and counting
* `lcWork blk x = ∑_{k ≤ K} ∑_{blocks hit at stage k} #block`: shared evaluation counted as work — the stage-`k`
  statistics are computed in blocks `blk k v ∋ v` (one FFT / FDMT tree / zoom grid computes every template of its
  block at once, at cost at least one operation per template); a block is paid for once if any evaluated template
  lies in it.
* `Ladder.ParentsLE P`: every template has at most `P` parents in each stage; `Ladder.CapLE w`: all caps `≤ w`.
* `lcClauseBound K w N P = (2K+3)(N+1)^(w+1)(P+1)^((w+1)(K+1))`: bound on the number of clauses.

## 5. Segment-power and symmetric tests
* `lcRank1Sum u = ∑ᵣ uᵣ uᵣᵀ` (F-statistic-type forms: `xᵀ A x = ∑ᵣ ⟪uᵣ, x⟫²`).
* `XpGwAdaptedMult U T m`: like `XpGwAdapted`, but the sample segments `J q` of the pieces may overlap, every sample in
  at most `m` of them (several frequency bins of one time segment: peakmaps with local maxima, `m` = bins used).
* `lcPeakRegion cen lo hi η w k0`: the weighted FrequencyHough peakmap count region `k0 ≤ ∑_q w_q 1{peak in segment q}`,
  a peak being a power `≥ η_q` that is a local maximum (`≥` both neighbouring bins).
* `lcCrossStat I₁ I₂ W x = ∑_{i ∈ I₁} ∑_{j ∈ I₂} W i j xᵢ xⱼ` (cross-correlation of detector blocks `I₁`, `I₂`, signed
  weights) and its symmetric matrix `lcCrossMat`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwPaper.Lc

open GwExponent GwExponent.Algebra

/-! ### 1. Staged searches -/

/-- A positive-activation search described by its evaluated set and a stage function. -/
structure StagedSearch (d : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  bank : ι → Gate d
  act : ι → PosEvent ι
  alarmEv : PosEvent ι
  stage : ι → ℕ
  E : Sp d → Finset ι
  alarm : Sp d → Prop
  /-- Every evaluated gate has a witness clause of evaluated passing gates of strictly smaller stage. -/
  witness : ∀ x, ∀ i ∈ E x, ∃ c ∈ (act i).clauses, ∀ j ∈ c,
    (bank j).Pass 0 x ∧ j ∈ E x ∧ stage j < stage i
  /-- An alarm is witnessed by a clause of evaluated passing gates. -/
  alarm_witness : ∀ x, alarm x → ∃ c ∈ alarmEv.clauses, ∀ j ∈ c, (bank j).Pass 0 x ∧ j ∈ E x
  /-- Outside the alarm event every activated gate is evaluated. -/
  exhaustive : ∀ x, ¬ alarmEv.Holds bank 0 x → ∀ i, (act i).Holds bank 0 x → i ∈ E x

/-! ### 2. The ladder -/

/-- A Vernier-type ladder search with `K + 1` stages over the template type `V`. -/
structure Ladder (d K : ℕ) (V : Type) [Fintype V] [DecidableEq V] where
  /-- stage banks -/
  bank : ℕ → Finset V
  /-- children (stage `k + 1`) of a stage-`k` template -/
  ch : ℕ → V → Finset V
  /-- the stage-`k` test of template `v` (positive quadratic, threshold at or above the noise mean) -/
  gate : ℕ → V → Gate d
  /-- optional early-alarm test of template `v` at stage `k` -/
  egate : ℕ → V → Option (Gate d)
  /-- tile of a template (selection and caps act per tile) -/
  tile : V → ℕ
  /-- survivor cap of stage `k` (`none`: no cap) -/
  cap : ℕ → Option ℕ
  /-- declaration rule: declared survivors as a function of the survivor set and the statistics -/
  decl : ℕ → Finset V → (V → ℝ) → Finset V
  /-- stop after the first alarm -/
  stopEarly : Bool

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

/-- The cap rule and the bank structure: children lie in the next bank, declared templates are survivors, and a
declaration happens only if some tile holds more than `c` survivors where `cap k = some c`. -/
def CapRule : Prop :=
  (∀ k v, L.ch k v ⊆ L.bank (k + 1)) ∧
  (∀ k S st, L.decl k S st ⊆ S) ∧
  (∀ k S st, (L.decl k S st).Nonempty →
    ∃ c, L.cap k = some c ∧ ∃ t, c < (S.filter (fun v => L.tile v = t)).card)

/-- Every template has at most `P` parents at each stage. -/
def ParentsLE (P : ℕ) : Prop := ∀ k v, ((L.bank k).filter (fun p => v ∈ L.ch k p)).card ≤ P

/-- All caps are at most `w`. -/
def CapLE (w : ℕ) : Prop := ∀ k c, L.cap k = some c → c ≤ w

open Classical in
/-- Evaluated templates of `E` passing their stage-`k` gate. -/
noncomputable def lcSurv (k : ℕ) (E : Finset V) (x : Sp d) : Finset V :=
  E.filter (fun v => (L.gate k v).Pass 0 x)

/-- Declared survivors at stage `k`. -/
noncomputable def lcDeclared (k : ℕ) (E : Finset V) (x : Sp d) : Finset V :=
  L.decl k (L.lcSurv k E x) (fun v => (L.gate k v).score x)

/-- An alarm is raised at stage `k` (evaluated set `E`). -/
def lcAlarmAt (k : ℕ) (E : Finset V) (x : Sp d) : Prop :=
  (L.lcDeclared k E x).Nonempty ∨
  (∃ v ∈ E, ∃ g, L.egate k v = some g ∧ g.Pass 0 x) ∨
  (k = K ∧ (L.lcSurv k E x).Nonempty)

open Classical in
/-- The state after stage `k`: the stage-`k` evaluated set and whether an alarm was raised at a stage `≤ k`. -/
noncomputable def lcState : ℕ → Sp d → Finset V × Prop
  | 0, x => (L.bank 0, L.lcAlarmAt 0 (L.bank 0) x)
  | k + 1, x =>
    let E := (lcState k x).1
    let E' : Finset V :=
      if k + 1 ≤ K ∧ ¬ (L.stopEarly = true ∧ (lcState k x).2) then
        (L.lcSurv k E x \ L.lcDeclared k E x).biUnion (L.ch k)
      else ∅
    (E', (lcState k x).2 ∨ L.lcAlarmAt (k + 1) E' x)

/-- The templates evaluated at stage `k`. -/
noncomputable def lcEval (k : ℕ) (x : Sp d) : Finset V := (L.lcState k x).1

/-- The ladder raises an alarm. -/
def alarm (x : Sp d) : Prop := (L.lcState K x).2

end Ladder

/-! ### 3. The ladder as a positive-activation search -/

/-- Gate indices: stage, template, early-alarm flag. -/
abbrev LcIdx (K : ℕ) (V : Type) := Fin (K + 1) × V × Bool

/-- The stage index `min k K` as an element of `Fin (K + 1)`. -/
def lcFin (K k : ℕ) : Fin (K + 1) := ⟨min k K, by omega⟩

/-- The gate index of template `v` at stage `k` (`b = true`: its early-alarm gate). -/
def lcGi {K : ℕ} {V : Type} (k : ℕ) (v : V) (b : Bool) : LcIdx K V := (lcFin K k, v, b)

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

/-- The gate bank of the ladder search (an absent early-alarm gate is replaced by the stage gate; it is never
activated). -/
def lcBank (i : LcIdx K V) : Gate d :=
  if i.2.2 then (L.egate i.1 i.2.1).getD (L.gate i.1 i.2.1) else L.gate i.1 i.2.1

open Classical in
/-- Ancestor chains of `v` at stage `k`. -/
noncomputable def lcAnc : ℕ → V → Finset (Finset (LcIdx K V))
  | 0, v => if v ∈ L.bank 0 then {∅} else ∅
  | k + 1, v => ((L.bank k).filter (fun p => v ∈ L.ch k p)).biUnion
      (fun p => (lcAnc k p).image (insert (lcGi k p false)))

open Classical in
/-- Activation event of a gate: some ancestor chain passes (an absent early-alarm gate has no clause). -/
noncomputable def lcAct (i : LcIdx K V) : PosEvent (LcIdx K V) :=
  ⟨if i.2.2 = true ∧ L.egate i.1 i.2.1 = none then ∅ else L.lcAnc i.1 i.2.1⟩

open Classical in
/-- Full chains of `v` at stage `k` (ancestors and the stage gate of `v`). -/
noncomputable def lcFull (k : ℕ) (v : V) : Finset (Finset (LcIdx K V)) :=
  (L.lcAnc k v).image (insert (lcGi k v false))

open Classical in
/-- Early-alarm chains of `v` at stage `k` (ancestors and the early-alarm gate of `v`). -/
noncomputable def lcEFull (k : ℕ) (v : V) : Finset (Finset (LcIdx K V)) :=
  if (L.egate k v).isSome then (L.lcAnc k v).image (insert (lcGi k v true)) else ∅

open Classical in
/-- Unions of one full chain per member of `C`. -/
noncomputable def lcUnionChains (k : ℕ) (C : Finset V) : Finset (Finset (LcIdx K V)) :=
  C.toList.foldr (fun v acc => Finset.image₂ (· ∪ ·) (L.lcFull k v) acc) {∅}

open Classical in
/-- Overflow witnesses at stage `k`: unions of full chains of `c + 1` stage-`k` templates of one tile. -/
noncomputable def lcDeclCl (k : ℕ) : Finset (Finset (LcIdx K V)) :=
  match L.cap k with
  | none => ∅
  | some c => (((L.bank k).powersetCard (c + 1)).filter (fun C => (C.image L.tile).card ≤ 1)).biUnion
      (L.lcUnionChains k)

open Classical in
/-- The alarm event: a final full chain, an early-alarm chain, or an overflow witness passes. -/
noncomputable def lcAlarmEv : PosEvent (LcIdx K V) :=
  ⟨(L.bank K).biUnion (L.lcFull K) ∪
    (Finset.range (K + 1)).biUnion (fun k => (L.bank k).biUnion (L.lcEFull k)) ∪
    (Finset.range (K + 1)).biUnion L.lcDeclCl⟩

/-- The set where the alarm event holds (null false-alarm budget of the search theorem). -/
def lcAlarmEvSet : Set (Sp d) := {x | L.lcAlarmEv.Holds L.lcBank 0 x}

open Classical in
/-- The evaluated gates: stage gates of evaluated templates and their present early-alarm gates. -/
noncomputable def lcEvalGates (x : Sp d) : Finset (LcIdx K V) :=
  Finset.univ.filter (fun i => i.2.1 ∈ L.lcEval i.1 x ∧ (i.2.2 = true → (L.egate i.1 i.2.1).isSome))

/-! ### 4. Work and counting -/

open Classical in
/-- Shared work: at every stage, each computed block (`blk k v ∋ v`: the grid of one FFT / FDMT tree containing
`v`) is paid for once, at one unit per template of the block. -/
noncomputable def lcWork (blk : ℕ → V → Finset V) (x : Sp d) : ℕ :=
  ∑ k ∈ Finset.range (K + 1), ∑ B ∈ (L.lcEval k x).image (blk k), B.card

end Ladder

/-- Bound on the number of activation and alarm clauses. -/
def lcClauseBound (K w N P : ℕ) : ℕ := (2 * K + 3) * (N + 1) ^ (w + 1) * (P + 1) ^ ((w + 1) * (K + 1))

/-! ### 5. Segment-power and symmetric tests -/

/-- `∑ᵣ uᵣ uᵣᵀ`: the matrix of the F-statistic-type form `x ↦ ∑ᵣ ⟪uᵣ, x⟫²`. -/
def lcRank1Sum {d m : ℕ} (u : Fin m → Sp d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ r, u r i * u r j

/-- GW adaptation with multiplicity `m`: every segment piece `V q` consists of images under `U` of complex sample
vectors supported in `J q`, and every sample lies in at most `m` of the `J q`. -/
def XpGwAdaptedMult {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (T : XpSegTest d) (m : ℕ) : Prop :=
  ∃ J : Fin T.Q → Finset (Fin n), (∀ j, (Finset.univ.filter (fun q => j ∈ J q)).card ≤ m) ∧
    ∀ q, ∀ v ∈ T.V q, ∃ z : Fin n → ℂ, v = U z ∧ ∀ j ∉ J q, z j = 0

open Classical in
/-- Weighted peakmap number-count region: `k0 ≤ ∑_q w_q 1{r(cen q) ≥ η_q, r(cen q) ≥ r(lo q), r(cen q) ≥ r(hi q)}`. -/
noncomputable def lcPeakRegion {Q N : ℕ} (cen lo hi : Fin N → Fin Q) (η w : Fin N → ℝ) (k0 : ℝ) :
    Set (Fin Q → ℝ) :=
  {r | k0 ≤ ∑ q, w q * (if η q ≤ r (cen q) ∧ r (lo q) ≤ r (cen q) ∧ r (hi q) ≤ r (cen q) then 1 else 0)}

/-- Cross-correlation statistic of the detector blocks `I₁`, `I₂` with signed weights `W`. -/
def lcCrossStat {d : ℕ} (I₁ I₂ : Finset (Fin d)) (W : Fin d → Fin d → ℝ) (x : Sp d) : ℝ :=
  ∑ i ∈ I₁, ∑ j ∈ I₂, W i j * x i * x j

open Classical in
/-- The symmetric matrix of the cross-correlation form. -/
noncomputable def lcCrossMat {d : ℕ} (I₁ I₂ : Finset (Fin d)) (W : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ((if i ∈ I₁ ∧ j ∈ I₂ then W i j else 0) + (if j ∈ I₁ ∧ i ∈ I₂ then W j i else 0)) / 2

/-! ### 6. Vernier's declaration rule and the chain events -/

open Classical in
/-- The cluster of `v` in the survivor set `S`: the templates reachable from `v` by steps between adjacent members
of `S` (Vernier: connected component of "Chebyshev distance `≤` radius" among the survivors of a tile). -/
noncomputable def lcCluster {V : Type} [DecidableEq V] (adj : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) v w)

/-- Minimum of two optional caps (`none` = no cap). -/
def lcOptMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

open Classical in
/-- Vernier's declaration rule (`select.c`, policy `declare`): every survivor whose cluster (inside its tile) has more
than `capC` members is declared; then, if some tile still holds more than `capT` undeclared survivors, a further set
`pick` of undeclared survivors is declared (Vernier: whole clusters, largest first, until the tile is within its
cap; any choice is allowed here). -/
noncomputable def lcVernierDecl {V : Type} [DecidableEq V] (adj : V → V → Prop) (tile : V → ℕ)
    (capC capT : Option ℕ) (pick : Finset V → Finset V) (S : Finset V) : Finset V :=
  let D1 := S.filter (fun v => ∃ c, capC = some c ∧
    c < (lcCluster adj (S.filter (fun w => tile w = tile v)) v).card)
  D1 ∪ (if ∃ c, capT = some c ∧ ∃ t, c < ((S \ D1).filter (fun w => tile w = t)).card
    then pick (S \ D1) ∩ (S \ D1) else ∅)

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

/-- The event that some full chain of `v` at stage `k` passes. -/
def lcChainSet (k : ℕ) (v : V) : Set (Sp d) :=
  {x | ∃ cl ∈ L.lcFull k v, ∀ i ∈ cl, (L.lcBank i).Pass 0 x}

end Ladder

end GwPaper.Lc
