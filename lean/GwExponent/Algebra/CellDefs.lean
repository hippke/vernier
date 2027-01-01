-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeDefs
import GwExponent.Algebra.RereadDefs

/-!
# Part Cell: shared definitions (design notes `CELL.md`)

Source: `CELL.md` sect. 1 (setting), 3 (posterior of a row event), 4 (rectangle re-cut),
5 (dropping lemma), 6 (assembly, two passes in two orders). Everything is finite; all analytic inputs are explicit
hypotheses of the theorems, never part of a definition.

Sign model of `GwExponent.Streaming`: inputs `x : ι → Bool`, laws `prodLaw μ`, `nullLaw`, `expect`, `tLaw`, `condE0`,
`RectTranscript`. Rows `B_b`, columns `C_c` (block map `col : ι → κ`), cells `D_bc = B_b ∩ C_c`.

* `CellDep S f`: `f` reads only the coordinates in `S`.
* `cellSet B col c = B ∩ C_c` (cell `c` of the row block `B`).
* **Cell-rectangle partition** of the row block `B` (`CellPartition B col I`): a map `I` (atom label) that reads only `B`
  and whose fibres are products over the cells, i.e. closed under exchanging one column's bits (`RectTranscript col I`;
  since `I` reads only `B`, exchanging column `c` exchanges cell `D_c`). Grid partitions of cell statistics are a special case.
* `cellCond I g a i = P₀(g = a | I = i)` (zero on atoms of null mass, i.e. on unrealised labels).
* `cellResid g s a = 1[g = a] - s a` for arbitrary weights `s`, and the notes' **remainder**
  `cellRem I g a = 1[g = a] - P₀(g = a | I)`.
* **Injective norm over the cells** (CELL sect. 1): `InjLe B col r ρ` is the notes' definition
  `sup { |E₀[r ∏_c f_c]| : f_c reads only D_c, E₀ f_c² ≤ 1 } ≤ ρ`; `InjBound B col r ρ` is the homogeneous form
  `|E₀[r ∏_c f_c]| ≤ ρ ∏_c ‖f_c‖₂` used by the theorems (equivalent for `ρ ≥ 0`, package `CellInj`).
* `lawAug`, `lawRes`: transcript laws on `Ι × α × Lf` of the experiment `(I, g1, leaf_{g1})` and of the **resampled**
  experiment `(I, a, leaf_a)` with `a` drawn with weights `s a x`. For `s a x = cellCond I g a (I x)` this is the
  public-coin resample of Thm 5.1 (`a ~ P₀(g1 | I)` independently of `x` given `I`); its realisation by explicit coins is
  package `CellResample`.
* Two-layer protocols (`TwoLayer`, CELL sect. 6): rows speak once each in order (message from the board of earlier
  messages and the row's bits), then a column protocol, given as a leaf map `leaf σ` that is a rectangle transcript
  over the columns for every board `σ`, and a decision `g (board) (leaf)`.
  Hybrids with coin tables (`hybStage`, `hybForce`, `hybKer`, `hybW`, `coinW`) are the proof device of Thm 6.1.
* Two-pass machines (`TwoPass`): pass 1 over chunk lists `chunks 0, …, chunks (K-1)`, pass 2 over `order₂`, with
  possibly different transition functions; any two orders.
* Entropies (CELL sect. 3, 4): `nullEnt H` (null entropy of a transcript, nats), `margEnt p col S` (entropy of the
  marginal of `p` on the cells in `S`), `pairMI`, `totCorr`, `unifOn`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Cells, cell-rectangle partitions, remainders -/

/-- `f` reads only the coordinates in `S`. -/
def CellDep {β : Type*} (S : Finset ι) (f : (ι → Bool) → β) : Prop :=
  ∀ x y : ι → Bool, (∀ j ∈ S, x j = y j) → f x = f y

/-- Cell `c` of the row block `B`: `D_c = B ∩ C_c`. -/
def cellSet (B : Finset ι) (col : ι → κ) (c : κ) : Finset ι := B.filter (fun j => col j = c)

/-- Cell-rectangle partition of the row block `B`: atoms are the fibres of `I`; `I` reads only `B` and its fibres are
products over the cells (closed under exchanging the bits of one column). -/
def CellPartition {Ι : Type*} (B : Finset ι) (col : ι → κ) (I : (ι → Bool) → Ι) : Prop :=
  CellDep B I ∧ RectTranscript col I

/-- Null conditional probability `P₀(g = a | I = i)` (zero if `P₀(I = i) = 0`). -/
noncomputable def cellCond {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (a : α) (i : Ι) : ℝ :=
  condE0 I (fun x => if g x = a then 1 else 0) i

/-- Residual `1[g = a] - s a` for arbitrary weights `s`. -/
noncomputable def cellResid {α : Type*} [DecidableEq α] (g : (ι → Bool) → α) (s : α → (ι → Bool) → ℝ)
    (a : α) (x : ι → Bool) : ℝ :=
  (if g x = a then 1 else 0) - s a x

/-- The notes' remainder `r_a = 1[g = a] - P₀(g = a | I)`. -/
noncomputable def cellRem {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (a : α) (x : ι → Bool) : ℝ :=
  (if g x = a then 1 else 0) - cellCond I g a (I x)

/-- Null `L²` norm `(E₀ f²)^{1/2}`. -/
noncomputable def l2Null (f : (ι → Bool) → ℝ) : ℝ := Real.sqrt (expect nullLaw (fun x => f x ^ 2))

/-- The notes' injective norm bound `‖r‖_inj ≤ ρ` over the cells of `B`: for all cell-local test functions with
`E₀ f_c² ≤ 1`, `|E₀[r ∏_c f_c]| ≤ ρ`. -/
def InjLe (B : Finset ι) (col : ι → κ) (r : (ι → Bool) → ℝ) (ρ : ℝ) : Prop :=
  ∀ f : κ → (ι → Bool) → ℝ, (∀ c, CellDep (cellSet B col c) (f c)) →
    (∀ c, expect nullLaw (fun x => f c x ^ 2) ≤ 1) →
      |expect nullLaw (fun x => r x * ∏ c, f c x)| ≤ ρ

/-- Homogeneous form of the injective norm bound: `|E₀[r ∏_c f_c]| ≤ ρ ∏_c ‖f_c‖₂` for cell-local `f_c`. -/
def InjBound (B : Finset ι) (col : ι → κ) (r : (ι → Bool) → ℝ) (ρ : ℝ) : Prop :=
  ∀ f : κ → (ι → Bool) → ℝ, (∀ c, CellDep (cellSet B col c) (f c)) →
    |expect nullLaw (fun x => r x * ∏ c, f c x)| ≤ ρ * ∏ c, l2Null (f c)

/-- Means restricted to `S` (zero elsewhere). -/
def restrictMean (μ : ι → ℝ) (S : Finset ι) (j : ι) : ℝ := if j ∈ S then μ j else 0

/-- Conditioning on the bits outside `B`: the input with the bits outside `B` taken from `z`. -/
def condIn (B : Finset ι) (z x : ι → Bool) : ι → Bool := OMachine.merge (univ \ B) z x

/-! ### The dropping experiment (Thm 5.1) -/

/-- Law of the augmented transcript `(I, g1, leaf_{g1})` under `P`. -/
noncomputable def lawAug {α Ι Lf : Type*} [DecidableEq α] [DecidableEq Ι] [DecidableEq Lf]
    (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (leaf : α → (ι → Bool) → Lf)
    (t : Ι × α × Lf) : ℝ :=
  ∑ x, P x * (if I x = t.1 ∧ g x = t.2.1 ∧ leaf t.2.1 x = t.2.2 then 1 else 0)

/-- Law of the resampled transcript `(I, a, leaf_a)`, `a` drawn with weights `s a x`. -/
noncomputable def lawRes {α Ι Lf : Type*} [DecidableEq Ι] [DecidableEq Lf]
    (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (s : α → (ι → Bool) → ℝ) (leaf : α → (ι → Bool) → Lf)
    (t : Ι × α × Lf) : ℝ :=
  ∑ x, P x * (if I x = t.1 ∧ leaf t.2.1 x = t.2.2 then s t.2.1 x else 0)

/-! ### Two-layer protocols (Thm 4.2, Thm 6.1) -/

/-- A two-layer protocol: `K` rows speak once each in order (row `b` sends `msg b σ x ∈ α` from the board `σ` of earlier
messages and its own bits), then a column protocol whose leaf is `leaf σ x` for the final board `σ`. -/
structure TwoLayer (ι κ α Lf : Type*) (K : ℕ) where
  row : ι → Option (Fin K)
  col : ι → κ
  msg : Fin K → (Fin K → Option α) → (ι → Bool) → α
  leaf : (Fin K → Option α) → (ι → Bool) → Lf

namespace TwoLayer

variable {α Lf : Type*} {K : ℕ} (T : TwoLayer ι κ α Lf K)

/-- Coordinates of row `b`. -/
def rowSet (b : Fin K) : Finset ι := univ.filter (fun j => T.row j = some b)

/-- Well-formedness: row messages read only their row; every column leaf map is a rectangle transcript. -/
def WF : Prop :=
  (∀ b σ, CellDep (T.rowSet b) (T.msg b σ)) ∧ (∀ σ, RectTranscript T.col (T.leaf σ))

/-- The board after the first `n` rows (entries `≥ n` are `none`). -/
def stage (x : ι → Bool) : ℕ → (Fin K → Option α)
  | 0 => fun _ => none
  | n + 1 =>
      if h : n < K then Function.update (stage x n) ⟨n, h⟩ (some (T.msg ⟨n, h⟩ (stage x n) x))
      else stage x n

/-- Final board. -/
def board (x : ι → Bool) : Fin K → Option α := T.stage x K

/-- Acceptance probability `g(board, leaf)` of the protocol with decision `g`. -/
def acc (g : (Fin K → Option α) → Lf → ℝ) (x : ι → Bool) : ℝ := g (T.board x) (T.leaf (T.board x) x)

/-- Atoms of the original run for partitions `part b σ`. -/
def atoms {Ι : Type*} (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (x : ι → Bool) : Fin K → Ι :=
  fun b => part b (T.stage x b) x

/-- Re-cut transcript of Thm 4.2: the atoms of all rows and the column leaf. -/
def recutTr {Ι : Type*} (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (x : ι → Bool) :
    (Fin K → Ι) × Lf :=
  (T.atoms part x, T.leaf (T.board x) x)

/-- Hybrid board with coin tables `u`: rows `< j` send the coin value `u b σ (atom)`, rows `≥ j` their message. -/
def hybStage {Ι : Type*} (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (j : ℕ)
    (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) : ℕ → (Fin K → Option α)
  | 0 => fun _ => none
  | n + 1 =>
      if h : n < K then
        Function.update (hybStage part j u x n) ⟨n, h⟩
          (some (if n < j then u ⟨n, h⟩ (hybStage part j u x n) (part ⟨n, h⟩ (hybStage part j u x n) x)
            else T.msg ⟨n, h⟩ (hybStage part j u x n) x))
      else hybStage part j u x n

/-- Hybrid board with row `j` forced to send `a`: rows `< j` coins, row `j` the value `a`, rows `> j` messages. -/
def hybForce {Ι : Type*} (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (j : ℕ) (a : α)
    (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) : ℕ → (Fin K → Option α)
  | 0 => fun _ => none
  | n + 1 =>
      if h : n < K then
        Function.update (hybForce part j a u x n) ⟨n, h⟩
          (some (if n < j then u ⟨n, h⟩ (hybForce part j a u x n) (part ⟨n, h⟩ (hybForce part j a u x n) x)
            else if n = j then a else T.msg ⟨n, h⟩ (hybForce part j a u x n) x))
      else hybForce part j a u x n

/-- Acceptance of hybrid `j` with coin tables `u`. -/
def hybAcc {Ι : Type*} (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (g : (Fin K → Option α) → Lf → ℝ)
    (j : ℕ) (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) : ℝ :=
  g (T.hybStage part j u x K) (T.leaf (T.hybStage part j u x K) x)

/-- Resampling kernel of row `b` at board `σ`: `P₀(msg = a | atom = i)` on realised atoms, a point mass at the
message of the all-`false` input on unrealised atoms (so that it is a probability vector everywhere). -/
noncomputable def hybKer [DecidableEq α] {Ι : Type*} [DecidableEq Ι]
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (b : Fin K) (σ : Fin K → Option α) (a : α) (i : Ι) : ℝ :=
  open Classical in
  if ∃ x, part b σ x = i then cellCond (part b σ) (T.msg b σ) a i
  else if a = T.msg b σ (fun _ => false) then 1 else 0

/-- Weight of a coin table of row `b`: independent draws from `hybKer` for every board and atom. -/
noncomputable def hybW [Fintype α] [DecidableEq α] {Ι : Type*} [Fintype Ι] [DecidableEq Ι]
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (b : Fin K) (t : (Fin K → Option α) → Ι → α) : ℝ :=
  ∏ σ, ∏ i, T.hybKer part b σ (t σ i) i

/-- Weight of a full coin assignment (independent rows). -/
noncomputable def coinW [Fintype α] [DecidableEq α] {Ι : Type*} [Fintype Ι] [DecidableEq Ι]
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (u : Fin K → (Fin K → Option α) → Ι → α) : ℝ :=
  ∏ b, T.hybW part b (u b)

end TwoLayer

/-! ### Two-pass machines in two arbitrary orders (Cor 6.2) -/

/-- A two-pass machine: pass 1 reads the chunk lists `chunks 0, …, chunks (K-1)` with `step₁`, pass 2 reads `order₂`
with `step₂`, then accepts or not. -/
structure TwoPass (ι St : Type*) (K : ℕ) where
  init : St
  step₁ : St → ι → Bool → St
  step₂ : St → ι → Bool → St
  accept : St → Bool
  chunks : Fin K → List ι
  order₂ : List ι

namespace TwoPass

variable {St : Type*} {K : ℕ} (M : TwoPass ι St K)

/-- The chunk map of pass 1: state after chunk `b` from state `σ`. -/
def chunkMap (b : Fin K) (σ : St) (x : ι → Bool) : St :=
  (M.chunks b).foldl (fun s j => M.step₁ s j (x j)) σ

/-- State after pass 1. -/
def pass1 (x : ι → Bool) : St := (List.finRange K).foldl (fun s b => M.chunkMap b s x) M.init

/-- State after pass 2. -/
def run (x : ι → Bool) : St := M.order₂.foldl (fun s j => M.step₂ s j (x j)) (M.pass1 x)

/-- Acceptance indicator. -/
def acc (x : ι → Bool) : ℝ := if M.accept (M.run x) then 1 else 0

/-- The previous state of row `b` read off a board (the initial state for `b = 0`). -/
def prevSt (σ : Fin K → Option St) (b : Fin K) : St :=
  if h : b.val = 0 then M.init else (σ ⟨b.val - 1, by omega⟩).getD M.init

end TwoPass

/-! ### Entropies (Thm 4.2 entropy form; Facts 3.1, 3.2) -/

/-- Null entropy `H₀(H) = ∑_t -P₀(H = t) log P₀(H = t)` of a transcript (nats). -/
noncomputable def nullEnt {T : Type*} [Fintype T] [DecidableEq T] (H : (ι → Bool) → T) : ℝ :=
  ∑ t, Real.negMulLog (tLaw nullLaw H t)

/-- Restriction of an input to the cells in `S` (other bits set to `false`). -/
def restrictTo (col : ι → κ) (S : Finset κ) (x : ι → Bool) : ι → Bool := fun j => if col j ∈ S then x j else false

/-- Entropy of the marginal of `p` on the cells in `S` (nats). -/
noncomputable def margEnt (p : (ι → Bool) → ℝ) (col : ι → κ) (S : Finset κ) : ℝ :=
  ∑ y, Real.negMulLog (tLaw p (restrictTo col S) y)

/-- Mutual information `I(X_c; X_{c'})` of two cells. -/
noncomputable def pairMI (p : (ι → Bool) → ℝ) (col : ι → κ) (c c' : κ) : ℝ :=
  margEnt p col {c} + margEnt p col {c'} - margEnt p col {c, c'}

/-- Total correlation over the cells: `∑_c H(X_c) - H(X)`. -/
noncomputable def totCorr (p : (ι → Bool) → ℝ) (col : ι → κ) : ℝ :=
  ∑ c, margEnt p col {c} - margEnt p col univ

/-- Uniform law on a set `A` of inputs. -/
noncomputable def unifOn (A : Finset (ι → Bool)) (x : ι → Bool) : ℝ := if x ∈ A then 1 / (A.card : ℝ) else 0

end GwExponent.Algebra
