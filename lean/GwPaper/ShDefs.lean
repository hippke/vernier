-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs

/-!
# Sh: shared definitions of the instant-lazy reduction (fully defined, no sorry)

Source: `GWCeiling/Q13Ops.lean` §4-5 (`order`, `xfill`, `lpos`, `lazyDesign`, `lazyStop`, `lazyDec`).

## Generic lazy design driven by a read order (`LazyOrd`)
Q13's lazy design reads the positions in the order `lpad (used p x)`. Here the read order is any
function `O.ord` of the used list (`used p x`, positions in first-use order) with
* `O.ord L` duplicate-free of length `C` (the transcript length),
* a stopping length `O.len L ≤ C` such that every element of `L` lies in `(O.ord L).take (O.len L)`,
and, for a given program `p`, the predictability property `OrdPrefix p O` (the analogue of
`Q13.Prog.order_prefix`). Under these conditions the Q13 construction goes through verbatim with
`order p x` replaced by `O.ord (used p x)` (packages `ShOrdBasic`, `ShOrdMeas`, `ShOrdDesign`,
`ShOrdAdapted`): `ofill` = `xfill`, `opos` = `lpos`, `ordStop z = O.len (used p (ofill C z))`,
`ordDec z = out p (ofill C z)`.

## The block (instant) order
Positions `B × Fin r` (instant `b`, coordinate `a`). `instsOf L` = the instants of `L` in order of
first occurrence; `bord r L` = the instants `lpad (instsOf L)` (first-occurrence order, then all
other instants in a fixed order), each expanded into its block `(b,0), …, (b,r-1)`;
`blen r L = r · #instsOf L`. For `B = Fin nInst`, `r = 4` this is the instant-lazy design of the
design notes (packages `ShInsts`, `ShBlock`, `ShBlockOrd`, `ShInstPrefix`, `ShBlockPrefix`, `ShInstDesign`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

/-- A read order for the lazy reduction: a function of the used list (see module doc). -/
structure LazyOrd (T : Type) (C : ℕ) where
  ord : List T → List T
  len : List T → ℕ
  nodup : ∀ L, (ord L).Nodup
  length : ∀ L, (ord L).length = C
  cover : ∀ L, ∀ t ∈ L, t ∈ (ord L).take (len L)
  len_le : ∀ L, len L ≤ C

section Ord

variable {T : Type} [DecidableEq T] {C : ℕ}

/-- Predictability of the read order `O` for the program `p` (analogue of `Q13.Prog.order_prefix`):
if `x'` agrees with `x` on the first `k` positions of the read order of `x`, the first `k + 1`
positions of the two read orders coincide. -/
def OrdPrefix (p : Prog T) (O : LazyOrd T C) : Prop :=
  ∀ (x x' : T → ℝ) (k : ℕ), (∀ t ∈ (O.ord (used p x)).take k, x' t = x t) →
    (O.ord (used p x')).take (k + 1) = (O.ord (used p x)).take (k + 1)

/-- Data vector reconstructed from the first `k` transcript values (analogue of `Q13.Prog.xfill`). -/
def ofill (p : Prog T) (O : LazyOrd T C) : ℕ → (Fin C → ℝ) → T → ℝ
  | 0, _ => fun _ => 0
  | k + 1, z => fun t =>
      if (O.ord (used p (ofill p O k z)))[k]? = some t then zAt z k else ofill p O k z t

/-- Position of read `k` (analogue of `Q13.Prog.lpos`; no default needed since `|O.ord L| = C`). -/
def opos (p : Prog T) (O : LazyOrd T C) (k : Fin C) (z : Fin C → ℝ) : T :=
  (O.ord (used p (ofill p O k z)))[(k : ℕ)]'(by rw [O.length]; exact k.isLt)

/-- Stopping rule: `O.len` of the used list of the reconstructed data. -/
def ordStop (p : Prog T) (O : LazyOrd T C) (z : Fin C → ℝ) : ℕ := O.len (used p (ofill p O C z))

/-- Decision: the program's output on the reconstructed data. -/
def ordDec (p : Prog T) (O : LazyOrd T C) (z : Fin C → ℝ) : ℝ := out p (ofill p O C z) [] []

/-- Transcript of `x` written through the read order (analogue of `Q13.Prog.zs`). -/
def ozs (p : Prog T) (O : LazyOrd T C) (x : T → ℝ) : Fin C → ℝ :=
  fun j => ((O.ord (used p x))[(j : ℕ)]?).elim 0 x

end Ord

section Block

variable {B : Type} [DecidableEq B]

/-- Instants of a list of positions, in order of first occurrence. -/
def instsOf {r : ℕ} (L : List (B × Fin r)) : List B := (L.map Prod.fst).foldl addNew []

/-- The block of instant `b`: `(b, 0), …, (b, r - 1)`. -/
def blockOf (r : ℕ) (b : B) : List (B × Fin r) := List.ofFn fun a : Fin r => (b, a)

/-- Block read order: instants in first-occurrence order, then the other instants, each expanded. -/
def bord [Fintype B] (r : ℕ) (L : List (B × Fin r)) : List (B × Fin r) :=
  (lpad (instsOf L)).flatMap (blockOf r)

/-- Block stopping length: `r ·` number of touched instants. -/
def blen (r : ℕ) (L : List (B × Fin r)) : ℕ := r * (instsOf L).length

end Block

end GwPaper.Sg
