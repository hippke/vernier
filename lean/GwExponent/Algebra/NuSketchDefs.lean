-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs
import GwExponent.Algebra.RereadDefs

/-!
# Part `Nu` (TL.md sect. 2): sketch passes, block protocols; shared definitions

Source: `TL.md` Thm 2.1, Cor 2.2, Cor 2.3, in the sign-model streaming setting of
`GwExponent.Streaming` (finite sign laws, acceptance-gap form, rectangle transcripts). Definitions only.

* `BProt ι κ A`: an interactive protocol over the blocks of `blk : ι → κ` with a public parameter `a : A` (public
  coins `U` and/or an earlier layer's output `G_1`): rounds `i : Fin R`, speaker `spk i`, alphabet `Fin (K i)`;
  message `msg i a board x`, where the board is the list of earlier messages (as naturals). `BProt.Local blk`: every
  message depends on `x` only through the speaker's block (the protocol condition of ST(1)); kept as an explicit
  predicate. `board`, `trans` (the full transcript `(i : Fin R) → Fin (K i)`).
* Machines of TL Cor 2.3: `MPass ι St` is either
  - `sketch r M W F` (a sketch pass in any order): end state `F σ (W(σ) x)`, `W(σ)` an `r × ι` integer matrix with
    entries `wval (W σ i j) ∈ [-M, M]` (entries stored in `Fin (2M+1)`, so the bound is part of the type), `x` read
    as `±1` (`zsgn`);
  - `stream step rev` (an arbitrary pass in the common order `π`, or its reverse if `rev`).
  `MMachine`: initial state, list of passes, acceptance; `run π x`, `acc`, `mGap μ` (mixture minus null).
* Costs (bits): `MPass.cost blk π ℓ` = `(switches blk π + 1) log₂|St|` for a stream pass and
  `|κ| r log₂(2ℓM+1)` for a sketch pass; `MMachine.cost` = sum over passes. Per-chunk unit cost
  `MPass.ucost q` = `log₂|St|` resp. `r log₂(2qM+1)`, `MMachine.ucost q` (TL's `p_* S + ∑_t r_t log₂(2qM+1)`).
* `chunk π q j` = `⌊pos_π(j)/q⌋` (clamped), the chunk blocks of TL Cor 2.3 step 2, values in `Fin (|π|/q + 1)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `±1` reading of a bit, as an integer. -/
def zsgn (b : Bool) : ℤ := if b then 1 else -1

/-- Integer value `a - M ∈ [-M, M]` of a stored sketch entry. -/
def wval {M : ℕ} (a : Fin (2 * M + 1)) : ℤ := (a : ℤ) - M

/-- Interactive protocol over blocks with public parameter (data only). -/
structure BProt (ι κ A : Type*) where
  /-- number of rounds -/
  R : ℕ
  /-- speaker of each round -/
  spk : Fin R → κ
  /-- alphabet sizes -/
  K : Fin R → ℕ
  /-- messages -/
  msg : (i : Fin R) → A → List ℕ → (ι → Bool) → Fin (K i)

namespace BProt

variable {ι κ A : Type*}

/-- Board after the first `k` rounds. -/
def board (P : BProt ι κ A) (a : A) (x : ι → Bool) : ℕ → List ℕ
  | 0 => []
  | k + 1 => if h : k < P.R then P.board a x k ++ [((P.msg ⟨k, h⟩ a (P.board a x k) x : Fin _) : ℕ)]
      else P.board a x k

/-- Full transcript. -/
def trans (P : BProt ι κ A) (a : A) (x : ι → Bool) : (i : Fin P.R) → Fin (P.K i) :=
  fun i => P.msg i a (P.board a x i) x

/-- Protocol condition: each message reads only the speaker's block. -/
def Local (P : BProt ι κ A) (blk : ι → κ) : Prop :=
  ∀ i a bd (x y : ι → Bool), (∀ j, blk j = P.spk i → x j = y j) → P.msg i a bd x = P.msg i a bd y

end BProt

/-- A pass of a TL Cor 2.3 machine. -/
inductive MPass (ι St : Type*) where
  | sketch (r M : ℕ) (W : St → Fin r → ι → Fin (2 * M + 1)) (F : St → (Fin r → ℤ) → St)
  | stream (step : St → ι → Bool → St) (rev : Bool)

namespace MPass

variable {ι St : Type*}

/-- Effect of a pass on the state (common order `π`). -/
def apply [Fintype ι] (π : List ι) (x : ι → Bool) : MPass ι St → St → St
  | sketch _ _ W F, σ => F σ (fun i => ∑ j, wval (W σ i j) * zsgn (x j))
  | stream step rev, σ => (if rev then π.reverse else π).foldl (fun s j => step s j (x j)) σ

/-- Cost in bits of the transcript of one pass (blocks of size `≤ ℓ`). -/
noncomputable def cost [Fintype St] {κ : Type*} [Fintype κ] [DecidableEq κ] (blk : ι → κ) (π : List ι)
    (ℓ : ℕ) : MPass ι St → ℝ
  | sketch r M _ _ => (Fintype.card κ : ℝ) * r * Real.logb 2 (2 * ℓ * M + 1)
  | stream _ _ => ((switches blk π + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card St)

/-- Per-chunk cost in bits: `log₂|St|` for a stream pass, `r log₂(2qM+1)` for a sketch pass. -/
noncomputable def ucost [Fintype St] (q : ℕ) : MPass ι St → ℝ
  | sketch r M _ _ => (r : ℝ) * Real.logb 2 (2 * q * M + 1)
  | stream _ _ => Real.logb 2 (Fintype.card St)

end MPass

/-- A TL Cor 2.3 machine. -/
structure MMachine (ι St : Type*) where
  init : St
  passes : List (MPass ι St)
  accept : St → Bool

namespace MMachine

variable {ι St : Type*}

/-- Final state. -/
def run [Fintype ι] (Mm : MMachine ι St) (π : List ι) (x : ι → Bool) : St :=
  Mm.passes.foldl (fun σ P => P.apply π x σ) Mm.init

/-- Acceptance indicator. -/
def acc [Fintype ι] (Mm : MMachine ι St) (π : List ι) (x : ι → Bool) : ℝ :=
  if Mm.accept (Mm.run π x) then 1 else 0

/-- Total transcript cost in bits. -/
noncomputable def cost [Fintype St] {κ : Type*} [Fintype κ] [DecidableEq κ] (Mm : MMachine ι St)
    (blk : ι → κ) (π : List ι) (ℓ : ℕ) : ℝ :=
  (Mm.passes.map (MPass.cost blk π ℓ)).sum

/-- Per-chunk cost `p_* log₂|St| + ∑_t r_t log₂(2qM_t+1)`. -/
noncomputable def ucost [Fintype St] (Mm : MMachine ι St) (q : ℕ) : ℝ :=
  (Mm.passes.map (MPass.ucost q)).sum

end MMachine

/-- Acceptance gap of a TL machine under means `μ`. -/
noncomputable def mGap {ι St Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ] (μ : Θ → ι → ℝ)
    (Mm : MMachine ι St) (π : List ι) : ℝ :=
  mixExpect μ (Mm.acc π) - expect nullLaw (Mm.acc π)

/-- Chunk blocks of an order: `⌊pos_π(j)/q⌋`, clamped to `|π|/q`. -/
def chunk {ι : Type*} [DecidableEq ι] (π : List ι) (q : ℕ) (j : ι) : Fin (π.length / q + 1) :=
  ⟨min (π.idxOf j / q) (π.length / q), by omega⟩

end GwExponent.Algebra
