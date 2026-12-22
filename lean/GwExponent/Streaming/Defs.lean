-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Streaming lower bound for the Boolean chirp problem: definitions

Everything here is finite: inputs are bit vectors `x : ι → Bool` over a finite index type, laws are
explicit finite products, expectations are finite sums.

* `prodLaw μ` : independent signs with means `μ j` (bit `true` ↦ `+1`), i.e.
  `P(x) = ∏ⱼ (1 + μⱼ sgn xⱼ)/2`; `nullLaw` is the fair law.
* A transcript `H : (ι → Bool) → T` is a **rectangle transcript** for a block map `blk : ι → κ` if
  each fibre of `H` is a product over blocks (closed under swapping one block's bits between two
  inputs with the same transcript). Every deterministic communication protocol with fixed input
  ownership, and every streaming run cut at block changes, has this form.
* `Machine ι St` : a deterministic streaming machine with state set `St`; `run order p x` scans
  the bits in `order`, `p` times, and `acc` is its acceptance indicator.
* The **Boolean chirp ensemble** with `n = m³` times `t_l = (l + 1/2)/n - 1/2`, two sign bits per time
  (`CIdx m = Fin (m³) × Fin 2`), labels `θ = (i, j, k) ∈ Fin m × Fin m² × Fin m³` and means
  `(h/√n)(cos φ, sin φ)`, `φ = 2π(i t + j t² + k t³)/16` (`chirpMean`). This is the average-case
  problem to which continuous-wave detection at depth `D` reduces, with `n = D^{6+o(1)}`.
-/

open Finset

namespace GwExponent.Streaming

/-- The sign `±1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent signs with means `μ`. -/
noncomputable def prodLaw (μ : ι → ℝ) (x : ι → Bool) : ℝ := ∏ j, (1 + μ j * sgn (x j)) / 2

/-- Fair independent signs. -/
noncomputable def nullLaw (x : ι → Bool) : ℝ := prodLaw (fun _ : ι => (0 : ℝ)) x

/-- Expectation of `f` under the finite law `P`. -/
noncomputable def expect (P : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ x, P x * f x

/-- Expectation under the uniform mixture over labels of the product laws `prodLaw (μ θ)`. -/
noncomputable def mixExpect {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ θ, expect (prodLaw (μ θ)) f) / Fintype.card Θ

/-- Finite Kullback–Leibler divergence `∑ p log (p/q)` (natural logarithm). -/
noncomputable def klFin {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Rectangle transcripts: fibres are products over the blocks of `blk`. -/
def RectTranscript {κ T : Type*} [DecidableEq κ] (blk : ι → κ) (H : (ι → Bool) → T) : Prop :=
  ∀ (x y : ι → Bool) (b : κ), H x = H y → H (fun j => if blk j = b then y j else x j) = H x

/-- Law of the transcript under `P`: `P(H = t)`. -/
noncomputable def tLaw {T : Type*} [DecidableEq T] (P : (ι → Bool) → ℝ) (H : (ι → Bool) → T)
    (t : T) : ℝ :=
  ∑ x ∈ univ.filter (fun x => H x = t), P x

/-- Null conditional expectation `E₀[f | H = t]` (zero if `P₀(H = t) = 0`). -/
noncomputable def condE0 {T : Type*} [DecidableEq T] (H : (ι → Bool) → T) (f : (ι → Bool) → ℝ)
    (t : T) : ℝ :=
  (∑ x ∈ univ.filter (fun x => H x = t), nullLaw x * f x) / tLaw nullLaw H t

/-- The block likelihood ratio `L_b(x) = ∏_{j ∈ b} (1 + μⱼ sgn xⱼ)` of a set of coordinates. -/
noncomputable def blockLR (μ : ι → ℝ) (B : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ j ∈ B, (1 + μ j * sgn (x j))

/-! ### Streaming machines -/

/-- A deterministic streaming machine reading one bit per step. -/
structure Machine (ι St : Type*) where
  init : St
  step : St → ι → Bool → St
  accept : St → Bool

namespace Machine

variable {St : Type*}

/-- One pass over the bits in `order`, from state `s`. -/
def pass (M : Machine ι St) (order : List ι) (x : ι → Bool) (s : St) : St :=
  order.foldl (fun s j => M.step s j (x j)) s

/-- The state after `p` passes. -/
def run (M : Machine ι St) (order : List ι) (p : ℕ) (x : ι → Bool) : St :=
  (M.pass order x)^[p] M.init

/-- Acceptance indicator after `p` passes. -/
def acc (M : Machine ι St) (order : List ι) (p : ℕ) (x : ι → Bool) : ℝ :=
  if M.accept (M.run order p x) then 1 else 0

end Machine

/-- Number of adjacent positions of `order` whose blocks differ. -/
def switches {κ : Type*} [DecidableEq κ] (blk : ι → κ) (order : List ι) : ℕ :=
  ((order.zip order.tail).filter (fun ab => decide (blk ab.1 ≠ blk ab.2))).length

/-! ### The Boolean chirp ensemble -/

/-- Coordinates: time index and quadrature. -/
abbrev CIdx (m : ℕ) := Fin (m ^ 3) × Fin 2

/-- Labels `(i, j, k)`. -/
abbrev Label (m : ℕ) := Fin m × Fin (m ^ 2) × Fin (m ^ 3)

/-- Sample time `t_l = (l + 1/2)/n - 1/2`, `n = m³`. -/
noncomputable def ctime (m : ℕ) (l : Fin (m ^ 3)) : ℝ := ((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 - 1 / 2

/-- Phase `φ = 2π(i t + j t² + k t³)/16`. -/
noncomputable def cphase (m : ℕ) (θ : Label m) (l : Fin (m ^ 3)) : ℝ :=
  2 * Real.pi * ((θ.1 : ℝ) * ctime m l + (θ.2.1 : ℝ) * ctime m l ^ 2 +
    (θ.2.2 : ℝ) * ctime m l ^ 3) / 16

/-- Sign means `(h/√n)(cos φ, sin φ)`. -/
noncomputable def chirpMean (m : ℕ) (h : ℝ) (θ : Label m) (j : CIdx m) : ℝ :=
  h / Real.sqrt ((m : ℝ) ^ 3) * (if j.2 = 0 then Real.cos (cphase m θ j.1) else Real.sin (cphase m θ j.1))

/-- Means with the central times `|t| < w` switched off. -/
noncomputable def truncMean (m : ℕ) (h w : ℝ) (θ : Label m) (j : CIdx m) : ℝ :=
  if |ctime m j.1| < w then 0 else chirpMean m h θ j

/-- Acceptance gap of a streaming machine on the chirp problem: mixture minus null. -/
noncomputable def chirpGap {St : Type*} (m : ℕ) (h : ℝ) (M : Machine (CIdx m) St)
    (order : List (CIdx m)) (p : ℕ) : ℝ :=
  mixExpect (chirpMean m h) (M.acc order p) - expect nullLaw (M.acc order p)

end GwExponent.Streaming
