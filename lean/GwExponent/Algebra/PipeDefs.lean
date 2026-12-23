-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# Pipelines of excluded stages: shared definitions (part Pipe)

Source: `COMPOSE.md` sect. 1-2 (currencies, routed banks, Thm 2.1).

Everything is finite. A *model* is a finite label type `Θ` with prior weights `ρ`, a finite sample space `Ω`
(data **and** public coins: the coins are folded into `Ω`, so a front end that passes its coins on simply
includes them in its output), planted laws `P θ : Ω → ℝ` and a null law `P0 : Ω → ℝ`. Probability
hypotheses are explicit (`IsProb`), never built into the definitions.

* `tvFin p q = (1/2) ∑ |p - q|`, `evProb p A = p(A)` for a Boolean event `A`.
* `pushLaw P F` : law of the output `F : Ω → O`.
* **Decoupling (Def. 1.1).** `decoupDist ρ P P0 F = TV(Law₁(θ, F), ρ × Law₀(F))` on `Θ × O`
  (`jointPlanted`, `jointNull`), and the reverse planted divergence
  `decoupKL ρ P P0 F = KL(ρ × Law₀(F) ‖ Law₁(θ, F))` (`klFin` of `GwExponent.Streaming`, natural log).
  `η ≤ √(κ/2)` is `PipeKLData.decoup_le_sqrt_kl`.
* **Footprint (Def. 1.3).** `IsFootprint ρ P T E q ε ξ`: `∑_{θ ∉ E} ρ_θ P_θ(T) ≤ (1 + ε) q + ξ`. The *rate*
  `q` is usually the null pass probability `evProb P0 T`; matched filters use `q = exp(-t²/2) ≥ P0(T)`
  (COMPOSE Prop. 2.8 (b) "p replaced by exp(-t²/2)"). The exceptional mass is `mass ρ E`.
* **Routed bank (Def. 1.4).** A bank `T : J → Ω → Bool` (finite `J`), a router
  `R : O → List Bool → Option J` (`none` = STOP) that sees the front-end output and the results so far.
  `runList R T o ω N []` is the executed list of `(test, result)` pairs (at most `N` steps, all tests on the
  **same** sample `ω`); `failList R o N []` is the fail-assumed list `J0(o)` (all results assumed `false`).
  `anyPass` : some executed test returned `true`.
* `hitSet R E o N = ⋃_{j ∈ J0(o)} E_j`, `gamma0 P0 F R δ N = E₀[min(1, ∑_{j ∈ J0(F)} δ_j)]` (sum over the
  distinct members of `J0`).
* `klBin a b` : binary KL divergence (natural log), `uniformPrior Θ = 1/|Θ|`.
* Streaming explicit bound `streamBound` (the right-hand side of `PipeStreamDecoup.stream_chirp_decoupled`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Prob

variable {α : Type*} [Fintype α]

/-- A finite probability vector. -/
def IsProb (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Total variation distance `(1/2) ∑ |p a - q a|`. -/
noncomputable def tvFin (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

/-- Probability of a Boolean event. -/
noncomputable def evProb (p : α → ℝ) (A : α → Bool) : ℝ := ∑ a, if A a then p a else 0

/-- Binary KL divergence `kl(a ‖ b)` (natural logarithm). -/
noncomputable def klBin (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

end Prob

section Model

variable {Θ Ω O : Type*} [Fintype Θ] [Fintype Ω] [DecidableEq O]

/-- Uniform prior `1/|Θ|`. -/
noncomputable def uniformPrior (Θ : Type*) [Fintype Θ] : Θ → ℝ := fun _ => 1 / (Fintype.card Θ : ℝ)

/-- Law of an output `F` under `P`. -/
noncomputable def pushLaw (P : Ω → ℝ) (F : Ω → O) (o : O) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => F ω = o), P ω

/-- Joint law of `(θ, F)` under the planted model. -/
noncomputable def jointPlanted (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (F : Ω → O) : Θ × O → ℝ :=
  fun a => ρ a.1 * pushLaw (P a.1) F a.2

/-- Product of the prior and the null law of `F`. -/
noncomputable def jointNull (ρ : Θ → ℝ) (P0 : Ω → ℝ) (F : Ω → O) : Θ × O → ℝ :=
  fun a => ρ a.1 * pushLaw P0 F a.2

variable [Fintype O]

/-- Decoupling distance `η(F) = TV(Law₁(θ, F), ρ × Law₀(F))` (COMPOSE Def. 1.1). -/
noncomputable def decoupDist (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O) : ℝ :=
  tvFin (jointPlanted ρ P F) (jointNull ρ P0 F)

/-- Reverse planted divergence `κ(F) = KL(ρ × Law₀(F) ‖ Law₁(θ, F))` (COMPOSE Def. 1.1). -/
noncomputable def decoupKL (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O) : ℝ :=
  klFin (jointNull ρ P0 F) (jointPlanted ρ P F)

end Model

section Footprint

variable {Θ Ω : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω]

/-- Prior mass of a label set. -/
noncomputable def mass (ρ : Θ → ℝ) (E : Finset Θ) : ℝ := ∑ θ ∈ E, ρ θ

/-- Planted probability `P₁(A) = ∑_θ ρ_θ P_θ(A)` of an event of the sample. -/
noncomputable def plantedProb (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (A : Ω → Bool) : ℝ :=
  ∑ θ, ρ θ * evProb (P θ) A

/-- COMPOSE Def. 1.3 (with an explicit rate `q`): off the exceptional set `E` the planted pass probability
is at most `(1 + ε) q + ξ`. -/
def IsFootprint (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (T : Ω → Bool) (E : Finset Θ) (q ε ξ : ℝ) : Prop :=
  ∑ θ ∈ univ.filter (fun θ => θ ∉ E), ρ θ * evProb (P θ) T ≤ (1 + ε) * q + ξ

end Footprint

section Router

variable {J O Ω : Type*}

/-- Executed list of a routed bank run, at most `N` steps, history `bs` of results so far. -/
def runList (R : O → List Bool → Option J) (T : J → Ω → Bool) (o : O) (ω : Ω) :
    ℕ → List Bool → List (J × Bool)
  | 0, _ => []
  | k + 1, bs =>
    match R o bs with
    | none => []
    | some j => (j, T j ω) :: runList R T o ω k (bs ++ [T j ω])

/-- Fail-assumed list `J0(o)`: the tests the router would address if every result were `false`. -/
def failList (R : O → List Bool → Option J) (o : O) : ℕ → List Bool → List J
  | 0, _ => []
  | k + 1, bs =>
    match R o bs with
    | none => []
    | some j => j :: failList R o k (bs ++ [false])

/-- Some executed test returned `true`. -/
def anyPass (R : O → List Bool → Option J) (T : J → Ω → Bool) (o : O) (ω : Ω) (N : ℕ) : Bool :=
  (runList R T o ω N []).any (fun p => p.2)

/-- Union of the exceptional sets over the fail-assumed list. -/
def hitSet {Θ : Type*} [DecidableEq Θ] [DecidableEq J] (R : O → List Bool → Option J) (E : J → Finset Θ)
    (o : O) (N : ℕ) : Finset Θ :=
  (failList R o N []).toFinset.biUnion E

/-- `Γ₀ = E₀[min(1, ∑_{j ∈ J0(F)} δ_j)]` (COMPOSE Thm 2.1). -/
noncomputable def gamma0 [Fintype Ω] [DecidableEq J] (P0 : Ω → ℝ) (F : Ω → O)
    (R : O → List Bool → Option J) (δ : J → ℝ) (N : ℕ) : ℝ :=
  ∑ ω, P0 ω * min 1 (∑ j ∈ (failList R (F ω) N []).toFinset, δ j)

/-- Planted probability that the label lies in the hit set of the front-end output. -/
noncomputable def hitProb {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype Ω] [DecidableEq J]
    (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (F : Ω → O) (R : O → List Bool → Option J) (E : J → Finset Θ)
    (N : ℕ) : ℝ :=
  ∑ θ, ρ θ * evProb (P θ) (fun ω => decide (θ ∈ hitSet R E (F ω) N))

end Router

/-- Explicit decoupling bound of a `p`-pass streaming machine on the chirp problem
(`PipeStreamDecoup.stream_chirp_decoupled`): truncation term `√(#central · h²/n)` plus
`√(4 Λ · p(sw+1) log|St| + 58 ∑_b v_b²)` with `Λ = 300 (h²/n)/w²` and `v_b = #b · h²/n`, `n = m³`. -/
noncomputable def streamBound (m : ℕ) (h w : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blk : CIdx m → κ) (order : List (CIdx m)) (p : ℕ) (cardSt : ℕ) : ℝ :=
  Real.sqrt (((univ.filter (fun j : CIdx m => |ctime m j.1| < w)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) +
    Real.sqrt (4 * (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2) *
        (((p * (switches blk order + 1) : ℕ) : ℝ) * Real.log (cardSt : ℝ)) +
      58 * ∑ b, (((univ.filter (fun j => blk j = b)).card : ℝ) * (h ^ 2 / (m : ℝ) ^ 3)) ^ 2)

end GwExponent.Algebra
