-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs
import GwExponent.Algebra.StabDefs

/-!
# Part Xe: the general-circuit question as a circuit lower bound for one explicit polynomial — definitions

Sources: `RESPFORM.md` sect. 4 (Prop B), `CCSPREAD.md` (the colour-coded detector),
Lean part `CCS` (`ccs_exists`, `ccs_two_sided`, `ccs_rand_exists`), `SUMMARY.md` sect. 3 item 1.
Brief: the design notes.
Definitions only (no sorry, no theorem).

## The explicit polynomial `P_m`

`ccs_exists` is existential in the colouring (it comes from a finite Chernoff bound, `ccs_rand_exists`), so it does not
name a polynomial. Here the colouring is made canonical by a closed formula plus a finite search:
* `digitCol m d k : Fin (m³) → Fin (2^d)`, `l ↦ ⌊k / (2^d)^l⌋ mod 2^d`: the colouring whose base-`2^d` digits are `k`
  (every colouring is `digitCol m d k` for some `k < (2^d)^(m³)`, `XeDigit`).
* `GoodCode a m k`: the restricted-overlap inequality (G_η) of CCSPREAD sect. 2 (`GEta`) for the colouring
  `digitCol m d k`, at `d = dSel a m`, `e = eSel m`, `η = etaRnd m d`, `H = h²`, `h = hPow a m = (log m³)^a`.
  A finite conjunction of real inequalities between explicit numbers (sums of products of `cos`/`sin` of the
  chirp phases), independent of the spread parameter `c`.
* `goodK a m = sInf {k | GoodCode a m k}` (the least good code; `0` if there is none, which happens only for small `m`,
  `XeGood`), `colStar a m = digitCol m (dSel a m) (goodK a m)`, `addrStar a m = colAddr m (colStar a m) (eSel m)`.
* `PmPoly a m = ∑_θ ∏_{c < 2^d} ∑_{i : addrStar i / 2^e = c} μ_θ(i) X_i` (`μ = chirpMean m (hPow a m)`): the
  colour-coded matched-filter polynomial in the `2 m³ = 2n` variables `CIdx m`, homogeneous of degree `D = 2^d`.
* `PmCube a m`: the same formula evaluated at the sign point `sgn ∘ x` (its cube function).
* `PmCirc a m = ccsCirc m (hPow a m) (colStar a m) d e`: part CCS's compiled structured circuit for it, with split
  rule `spStar a m = trieSplit (addrStar a m) (d + e)`.

## Lower-bound statements as propositions (no hidden input)

* `SpreadLB μ c K B`: every arithmetic circuit (part `Circ`'s `Circuit`: fan-in 2, unbounded fan-out, real constants, no
  degree or structure restriction) whose cube function has positive null variance and is a `(c, K)`-spread detector for
  the means `μ` has more than `B` gates. This is the open statement (Conjecture A of the notes at `B = n^(2-ε)/K`).
  The condition `0 < nullVar` is essential: a constant circuit (size 0) has `nullVar = 0` and `gap = 0`, so it satisfies
  `IsSpread μ f c K` for every `c, K ≥ 0`, and without the condition `SpreadLB` would be false for every `B ≥ 0`.
* `StrSpreadLB μ c K B`: the same for structured circuits only (`Structured C sp` for some split rule `sp`); this is
  what `ccs_two_sided` proves at `B = n^(2-ε)/K₀`. `SpreadLB` is `StrSpreadLB` with the hypothesis `Structured` removed.

## Syntactic facts about circuits

* `opdVars`, `gateVars`, `varsOf C`: the variables that occur syntactically in `C` (operands of gates and the output).
  The cube function depends only on them, and there are at most `2 · size + 1` (`XeVars`).
* `outDeg C = degI.run C`: the formal (syntactic) degree of the output (part `Stab`'s `degI`: `+ ↦ max`, `× ↦ +`).
* `trivLB m h c = m³ log(1 + c²)/(2 h²) - 1`: the unconditional lower bound on the size of every circuit whose cube
  function is a `(c, ·)`-spread chirp detector (`XeTrivial`), the "trivial" linear bound of the brief's item 4.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The colouring with base-`2^d` digits `k`: `l ↦ ⌊k / (2^d)^l⌋ mod 2^d`. -/
def digitCol (m d k : ℕ) : Fin (m ^ 3) → Fin (2 ^ d) :=
  fun l => ⟨k / (2 ^ d) ^ (l : ℕ) % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩

/-- (G_η) for the colouring with code `k`, at the parameters of CCSPREAD Cor 4 (`d = dSel a m`, `e = eSel m`,
`η = etaRnd m d`, `h = hPow a m`, `H = h²`). -/
def GoodCode (a : ℝ) (m k : ℕ) : Prop :=
  GEta (chirpMean m (hPow a m)) (colAddr m (digitCol m (dSel a m) k) (eSel m)) (dSel a m) (eSel m)
    (etaRnd m (dSel a m)) (hPow a m ^ 2)

/-- The least good code (`0` if there is none). -/
noncomputable def goodK (a : ℝ) (m : ℕ) : ℕ := sInf {k : ℕ | GoodCode a m k}

/-- The canonical colouring of the times. -/
noncomputable def colStar (a : ℝ) (m : ℕ) : Fin (m ^ 3) → Fin (2 ^ dSel a m) :=
  digitCol m (dSel a m) (goodK a m)

/-- Colour-major addresses of the canonical colouring. -/
noncomputable def addrStar (a : ℝ) (m : ℕ) : CIdx m → ℕ := colAddr m (colStar a m) (eSel m)

/-- The split rule of the canonical structured circuit. -/
noncomputable def spStar (a : ℝ) (m : ℕ) : Finset (CIdx m) → Finset (CIdx m) :=
  trieSplit (addrStar a m) (dSel a m + eSel m)

/-- The canonical structured circuit computing `P_m` (part CCS's `ccsCirc` with the canonical colouring). -/
noncomputable def PmCirc (a : ℝ) (m : ℕ) : Circuit (CIdx m) :=
  ccsCirc m (hPow a m) (colStar a m) (dSel a m) (eSel m)

/-- The explicit polynomial `P_m = ∑_θ ∏_{c < 2^d} ∑_{i of colour c} μ_θ(i) X_i`. -/
noncomputable def PmPoly (a : ℝ) (m : ℕ) : MvPolynomial (CIdx m) ℝ :=
  ∑ θ : Label m, ∏ c ∈ range (2 ^ dSel a m),
    ∑ i ∈ (univ : Finset (CIdx m)).filter (fun i => addrStar a m i / 2 ^ eSel m = c),
      MvPolynomial.C (chirpMean m (hPow a m) θ i) * MvPolynomial.X i

/-- The cube function of `P_m` (the same closed formula at `y = sgn ∘ x`). -/
noncomputable def PmCube (a : ℝ) (m : ℕ) (x : CIdx m → Bool) : ℝ :=
  ∑ θ : Label m, ∏ c ∈ range (2 ^ dSel a m),
    ccLin (chirpMean m (hPow a m) θ) (addrStar a m) (eSel m) c (fun i => sgn (x i))

section LB

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The open statement at bound `B`: every circuit whose cube function is a non-constant `(c, K)`-spread detector
has more than `B` gates. -/
def SpreadLB (μ : Θ → ι → ℝ) (c K B : ℝ) : Prop :=
  ∀ C : Circuit ι, 0 < nullVar (cubeFn C) → IsSpread μ (cubeFn C) c K → B < (C.size : ℝ)

/-- The same statement for structured circuits only. -/
def StrSpreadLB (μ : Θ → ι → ℝ) (c K B : ℝ) : Prop :=
  ∀ (C : Circuit ι) (sp : Finset ι → Finset ι), Structured C sp → 0 < nullVar (cubeFn C) →
    IsSpread μ (cubeFn C) c K → B < (C.size : ℝ)

end LB

section Vars

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The variable of an operand (empty for constants and gate references). -/
def opdVars : Opd ι → Finset ι
  | .var i => {i}
  | .const _ => ∅
  | .gate _ => ∅

/-- The variables among the two operands of a gate. -/
def gateVars : Gate ι → Finset ι
  | .add a b => opdVars a ∪ opdVars b
  | .mul a b => opdVars a ∪ opdVars b

/-- The variables occurring syntactically in a circuit. -/
def varsOf (C : Circuit ι) : Finset ι :=
  opdVars C.out ∪ C.gates.foldr (fun g s => gateVars g ∪ s) ∅

/-- Formal degree of the output. -/
def outDeg (C : Circuit ι) : ℕ := degI.run C

end Vars

/-- The unconditional size bound for chirp detectors: `m³ log(1 + c²)/(2 h²) - 1`. -/
noncomputable def trivLB (m : ℕ) (h c : ℝ) : ℝ := (m : ℝ) ^ 3 * Real.log (1 + c ^ 2) / (2 * h ^ 2) - 1

end GwExponent.Algebra
