-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Part Det: existence of spread detectors (non-vacuity of the lower bounds), definitions

The lower-bound theorems of the other parts have the form "if `f` is a `(c, K)`-spread detector for the chirp
(and further hypotheses), then a complexity measure of `f` is at least `n^{2-ε}/K`". Part Det shows that the
premise "`0 < nullVar f` and `IsSpread (chirpMean m h) f c K`" is satisfiable for `h = (log n)^a`, `a > 1/2`,
by an explicit detector: the **scan statistic** (union of matched filters)

  `f(x) = 1[∃ θ, S_θ(x) ≥ t]`,  `S_θ(x) = ∑ᵢ w_{θ,i} sgn xᵢ`,  `w_θ = μ_θ/‖μ_θ‖`.

Under the null `E₀ f ≤ |Θ| e^{-t²/2}` (union bound + Hoeffding), under label `θ`
`E_θ f ≥ 1 - e^{-(‖μ_θ‖ - t)²/2}` (Hoeffding lower tail); for the chirp `‖μ_θ‖ = h`, `|Θ| = m⁶ = n²`, and with
`t = √(2 log(4m⁶))` the gap is `≥ 1/2` as soon as `8 log(4m⁶) ≤ h² ≤ m³`; then `spread_of_bounded` gives
`(1, 4)`-spread, and a nonzero gap forces `nullVar f > 0`.

Definitions.
* `scanW μ θ i = μ θ i / √(∑ᵢ μ θ i²)` (`0` if `μ θ = 0`: division by zero is zero), `scanScore μ θ x = ⟨w_θ, sgn x⟩`,
  `scanFun μ t x = 1` if some label has `t ≤ scanScore μ θ x`, else `0`.
* `tScan m = √(2 log(4 m⁶))`, `scanChirp m h = scanFun (chirpMean m h) (tScan m)`.
* `univROABP f i0`: the universal (decision-tree) read-once oblivious ABP computing an arbitrary cube function `f`
  (used to show that the ROABP theorem's premise is satisfiable). Vertex type `Fin (N+1) × (ι → Bool)`,
  `N = card ι`; layer `t` reads `univVar i0 t = (equivFin ι).symm t`; a vertex `(t, p)` is used only if `p` is
  canonical (`p i = false` for every `i` at reading position `≥ t`); from a canonical `(t, p)` with `t + 1 < N` the
  two edges go to `(t+1, update p (var t) b)` with label `(1 ± X)/2`; from a canonical `(N-1, p)` one edge goes to
  the sink `(N, false)` with label `∑_b f(update p (var t) b) (1 ± X)/2`. The point `i0` only fills `var t`
  for `t ≥ N` (and makes `N ≥ 1`).
* `ccLin`, `ccPoly`, `ccVar`: block inner products, the polynomial and the null second moment of part `Str`'s
  colour-coded product `ccExpr` (packages `DetCC*`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Scan

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Normalised matched-filter weights `w_θ = μ_θ/‖μ_θ‖` (zero if `μ_θ = 0`). -/
noncomputable def scanW (μ : Θ → ι → ℝ) (θ : Θ) (i : ι) : ℝ :=
  μ θ i / Real.sqrt (∑ k, μ θ k ^ 2)

/-- Matched-filter score `S_θ(x) = ∑ᵢ w_{θ,i} sgn xᵢ`. -/
noncomputable def scanScore (μ : Θ → ι → ℝ) (θ : Θ) (x : ι → Bool) : ℝ :=
  ∑ i, scanW μ θ i * sgn (x i)

/-- The scan statistic `1[∃ θ, t ≤ S_θ(x)]`. -/
noncomputable def scanFun (μ : Θ → ι → ℝ) (t : ℝ) (x : ι → Bool) : ℝ :=
  if ∃ θ, t ≤ scanScore μ θ x then 1 else 0

end Scan

/-- Threshold of the chirp scan statistic: `t = √(2 log(4 m⁶))`, so that `m⁶ e^{-t²/2} = 1/4`. -/
noncomputable def tScan (m : ℕ) : ℝ := Real.sqrt (2 * Real.log (4 * (m : ℝ) ^ 6))

/-- The chirp scan statistic at amplitude `h`. -/
noncomputable def scanChirp (m : ℕ) (h : ℝ) : (CIdx m → Bool) → ℝ :=
  scanFun (chirpMean m h) (tScan m)

/-! ### The universal read-once oblivious ABP -/

section Universal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Reading order: layer `t < card ι` reads the `t`-th variable of `Fintype.equivFin`. -/
noncomputable def univVar (i0 : ι) (t : ℕ) : ι :=
  if h : t < Fintype.card ι then (Fintype.equivFin ι).symm ⟨t, h⟩ else i0

/-- `p` is canonical at layer `t`: it is `false` on every variable read at a position `≥ t`. -/
def univCanon (t : ℕ) (p : ι → Bool) : Prop :=
  ∀ i, t ≤ ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) → p i = false

/-- Vertex type of the universal program. -/
abbrev UnivV (ι : Type) [Fintype ι] := Fin (Fintype.card ι + 1) × (ι → Bool)

/-- Edge labels of the universal program (see the header). -/
noncomputable def univLab (f : (ι → Bool) → ℝ) (i0 : ι) (u v : UnivV ι) : Polynomial ℝ := by
  classical
  exact
    if univCanon (u.1 : ℕ) u.2 ∧ (u.1 : ℕ) + 1 = (v.1 : ℕ) then
      if (v.1 : ℕ) < Fintype.card ι then
        (if v.2 = Function.update u.2 (univVar i0 u.1) true then
            Polynomial.C (1 / 2) + Polynomial.C (1 / 2) * Polynomial.X
          else if v.2 = Function.update u.2 (univVar i0 u.1) false then
            Polynomial.C (1 / 2) - Polynomial.C (1 / 2) * Polynomial.X
          else 0)
      else if v.2 = (fun _ => false) then
        Polynomial.C (f (Function.update u.2 (univVar i0 u.1) true) / 2) * (1 + Polynomial.X) +
          Polynomial.C (f (Function.update u.2 (univVar i0 u.1) false) / 2) * (1 - Polynomial.X)
      else 0
    else 0

/-- The universal read-once oblivious ABP of a cube function. -/
noncomputable def univROABP (f : (ι → Bool) → ℝ) (i0 : ι) : ROABP ι (UnivV ι) where
  N := Fintype.card ι
  lay := fun v => (v.1 : ℕ)
  var := univVar i0
  lab := univLab f i0
  src := (0, fun _ => false)
  snk := (Fin.last _, fun _ => false)

end Universal

/-! ### Moments of colour-coded matched-filter products (part `Str`'s `ccExpr`) -/

section CC

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- Block inner product `⟨a, y⟩_c = ∑_{i : addr i / 2^e = c} aᵢ yᵢ` over the letters of colour `c`. -/
noncomputable def ccLin (a : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => addr i / 2 ^ e = c), a i * y i

/-- The polynomial of `ccExpr`: `P(y) = ∑_{θ ∈ l} wt θ ∏_{c < 2^d} ⟨a_θ, y⟩_c`. -/
noncomputable def ccPoly (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) (y : ι → ℝ) : ℝ :=
  (l.map (fun θ => wt θ * ∏ c ∈ Finset.range (2 ^ d), ccLin (a θ) addr e c y)).sum

/-- Null second moment of `ccExpr`: `∑_{θ, θ' ∈ l} wt θ wt θ' ∏_{c < 2^d} ⟨a_θ, a_θ'⟩_c`. -/
noncomputable def ccVar (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) : ℝ :=
  (l.map (fun θ => (l.map (fun θ' =>
    wt θ * wt θ' * ∏ c ∈ Finset.range (2 ^ d), ccLin (a θ) addr e c (a θ'))).sum)).sum

end CC

end GwExponent.Algebra
