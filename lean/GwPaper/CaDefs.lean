-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Ca: definitions for the construction of an M_IQ field and for the jet limit (no sorry)


## Construction (used only by `ca_field_exists`)
Instead of the Legendre expansion suggested in the design notes we use the cosine (= even Fourier) system, because
Mathlib has a complete orthonormal basis of `L²(AddCircle)` (`fourierBasis`), which gives Parseval for free.

* `caE θ t = exp(-i φ_θ(t))`, `t ∈ [-T/2, T/2]`; `caE1`, `caE2` are its first and second `t`-derivatives.
* `caTri x = (T/π) arccos(cos(π x / T))` is the triangle wave (period `2T`, `= |x|` on `[-T, T]`), and
  `caGfun θ x = caE θ (caTri x - T/2)` is the even `2T`-periodic extension of `t ↦ caE θ t`; it is continuous.
* `caCoef θ n` (`n ∈ ℤ`) is its `n`-th Fourier coefficient on the circle of length `2T`.
  Parseval: `Σ_n caCoef θ n · conj (caCoef θ' n) = γ(θ' - θ)` (CaParseval, CaCircInner).
  Two integrations by parts (CaCoefIBP): `|caCoef θ n| ≤ C_R / (1 + n²)` for `‖θ‖ ≤ R`.
* Probability space `Ω = (Fin 4 × ℤ) → ℝ` with `caP = infinitePi N(0,1)`; coordinate `(c, n)`:
  `c = 0, 1` real and imaginary part of the complex normal `ζ_{1,n}` of channel 1, `c = 2, 3` channel 2.
  Complex field `Z_k(θ) = Σ_n ζ_{k,n} caCoef θ n`; the four real components are `caW θ (c, n)`:
  `X = (Re Z₁, Im Z₁, Re Z₂, Im Z₂)`, `E[ζ conj ζ'] = 2 δ`, which gives `E[X_θ i X_θ' j] = Rcov(γ(θ'-θ)) i j`.
* Generic series field `caSerX w ρ θ ω = Σ_m ω_m • w θ m` on the good set
  `{ω | Σ_m ρ_m |ω_m| < ∞}` and `0` elsewhere (keeps `smooth` for every `ω`, not only a.s.).

## Jet (used by `ca_jet_*`)
`caJetQ X h ω p` is the difference-quotient jet at step `h`:
value `X 0`, first differences `(X(h e_k) - X 0)/h`, second differences
`(X(h e_k + h e_l) - X(h e_k) - X(h e_l) + X 0)/h²`. It converges pointwise to `jetVec X ω` as `h → 0`
for every C² path (CaJetDiff).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Template exponential and its time derivatives -/

/-- `E_θ(t) = exp(-i φ_θ(t))`. -/
def caE (θ : Θ) (t : ℝ) : ℂ := Complex.exp (-(Complex.I * (phase θ t : ℂ)))

/-- `φ_θ'(t) = 2π (f + fdot t + fddot t²/2)`. -/
def caPhase1 (θ : Θ) (t : ℝ) : ℝ := 2 * π * (θ 0 + θ 1 * t + θ 2 * t ^ 2 / 2)

/-- `φ_θ''(t) = 2π (fdot + fddot t)`. -/
def caPhase2 (θ : Θ) (t : ℝ) : ℝ := 2 * π * (θ 1 + θ 2 * t)

/-- `∂_t E_θ(t) = -i φ_θ'(t) E_θ(t)`. -/
def caE1 (θ : Θ) (t : ℝ) : ℂ := -(Complex.I * (caPhase1 θ t : ℂ)) * caE θ t

/-- `∂_t² E_θ(t) = (-i φ_θ''(t) - φ_θ'(t)²) E_θ(t)`. -/
def caE2 (θ : Θ) (t : ℝ) : ℂ :=
  (-(Complex.I * (caPhase2 θ t : ℂ)) - ((caPhase1 θ t : ℂ)) ^ 2) * caE θ t

/-! ## Even periodic extension and its Fourier coefficients -/

/-- Triangle wave of period `2T`: `caTri x = |x|` for `|x| ≤ T`. -/
def caTri (x : ℝ) : ℝ := Tspan / π * Real.arccos (Real.cos (π * x / Tspan))

/-- Even `2T`-periodic extension of `t ↦ E_θ(t)` from `[-T/2, T/2]`. -/
def caGfun (θ : Θ) (x : ℝ) : ℂ := caE θ (caTri x - Tspan / 2)

/-- Fourier coefficient of `caGfun θ` on the circle of length `2T`. -/
def caCoef (θ : Θ) (n : ℤ) : ℂ :=
  ((2 * Tspan : ℝ) : ℂ)⁻¹ *
    ∫ x in (0 : ℝ)..(2 * Tspan), caGfun θ x * Complex.exp (-(Complex.I * ((π * n * x / Tspan : ℝ) : ℂ)))

/-! ## The probability space and the coefficient vectors -/

/-- Index set of the iid standard normals. -/
abbrev CaM := Fin 4 × ℤ

/-- Sample space. -/
abbrev CaΩ := CaM → ℝ

/-- iid `N(0,1)` coordinates. -/
def caP : Measure CaΩ := Measure.infinitePi fun _ : CaM => gaussianReal 0 1

/-- Coefficient vector of coordinate `(c, n)`: with `u + i v = caCoef θ n`,
`c = 0 ↦ (u, v, 0, 0)`, `c = 1 ↦ (-v, u, 0, 0)`, `c = 2 ↦ (0, 0, u, v)`, `c = 3 ↦ (0, 0, -v, u)`. -/
def caW (θ : Θ) (m : CaM) : V4 :=
  let u := (caCoef θ m.2).re
  let v := (caCoef θ m.2).im
  if m.1 = 0 then ![u, v, 0, 0]
  else if m.1 = 1 then ![-v, u, 0, 0]
  else if m.1 = 2 then ![0, 0, u, v]
  else ![0, 0, -v, u]

/-- Summable weight `1 / (1 + n²)`. -/
def caWeight (m : CaM) : ℝ := 1 / (1 + (m.2 : ℝ) ^ 2)

/-- Good set of a weight `ρ`: `Σ_m ρ_m |ω_m| < ∞`. -/
def caGood {M : Type*} (ρ : M → ℝ) : Set (M → ℝ) := {ω | Summable fun m => ρ m * |ω m|}

/-- Generic Gaussian series field: `Σ_m ω_m • w θ m` on the good set, `0` elsewhere. -/
def caSerX {M : Type*} (w : Θ → M → V4) (ρ : M → ℝ) (θ : Θ) (ω : M → ℝ) : V4 :=
  open Classical in
  if ω ∈ caGood ρ then ∑' m, ω m • w θ m else 0

/-- The constructed field. -/
def caX : Θ → CaΩ → V4 := caSerX caW caWeight

/-! ## Difference-quotient jet -/

/-- Difference-quotient jet at step `h` (see the header). -/
def caJetQ {Ω : Type*} (X : Θ → Ω → V4) (h : ℝ) (ω : Ω) : JetIdx → ℝ := fun p =>
  match p.2 with
  | Sum.inl _ => X 0 ω p.1
  | Sum.inr (Sum.inl k) => (X (h • Pi.single k 1) ω p.1 - X 0 ω p.1) / h
  | Sum.inr (Sum.inr (k, l)) =>
      (X (h • Pi.single k 1 + h • Pi.single l 1) ω p.1 - X (h • Pi.single k 1) ω p.1 -
        X (h • Pi.single l 1) ω p.1 + X 0 ω p.1) / h ^ 2

end GwPaper.Cr
