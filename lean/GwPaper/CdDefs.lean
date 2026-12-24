-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cd: shared definitions for the overlap moments `ovMom m ≤ muHat m` (no sorry)


## Normalised coordinates (no whitening in the statements)
With `t = T s / 2` the template correlation of `CrDefs` is `gam Δ = cdG (cdScale Δ)` where
`cdG y = ½ ∫_{-1}^{1} exp(i (y₀ s + y₁ s² + y₂ s³)) ds` and `cdScale Δ = (π T Δ₀, π T² Δ₁/4, π T³ Δ₂/24)`.
`cdJ m = ∫_{ℝ³} ‖cdG‖^{2m}` (lintegral). The whitened overlap integral of the notes is `I_m = cdJ m / cdD0`
with `cdD0 = (15/4)√105 = √13608000/96`, and `cdD0 · sqrtDetG = π³ T⁶ / 96`, so
`ovMom m ≤ cdJ m / (cdD0 · volgK)` and the target `IhatW m / volgK` becomes `cdJ m ≤ cdD0 · IhatW m`.

## Main lobe (`cos ≤ T₄`, radial)
`‖cdG y‖² = E_{s,t} cos(φ(s) - φ(t))` (`s, t` iid uniform on `[-1,1]`), `cos u ≤ 1 - u²/2 + u⁴/24`,
`E(φ(s)-φ(t))² = 2 cdV y`, `E(φ(s)-φ(t))⁴ = 2 cdM4 y + 6 cdV y²` (exact),
`cdM4 ≤ (168/25) cdV²` (SOS; directional max of `cdM4/cdV²` is 6.5723 < 6.72), hence
`‖cdG y‖² ≤ cdP (cdV y)`, `cdP v = 1 - v + (81/100) v²`. `cdV` is the whitened radius squared.

## Split of `cdJ m` (all `10 ≤ m ≤ 201`)
`cdJ m ≤ cdCoreB m + ∫_{cdOut} ‖cdG‖^{2m}`, with the core ball `cdV ≤ cdRc²` (`cdRc = 39/50`) integrated radially
(`cdCoreB`), and outside `cdOut = {cdV > cdRc²}` three global facts: `sup_{cdOut} ‖cdG‖ ≤ cdShat = 43/50`,
`∫_{cdOut} ‖cdG‖^{20} ≤ cdX10 = 20`, `∫_{cdOut} ‖cdG‖^{32} ≤ cdX16 = 1` (true values ≈ 0.79, 0.14, 0.003; the two
integral bounds were raised from 9/2 and 3/25 by the Cm repair, 2026-12-23: provable values, the design notes of part Cm).
Hence `∫_{cdOut}‖cdG‖^{2m} ≤ cdTail m` (`Shat^{2(m-10)} X10` for `m < 16`, `Shat^{2(m-16)} X16` for `m ≥ 16`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Cubic phase in normalised time `s ∈ [-1,1]`. -/
def cdPhi (y : Θ) (s : ℝ) : ℝ := y 0 * s + y 1 * s ^ 2 + y 2 * s ^ 3

/-- Normalised template correlation `G(y) = ½ ∫_{-1}^{1} exp(i φ_y(s)) ds`. -/
def cdG (y : Θ) : ℂ :=
  (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (cdPhi y s : ℂ))

/-- Physical differences `(Δf, Δfdot, Δfddot)` to normalised coordinates. -/
def cdScale (Δ : Θ) : Θ :=
  ![π * Tspan * Δ 0, π * Tspan ^ 2 * Δ 1 / 4, π * Tspan ^ 3 * Δ 2 / 24]

/-- `J_m = ∫_{ℝ³} ‖G‖^{2m}` in normalised coordinates (`= cdD0 · I_m`, `I_m` the whitened integral). -/
def cdJ (m : ℕ) : ℝ≥0∞ := ∫⁻ y : Θ, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m)

/-- Whitened radius squared `Var_s φ_y(s)`. -/
def cdV (y : Θ) : ℝ := (y 0 + 3 * y 2 / 5) ^ 2 / 3 + 4 * y 1 ^ 2 / 45 + 4 * y 2 ^ 2 / 175

/-- Fourth central moment `E_s (φ_y(s) - E φ_y)⁴` (exact polynomial). -/
def cdM4 (y : Θ) : ℝ :=
  y 0 ^ 4 / 5 + 4 * y 0 ^ 3 * y 2 / 7 + 88 * y 0 ^ 2 * y 1 ^ 2 / 315 + 2 * y 0 ^ 2 * y 2 ^ 2 / 3 +
    16 * y 0 * y 1 ^ 2 * y 2 / 35 + 4 * y 0 * y 2 ^ 3 / 11 + 16 * y 1 ^ 4 / 945 +
    136 * y 1 ^ 2 * y 2 ^ 2 / 693 + y 2 ^ 4 / 13

/-- Jacobian `(15/4) √105` between normalised and whitened coordinates. -/
def cdD0 : ℝ := 15 / 4 * Real.sqrt 105

/-- Radial `T₄` coefficient `q = 81/100 ≥ max (1/4 + cdM4/(12 cdV²))`. -/
def cdQ : ℝ := 81 / 100

/-- Core radius in whitened units. -/
def cdRc : ℝ := 39 / 50

/-- Radial main-lobe bound `p(v) = 1 - v + q v²` for `‖G‖²` at `cdV = v`. -/
def cdP (v : ℝ) : ℝ := 1 - v + cdQ * v ^ 2

/-- Core integral `4π D0 ∫_0^{rc} ρ² p(ρ²)^m dρ`. -/
def cdCoreB (m : ℕ) : ℝ := 4 * π * cdD0 * ∫ ρ in (0 : ℝ)..cdRc, ρ ^ 2 * cdP (ρ ^ 2) ^ m

/-- Number of radial cells of the core Riemann sum. -/
def cdNR : ℕ := 500

/-- Upper Riemann sum of `cdCoreB` (`ρ²` at the right end, `p` at the left end; `p` is decreasing on `[0, rc²]`). -/
def cdCoreRS (m : ℕ) : ℝ :=
  4 * π * cdD0 * ∑ k ∈ Finset.range cdNR,
    (cdRc / cdNR) * (((k : ℝ) + 1) * (cdRc / cdNR)) ^ 2 * cdP (((k : ℝ) * (cdRc / cdNR)) ^ 2) ^ m

/-- Global bound of `‖G‖` outside the core. -/
def cdShat : ℝ := 43 / 50
/-- Bound of `∫_{cdOut} ‖G‖^{20}`. -/
def cdX10 : ℝ := 20
/-- Bound of `∫_{cdOut} ‖G‖^{32}`. -/
def cdX16 : ℝ := 1

/-- Outside of the core ball. -/
def cdOut : Set Θ := {y | cdRc ^ 2 < cdV y}

/-- Bound of `∫_{cdOut} ‖G‖^{2m}` for `m ≥ 10`. -/
def cdTail (m : ℕ) : ℝ :=
  if m < 16 then cdShat ^ (2 * (m - 10)) * cdX10 else cdShat ^ (2 * (m - 16)) * cdX16

end GwPaper.Cr
