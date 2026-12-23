-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs
import GwExponent.Streaming.Defs

/-!
# Part Yo: the sign-bit reduction (Gaussian data and one sign bit per sample), shared definitions

Sources: `ONE_BIT.md` (clipped kernel, chi-square/KL/Pinsker, converse by signs of
Gaussians, timeout cap), `BOOLEAN.md` (the Boolean chirp problem, the label side: off-grid labels, random cubic-phase
shifts, coin rounding), `CONVERSE.md` (sign-pair synthesis, not formalised here). Design report:
the design report.

Definitions only; no hypothesis is hidden in a definition.

* **Signs to Gaussian (ONE_BIT sect. "From B observations to simulated G observations").**
  `clipL L y = clip(y, -L, L)`; `kerDens L b y = 1 + u clip(y,-L,L)/L` with `u = sgn b = ±1`;
  `clipKer L b` = the law with density `φ(y) (1 + u clip(y,-L,L)/L)` (written as a density with respect to
  `N(0,1) = gaussianReal 0 1`); `simKer L x` = the product of the kernels over the coordinates (one real output per
  sign, independently); `simTest L g x = ∫ g d(simKer L x)` = acceptance probability of the Gaussian-side test `g`
  run on the simulated data, as a function of the sign vector `x` (a randomised sign-side test).
  `simDens L a y = ∏ⱼ (1 + aⱼ clip(yⱼ))` and `gDens μ y = ∏ⱼ exp(μⱼ yⱼ - μⱼ²/2)` are the densities, with respect to
  `N(0, I)`, of the simulated law (sign means `L aⱼ`) and of `N(μ, I)`.
  Error: `yoS L μ = 2(e-2) ∑ μⱼ⁴ + 8 e^{-L²/2}/L² ∑ μⱼ²`, `yoErr1 L μ = ½ √(exp(2 yoS) - 1)`.
* **Gaussian to signs (ONE_BIT sect. "Converse").** `signVec y = (1[yⱼ > 0])ⱼ`; `gSignMean c = 2 P(N(c,1) > 0) - 1`
  (`= 2Φ(c) - 1`); `yoErr2 μ = ½ √(exp(π²/108 ∑ μⱼ⁶) - 1)`; `chiProd a b = ∏ⱼ (1 + (aⱼ - bⱼ)²/(1 - bⱼ²))`
  (`= 1 + χ²(prodLaw a ‖ prodLaw b)`).
* **Chirp instances (BOOLEAN.md).** `yoChirpErr1`, `yoChirpErr2` (explicit errors at sign amplitude `h`, clip level
  `L`, `n = m³`), the parameter choices `yoH a m = (log n)^a`, `yoL m = 2 √(log n)`.
* **Real labels and random shifts (BOOLEAN.md "Boolean test to continuous").** `cphaseR`, `chirpMeanR` (the chirp
  means at a real label `θ ∈ ℝ³`), `labelR` (the embedding of the integer grid), `yoLabelErr h r`,
  `rotC m s` (rotation of every complex sample `(y_{l,0}, y_{l,1})` by the cubic phase `cphaseR m s l`),
  `shiftTest m ν g` (the test `g` run on data rotated by a random shift `s ~ ν`), `cubeR c r` (sup-norm cube).
* **Cost cap (ONE_BIT sect. "Digital costs").** `capTest a W K` = acceptance `a` if the cost `W ≤ K`, alarm otherwise.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-! ### Signs to Gaussian: the clipped kernel -/

/-- `clip(y, -L, L)`. -/
noncomputable def clipL (L y : ℝ) : ℝ := max (-L) (min y L)

/-- Kernel density ratio `1 + u clip(y,-L,L)/L`, `u = sgn b`. -/
noncomputable def kerDens (L : ℝ) (b : Bool) (y : ℝ) : ℝ := 1 + sgn b * clipL L y / L

/-- The kernel: law with density `φ(y)(1 + u clip(y,-L,L)/L)` (density `kerDens` with respect to `N(0,1)`). -/
noncomputable def clipKer (L : ℝ) (b : Bool) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (kerDens L b y))

/-- The product kernel: given the sign vector `x`, independent outputs `Yⱼ ~ clipKer L (xⱼ)`. -/
noncomputable def simKer {ι : Type*} [Fintype ι] (L : ℝ) (x : ι → Bool) : Measure (ι → ℝ) :=
  Measure.pi (fun j => clipKer L (x j))

/-- Acceptance probability of the Gaussian-side test `g` on the simulated data, given the signs `x`. -/
noncomputable def simTest {ι : Type*} [Fintype ι] (L : ℝ) (g : (ι → ℝ) → ℝ) (x : ι → Bool) : ℝ :=
  ∫ y, g y ∂(simKer L x)

/-- Density of the simulated law (sign means `L aⱼ`) with respect to `N(0, I)`: `∏ⱼ (1 + aⱼ clip(yⱼ))`. -/
noncomputable def simDens {ι : Type*} [Fintype ι] (L : ℝ) (a : ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∏ j, (1 + a j * clipL L (y j))

/-- Density of `N(μ, I)` with respect to `N(0, I)`: `∏ⱼ exp(μⱼ yⱼ - μⱼ²/2)`. -/
noncomputable def gDens {ι : Type*} [Fintype ι] (μ : ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∏ j, Real.exp (μ j * y j - μ j ^ 2 / 2)

/-- `yoS L μ = 2(e-2) ∑ μⱼ⁴ + 8 e^{-L²/2}/L² ∑ μⱼ²`. -/
noncomputable def yoS {ι : Type*} [Fintype ι] (L : ℝ) (μ : ι → ℝ) : ℝ :=
  2 * (Real.exp 1 - 2) * ∑ j, μ j ^ 4 + 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 * ∑ j, μ j ^ 2

/-- Error of the signs-to-Gaussian simulation: `½ √(exp(2 yoS) - 1)`. -/
noncomputable def yoErr1 {ι : Type*} [Fintype ι] (L : ℝ) (μ : ι → ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (2 * yoS L μ) - 1)

/-! ### Gaussian to signs -/

/-- Signs of real data: bit `true` iff `yⱼ > 0`. -/
noncomputable def signVec {ι : Type*} (y : ι → ℝ) : ι → Bool := fun j => decide (0 < y j)

/-- Mean of the sign of `N(c, 1)`: `2 P(N(c,1) > 0) - 1 = 2Φ(c) - 1`. -/
noncomputable def gSignMean (c : ℝ) : ℝ := 2 * ((gaussianReal c 1) (Set.Ioi 0)).toReal - 1

/-- Error of the Gaussian-to-signs map: `½ √(exp(π²/108 ∑ μⱼ⁶) - 1)`. -/
noncomputable def yoErr2 {ι : Type*} [Fintype ι] (μ : ι → ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (Real.pi ^ 2 / 108 * ∑ j, μ j ^ 6) - 1)

/-- `1 + χ²(prodLaw a ‖ prodLaw b) = ∏ⱼ (1 + (aⱼ - bⱼ)²/(1 - bⱼ²))`. -/
noncomputable def chiProd {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∏ j, (1 + (a j - b j) ^ 2 / (1 - b j ^ 2))

/-! ### Chirp instances -/

/-- Explicit signs-to-Gaussian error for the Boolean chirp problem at sign amplitude `h`, clip level `L`:
`½ √(exp(2 (2(e-2) h⁴/(L⁴ m³) + 8 e^{-L²/2} h²/L⁴)) - 1)`. -/
noncomputable def yoChirpErr1 (m : ℕ) (h L : ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (2 * (2 * (Real.exp 1 - 2) * h ^ 4 / (L ^ 4 * (m : ℝ) ^ 3) +
    8 * Real.exp (-(L ^ 2) / 2) * h ^ 2 / L ^ 4)) - 1)

/-- Explicit Gaussian-to-signs error for the Boolean chirp problem: `½ √(exp(π²/108 h⁶/m⁶) - 1)`. -/
noncomputable def yoChirpErr2 (m : ℕ) (h : ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (Real.pi ^ 2 / 108 * h ^ 6 / (m : ℝ) ^ 6) - 1)

/-- Sign amplitude `h = (log n)^a`, `n = m³`. -/
noncomputable def yoH (a : ℝ) (m : ℕ) : ℝ := Real.log ((m : ℝ) ^ 3) ^ a

/-- Clip level `L = 2 √(log n)`, `n = m³` (so `e^{-L²/2} = n⁻²`). -/
noncomputable def yoL (m : ℕ) : ℝ := 2 * Real.sqrt (Real.log ((m : ℝ) ^ 3))

/-! ### Real labels, random shifts -/

/-- Phase at a real label `θ = (θ₁, θ₂, θ₃)`: `2π(θ₁ t + θ₂ t² + θ₃ t³)/16`. -/
noncomputable def cphaseR (m : ℕ) (θ : ℝ × ℝ × ℝ) (l : Fin (m ^ 3)) : ℝ :=
  2 * Real.pi * (θ.1 * ctime m l + θ.2.1 * ctime m l ^ 2 + θ.2.2 * ctime m l ^ 3) / 16

/-- Chirp sign means at a real label: `(h/√n)(cos φ, sin φ)`. -/
noncomputable def chirpMeanR (m : ℕ) (h : ℝ) (θ : ℝ × ℝ × ℝ) (j : CIdx m) : ℝ :=
  h / Real.sqrt ((m : ℝ) ^ 3) *
    (if j.2 = 0 then Real.cos (cphaseR m θ j.1) else Real.sin (cphaseR m θ j.1))

/-- The integer grid inside `ℝ³`. -/
def labelR {m : ℕ} (θ : Label m) : ℝ × ℝ × ℝ := ((θ.1 : ℝ), ((θ.2.1 : ℕ) : ℝ), ((θ.2.2 : ℕ) : ℝ))

/-- Label-continuity error: `½ √(exp(4/3 (7π/64)² h² r²) - 1)`. -/
noncomputable def yoLabelErr (h r : ℝ) : ℝ :=
  1 / 2 * Real.sqrt (Real.exp (4 / 3 * (7 * Real.pi / 64) ^ 2 * h ^ 2 * r ^ 2) - 1)

/-- Rotation of every complex sample `(y_{l,0}, y_{l,1})` by the angle `cphaseR m s l`. -/
noncomputable def rotC (m : ℕ) (s : ℝ × ℝ × ℝ) (y : CIdx m → ℝ) : CIdx m → ℝ := fun j =>
  if j.2 = 0 then
    Real.cos (cphaseR m s j.1) * y (j.1, 0) - Real.sin (cphaseR m s j.1) * y (j.1, 1)
  else
    Real.sin (cphaseR m s j.1) * y (j.1, 0) + Real.cos (cphaseR m s j.1) * y (j.1, 1)

/-- The test `g` run on the data rotated by a random shift `s ~ ν`. -/
noncomputable def shiftTest (m : ℕ) (ν : Measure (ℝ × ℝ × ℝ)) (g : (CIdx m → ℝ) → ℝ)
    (y : CIdx m → ℝ) : ℝ :=
  ∫ s, g (rotC m s y) ∂ν

/-- The closed sup-norm cube of radius `r` about `c`. -/
def cubeR (c : ℝ × ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  labelBox (c.1 - r) (c.2.1 - r) (c.2.2 - r) (2 * r) (2 * r) (2 * r)

/-! ### Cost cap -/

/-- Acceptance with alarm on timeout: `a ω` if the cost `W ω ≤ K`, otherwise `1`. -/
noncomputable def capTest {Ω : Type*} (a W : Ω → ℝ) (K : ℝ) (ω : Ω) : ℝ :=
  if W ω ≤ K then a ω else 1

end GwExponent.Algebra
