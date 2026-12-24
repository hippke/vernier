-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# GwPaper.Pn: shared definitions for the necessity half of the sensitivity law `D² ∝ T √N` of incoherent sums

Sub-part Pn of group Pm (paper, Sect. 3.1: "doubling the summed segment
count `L/T` raises `D²` by `√2`", and the law `D² ∝ T N^(1/2)` behind the "twelfth root").
The sufficiency half (a threshold test on the sum detects every source with `D² ≤ 0.24 g T (1-m) √N / 140`) is
`GwPaper.Pm.incoherent_detects_paper` (file `PmSqrtLaw.lean`). Pn proves the converse: no test on the incoherent sum (indeed no
test that only uses the squared data components, e.g. any statistic of the segment powers) reaches power `0.9` at level `0.01`
once `D² ≥ 0.24 g T (1-m) √N / 5.8`.

Model (as in `PmDefs`): noise `x ~ gaussPi k` (`k` iid `N(0,1)` components), signal = mean vector `a`, observed data `x + a`;
the incoherent sum of `N` segment powers is `sumSq a x = Σ_j (x_j + a_j)²` with `k = 4N`, noncentrality `Σ a_j² = N ν`.

Method (Ingster-type second-moment bound, no CLT, no Neyman-Pearson):
1. A test that only sees the squared components is invariant under coordinate sign flips of the data (`IsFlipInv`), so its
   power at mean `a` equals its power under the mixture over the `2^k` sign patterns `ε a`, a product measure with density
   `flipDens a y = Π_j cosh(a_j y_j) e^{-a_j²/2}` with respect to `gaussPi k` (finite-dimensional Cameron-Martin formula).
2. `∫ flipDens = 1`, `∫ flipDens² = Π_j cosh(a_j²) ≤ exp(Σ_j a_j⁴ / 2)`.
3. Cauchy-Schwarz: power `≤ α + √((∫ flipDens² - 1) α)` for every test of level `α`.
4. For the sum, the law of `sumSq a` depends on `Σ a_j²` only (rotation invariance of the standard Gaussian, reflection
   mapping `a` to the spread vector `(√(Λ/k), ..., √(Λ/k))`), so `Σ a_j⁴` may be replaced by `Λ²/k`.
All definitions below are complete (no sorry).
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

/-- Density (w.r.t. `gaussPi k`) of the uniform mixture over sign patterns `ε ∈ {±1}^k` of the shifted Gaussians
`N(ε a, I)`: `Π_j cosh(a_j y_j) e^{-a_j²/2}`. -/
def flipDens {k : ℕ} (a : Fin k → ℝ) (y : Fin k → ℝ) : ℝ :=
  ∏ j, Real.cosh (a j * y j) * Real.exp (-(a j) ^ 2 / 2)

/-- A set of data vectors is invariant under every coordinate sign flip `y ↦ (ε_j y_j)_j`, `ε_j ∈ {1, -1}`. Every event
defined through the squared components `y_j²` (in particular through the segment powers or their sum) has this property. -/
def IsFlipInv {k : ℕ} (E : Set (Fin k → ℝ)) : Prop :=
  ∀ ε : Fin k → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) → ∀ y, (fun j => ε j * y j) ∈ E ↔ y ∈ E

/-- The set `{±1}^k` of sign patterns, as a finset of real vectors. -/
def signPats (k : ℕ) : Finset (Fin k → ℝ) := Fintype.piFinset fun _ : Fin k => ({1, -1} : Finset ℝ)

/-- A source at depth `D` (per-segment noncentrality `ν = ρ²(T)(1-m)`, Sect. 2.1 model) is detectable at level `α` and power
`β` by some test on the incoherent sum of `N` segment statistics (`4N` Gaussian components): there is a measurable rejection
region `B ⊆ ℝ` for the sum with false-alarm probability `≤ α` and detection probability `≥ β` for every signal vector of
total noncentrality `N ν`. -/
def detectableOnSum (N : ℕ) (α β g T m D : ℝ) : Prop :=
  ∃ B : Set ℝ, MeasurableSet B ∧ gaussPi (4 * N) {x | sumSq 0 x ∈ B} ≤ ENNReal.ofReal α ∧
    ∀ a : Fin (4 * N) → ℝ, ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)) →
      ENNReal.ofReal β ≤ gaussPi (4 * N) {x | sumSq a x ∈ B}

/-- Reach of incoherent sums of `N` segments: the supremum of `D²` over the depths `D > 0` detectable on the sum at
level `α` and power `β`. -/
def reachD2 (N : ℕ) (α β g T m : ℝ) : ℝ :=
  sSup {D2 : ℝ | ∃ D : ℝ, 0 < D ∧ D ^ 2 = D2 ∧ detectableOnSum N α β g T m D}

end GwPaper.Pm
