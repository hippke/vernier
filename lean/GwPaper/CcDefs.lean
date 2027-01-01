-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cc: shared definitions of the radial Laguerre-Mehler chaos bound (no sorry)

Source: the U5 correlated-field notes, Lemma I2, Lemma I4.

Notation used in every Cc file: `w(x) = x e^{-x}` on `(0, ∞)` (the Gamma(2) density; `x = 2F/2`), `L_m = lagL m`
(generalised Laguerre `L_m^{(1)}`, `∫ L_m L_n w = δ_{mn} (m+1)`), `H(x) = h(2x)` (the radial function in the
`x` variable; `chaosCoef h m = ccCoef (fun x => h (2 * x)) m ^ 2 / (m + 1)` holds by `rfl`).

* `ccGam2`: the Gamma(2) law `w(x) dx` on `(0, ∞)` (a probability measure).
* `ccCoef H m = ∫ H L_m w` (unnormalised Laguerre coefficient), `ccProj H N = Σ_{m ≤ N} ccCoef H m/(m+1) L_m`
  (orthogonal projection of `H` onto polynomials of degree `≤ N` in `L²(w)`).
* `ccSqW = √w`, `ccPhi m = L_m √w / √(m+1)`: orthonormal family in `L²((0,∞), dx)` (Hilbert-basis route to Parseval).
* `ccLagP m y = Σ_k C(m+1, m-k) y^k / k!` (so `lagL m x = ccLagP m (-x)`; generating function
  `Σ_m ccLagP m y t^m = e^{y t/(1-t)}/(1-t)²`).
* `ccCanon g`, `ccPair g`: the canonical correlated pair `(Z, Rcov(g)ᵀ Z + √(1-|g|²) W)` with `Z, W` iid `eta4`
  (the law of `(U, U')` in `cc_pair_cov_le`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The Gamma(2) law `x e^{-x} dx` on `(0, ∞)`. -/
def ccGam2 : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (x * Real.exp (-x)))

/-- Unnormalised Laguerre coefficient `∫_0^∞ H(x) L_m(x) x e^{-x} dx`. -/
def ccCoef (H : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), H x * lagL m x * x * Real.exp (-x)

/-- Orthogonal projection of `H` onto `span {L_0, …, L_N}` in `L²(x e^{-x} dx)`. -/
def ccProj (H : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ccCoef H m / ((m : ℝ) + 1) * lagL m x

/-- `√(x e^{-x})`. -/
def ccSqW (x : ℝ) : ℝ := Real.sqrt (x * Real.exp (-x))

/-- Orthonormal Laguerre functions on `(0, ∞)` with Lebesgue measure: `L_m(x) √(x e^{-x}) / √(m+1)`. -/
def ccPhi (m : ℕ) (x : ℝ) : ℝ := lagL m x * ccSqW x / Real.sqrt ((m : ℝ) + 1)

/-- `P_m(y) = Σ_{k ≤ m} C(m+1, m-k) y^k / k!`; `lagL m x = ccLagP m (-x)`. -/
def ccLagP (m : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (m - k) : ℝ) * y ^ k / (k.factorial : ℝ)

/-- Canonical correlated pair: `(z, w) ↦ (z, Rcov(g)ᵀ z + √(1-|g|²) w)`. -/
def ccCanon (g : ℂ) (p : V4 × V4) : V4 × V4 :=
  (p.1, (Rcov g).transpose.mulVec p.1 + Real.sqrt (1 - ‖g‖ ^ 2) • p.2)

/-- Law of the canonical correlated pair (`Z, W` iid standard normal on `ℝ⁴`). -/
def ccPair (g : ℂ) : Measure (V4 × V4) := (eta4.prod eta4).map (ccCanon g)

end GwPaper.Cr
