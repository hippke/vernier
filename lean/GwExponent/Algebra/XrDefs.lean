-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Part Xr: true false-alarm probabilities for Gaussian quadratic forms (shared definitions)

Source: `G1RC.md` (Lemma RC), `G1CORNER.md` (margin lemma, Anderson for NSD tests),
`G1CLASS_S.md` (Anderson reduction, dichotomy at the tilt cap), objects of `CROSSCORR.md` sect. 2.
Design report: the design report.

Definitions only, fully defined, no hypothesis hidden in them.

## Product layer (eigenbasis; the main layer of part Xr)
Coordinates `z : ι → ℝ` over a finite index type, null law `gNull ι = N(0, I)` (product of `gaussianReal 0 1`,
`GaussDefs.lean`), signal `m : ι → ℝ` (the signal in the eigenbasis), law `gShift m` of `z + m`.
A spectrum `a : ι → ℝ` (the eigenvalues of a real symmetric matrix `A`, any signs).
* `xrY a z = ∑ aᵢ (zᵢ² - 1)`: the centred statistic `xᵀAx - tr A` in the eigenbasis.
* `xrP0 a η = P₀(η ≤ Y)` (the TRUE null false-alarm probability `p`), `xrPm a m η = P_m(η ≤ Y)`.
* Positive-part signal quantities (after the Anderson reduction only `A⁺` matters):
  `xrD a m = ∑ (aᵢ)₊ mᵢ² = μᵀA⁺μ` (= `d`), `xrW a m = ∑ (aᵢ)₊² mᵢ² = μᵀ(A⁺)²μ` (= `w`),
  `xrF2 a = ‖A⁺‖_F²`, `xrF4 a = ‖(A⁺)²‖_F²`; `xrMask a m` keeps the signal on the coordinates with `aᵢ > 0`.
* Cumulants (valid where `2 t aᵢ < 1` for all `i`): `xrCgf a t = Λ(t) = ln E₀ e^{tY}`,
  `xrCgfD a t = Λ'(t)`, `xrRate a t = I(t) = tΛ'(t) - Λ(t)`, `xrSig2 a t = Λ''(t) = σ_t²`,
  `xrPhi a m t = ∑ t aᵢ mᵢ²/(1 - 2taᵢ)` (signal term of the noncentral MGF), and the tilted law
  `xrTilt a t = e^{tY - Λ(t)} · P₀`.
* Scalar functions: `xrF u = u/(2(1-u)) + ½ ln(1-u)` (so `I(t) = ∑ xrF(2taᵢ)`), `xrG u = u²/(2(1-u)²)`
  (so `t²σ_t² = ∑ xrG(2taᵢ)`), `xrB u = -u/2 - ½ ln(1-u)` (cumulant of `b(w²-1)` at `u = 2λb`),
  `xrTail y = P(N(0,1) ≥ y)`.
* `xrDtrue L = 9216 · exp(80 √L)`: the alarm factor of the elementary reverse-Chernoff route
  (`L = ln(1/p)`).

## Matrix layer (data space `Sp d`, null law `γ d`)
* `xrSpecMat b c = ∑ᵢ cᵢ bᵢ bᵢᵀ` for an orthonormal basis `b` of `Sp d`;
  `xrPosMat A hA = A⁺`, `xrPosSqMat A hA = (A⁺)²` (eigen-decomposition of the symmetric `A`).
* `xrNullTailM A η = P_{γ d}(η ≤ xᵀAx - tr A)`, `xrSigTailM A η s = P_{γ d}(η ≤ (x+s)ᵀA(x+s) - tr A)`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

section Product

variable {ι : Type*} [Fintype ι]

/-- The centred quadratic statistic in the eigenbasis: `Y = ∑ aᵢ (zᵢ² - 1)`. -/
def xrY (a z : ι → ℝ) : ℝ := ∑ i, a i * (z i ^ 2 - 1)

/-- The true null false-alarm probability `p = P₀(η ≤ Y)`. -/
noncomputable def xrP0 (a : ι → ℝ) (η : ℝ) : ℝ := gProb (gNull ι) {z | η ≤ xrY a z}

/-- The detection probability under the signal `m`: `P_m(η ≤ Y) = P(η ≤ Y(z + m))`. -/
noncomputable def xrPm (a m : ι → ℝ) (η : ℝ) : ℝ := gProb (gShift m) {z | η ≤ xrY a z}

/-- The signal restricted to the coordinates with positive coefficient. -/
noncomputable def xrMask (a m : ι → ℝ) : ι → ℝ := fun i => if 0 < a i then m i else 0

/-- `d = μᵀ A⁺ μ = ∑ (aᵢ)₊ mᵢ²`. -/
noncomputable def xrD (a m : ι → ℝ) : ℝ := ∑ i, max (a i) 0 * m i ^ 2

/-- `w = μᵀ (A⁺)² μ = ∑ (aᵢ)₊² mᵢ²`. -/
noncomputable def xrW (a m : ι → ℝ) : ℝ := ∑ i, max (a i) 0 ^ 2 * m i ^ 2

/-- `‖A⁺‖_F² = ∑ (aᵢ)₊²`. -/
noncomputable def xrF2 (a : ι → ℝ) : ℝ := ∑ i, max (a i) 0 ^ 2

/-- `‖(A⁺)²‖_F² = ∑ (aᵢ)₊⁴`. -/
noncomputable def xrF4 (a : ι → ℝ) : ℝ := ∑ i, max (a i) 0 ^ 4

/-- The cumulant generating function `Λ(t) = ∑ (-t aᵢ - ½ ln(1 - 2 t aᵢ))` (meaningful for `2taᵢ < 1`). -/
noncomputable def xrCgf (a : ι → ℝ) (t : ℝ) : ℝ := ∑ i, (-(t * a i) - Real.log (1 - 2 * t * a i) / 2)

/-- `Λ'(t) = ∑ 2 t aᵢ² / (1 - 2 t aᵢ)` (the mean of `Y` under the tilt `t`). -/
noncomputable def xrCgfD (a : ι → ℝ) (t : ℝ) : ℝ := ∑ i, 2 * t * a i ^ 2 / (1 - 2 * t * a i)

/-- The rate `I(t) = t Λ'(t) - Λ(t)`. -/
noncomputable def xrRate (a : ι → ℝ) (t : ℝ) : ℝ := t * xrCgfD a t - xrCgf a t

/-- The tilted variance `σ_t² = Λ''(t) = ∑ 2 bᵢ²`, `bᵢ = aᵢ/(1 - 2taᵢ)`. -/
noncomputable def xrSig2 (a : ι → ℝ) (t : ℝ) : ℝ := ∑ i, 2 * (a i / (1 - 2 * t * a i)) ^ 2

/-- Signal term of the noncentral MGF: `φ(t) = ∑ t aᵢ mᵢ² / (1 - 2 t aᵢ)`. -/
noncomputable def xrPhi (a m : ι → ℝ) (t : ℝ) : ℝ := ∑ i, t * a i * m i ^ 2 / (1 - 2 * t * a i)

/-- The tilted law `dP_t = e^{tY - Λ(t)} dP₀`. -/
noncomputable def xrTilt (a : ι → ℝ) (t : ℝ) : Measure (ι → ℝ) :=
  (gNull ι).withDensity (fun z => ENNReal.ofReal (Real.exp (t * xrY a z - xrCgf a t)))

end Product

/-- Rate summand: `I(t) = ∑ xrF (2 t aᵢ)`. -/
noncomputable def xrF (u : ℝ) : ℝ := u / (2 * (1 - u)) + Real.log (1 - u) / 2

/-- Tilted-variance summand: `t² σ_t² = ∑ xrG (2 t aᵢ)`. -/
noncomputable def xrG (u : ℝ) : ℝ := u ^ 2 / (2 * (1 - u) ^ 2)

/-- Cumulant of `b (w² - 1)` at `u = 2 λ b`: `ln E e^{λ b (w²-1)} = xrB (2 λ b)`. -/
noncomputable def xrB (u : ℝ) : ℝ := -(u / 2) - Real.log (1 - u) / 2

/-- The standard Gaussian upper tail `Φ̄(y) = P(N(0,1) ≥ y)`. -/
noncomputable def xrTail (y : ℝ) : ℝ := (gaussianReal 0 1 (Set.Ici y)).toReal

/-- The alarm factor of the elementary route, `9216 · exp(80 √L)` with `L = ln(1/p)`. -/
noncomputable def xrDtrue (L : ℝ) : ℝ := 9216 * Real.exp (80 * Real.sqrt L)

section Matrix

variable {d : ℕ}

/-- `∑ᵢ cᵢ bᵢ bᵢᵀ` for an orthonormal basis `b` of `ℝ^d`. -/
noncomputable def xrSpecMat (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∑ i, c i * b i j * b i k

/-- The positive part `A⁺` of a symmetric matrix (eigen-decomposition). -/
noncomputable def xrPosMat (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  xrSpecMat hA.eigenvectorBasis (fun i => max (hA.eigenvalues i) 0)

/-- The square `(A⁺)²` of the positive part. -/
noncomputable def xrPosSqMat (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  xrSpecMat hA.eigenvectorBasis (fun i => max (hA.eigenvalues i) 0 ^ 2)

/-- The null false-alarm probability of the test `xᵀAx - tr A ≥ η` on `γ d`. -/
noncomputable def xrNullTailM (A : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) : ℝ :=
  (γ d {x | η ≤ qf A x - A.trace}).toReal

/-- The detection probability of the same test with signal `s`. -/
noncomputable def xrSigTailM (A : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (s : Sp d) : ℝ :=
  (γ d {x | η ≤ qf A (x + s) - A.trace}).toReal

end Matrix

end GwExponent.Algebra
