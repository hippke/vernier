-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.SgDefs
import GwQ2.Model
import GwQ6.Garble

/-!
# Op: the physical orientation prior — shared definitions (fully defined, no sorry)

Assessment, package table and paper wording: the design notes of part Op.

## The physical amplitude (idealised network response `M ∝ I`, the convention behind `g(c)`)
Plus/cross amplitudes at unit depth scale `A₊ = (1+μ²)/(2√0.8)`, `A× = μ/√0.8`, `μ = cos ι ∈ [-1,1]`, so that
`A₊² + A×² = g(μ) = [(1+μ²)²/4 + μ²]/0.8` (`GwQ1.gOrient`, unit mean for `|μ|` uniform).
With polarisation angle `ψ` and initial phase `φ` the four F-statistic (JKS) amplitudes are
`A¹ = A₊ cos2ψ cosφ − A× sin2ψ sinφ`, `A² = A₊ sin2ψ cosφ + A× cos2ψ sinφ`,
`A³ = −A₊ cos2ψ sinφ − A× sin2ψ cosφ`, `A⁴ = −A₊ sin2ψ sinφ + A× cos2ψ cosφ`.
`ampPhys μ ψ φ` lists them in the coordinate order of `CrDefs`/`SgDefs` (`Re z₁, Im z₁, Re z₂, Im z₂`):
`(A¹, −A³, A², −A⁴)`, i.e. `z = e^{iφ} R(2ψ) (A₊, −i A×)` (`z₁` = channel of the antenna pattern `a`, `z₂` of `b`).

Physical prior at orientation `c = |cos ι| ∈ [0,1]` (`physPrior c`): the sign of `cos ι` uniform on `{±1}`,
`ψ` and `φ` uniform on `[0, 2π)` (independent). With `c ~ U[0,1]` this is the paper's population
(`cos ι` uniform on `[-1,1]`, `ψ`, `φ₀` uniform). `‖ampPhys μ ψ φ‖² = g(μ)`, so `physPrior c` lives on the same sphere
`|A|² = g(c)` as the isotropic prior `GwQ7.isoPrior 4 (g c)` of Cr/Ik/Sg, but on a 2-torus of it.

## Circular coordinates (used for the raw-data / Theorem S2 part)
`y_R = (y₁ + i y₂)/√2`, `y_L = (y₁ − i y₂)/√2` (`y₁ = y 0 + i y 1`, `y₂ = y 2 + i y 3`):
`circR y = |y_R|²`, `circL y = |y_L|²` (an orthogonal change of coordinates: `circR + circL = |y|²`).
For `A = ampPhys μ ψ φ`: `|A_R|² = aR2 μ = (1+μ)⁴/6.4`, `|A_L|² = aL2 μ = (1−μ)⁴/6.4` and the phases of `A_R`, `A_L`
are `φ + 2ψ`, `φ − 2ψ` (uniform and independent on the torus). Hence the mixture likelihood ratio of the torus at
signed `μ` and scale `s` is the PRODUCT `ell2 (s² aR2 μ) (circR y) · ell2 (s² aL2 μ) (circL y)` of two
two-dimensional radial ratios `ell2 λ u = e^{-λ/2} I₀(√(λu))` (checked at 50 digits).

## Models
* `cellNull`, `cellAlt`: independent cells observing the 4-vector `Y_i = Z_i (+ A)`; `twoFvec` = their 2F values.
* `physPopLaw`, `physPower`: Cr's correlated 2F-field model (`GwPaper.Cr`) with the physical prior instead of the
  isotropic one.
* `priorPhysGW`, `popPowerPhysGW`: Sg's network-sample model (`GwPaper.Sg`) with the physical prior.
* `Prof2`, `prodCap`, `mass2`, `sq2`, `en2`, `EdgePhysQ`, `EdgePhysValid`, `S2PhysCertAt`: the product-cap certificate
  interface for Theorem S2 under the physical prior (the certificates themselves are NOT designed in this pass).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

abbrev V4 : Type := Fin 4 → ℝ

/-! ## The physical amplitude and prior -/

/-- Plus amplitude at unit depth scale: `(1+μ²)/(2√0.8)`. -/
def aPlus (μ : ℝ) : ℝ := (1 + μ ^ 2) / 2 / Real.sqrt (8 / 10)

/-- Cross amplitude at unit depth scale: `μ/√0.8`. -/
def aCross (μ : ℝ) : ℝ := μ / Real.sqrt (8 / 10)

/-- The four F-statistic amplitudes `(A¹, −A³, A², −A⁴)` of a source with `cos ι = μ`, polarisation angle `ψ`,
initial phase `φ` (coordinates `Re z₁, Im z₁, Re z₂, Im z₂`). -/
def ampPhys (μ ψ φ : ℝ) : V4 := ![
  aPlus μ * Real.cos (2 * ψ) * Real.cos φ - aCross μ * Real.sin (2 * ψ) * Real.sin φ,
  aPlus μ * Real.cos (2 * ψ) * Real.sin φ + aCross μ * Real.sin (2 * ψ) * Real.cos φ,
  aPlus μ * Real.sin (2 * ψ) * Real.cos φ + aCross μ * Real.cos (2 * ψ) * Real.sin φ,
  aPlus μ * Real.sin (2 * ψ) * Real.sin φ - aCross μ * Real.cos (2 * ψ) * Real.cos φ]

/-- Uniform law of an angle on `[0, 2π)`. -/
def unifAng : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ico 0 (2 * π))

/-- Torus law at signed `μ`: `ψ, φ` independent uniform. -/
def torus (μ : ℝ) : Measure V4 := (unifAng.prod unifAng).map (fun p : ℝ × ℝ => ampPhys μ p.1 p.2)

/-- Uniform sign of `cos ι`. -/
def unifSign : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- Law of (sign of `cos ι`, `ψ`, `φ`). -/
def physDir : Measure (Bool × ℝ × ℝ) := unifSign.prod (unifAng.prod unifAng)

/-- Signed inclination cosine. -/
def sgn (b : Bool) (c : ℝ) : ℝ := if b then c else -c

/-- Physical amplitude (unit depth scale) at `c = |cos ι|` and direction parameters `q = (sign, ψ, φ)`. -/
def physAmp (c : ℝ) (q : Bool × ℝ × ℝ) : V4 := ampPhys (sgn q.1 c) q.2.1 q.2.2

/-- **Physical orientation prior** at `c = |cos ι|` (unit depth scale, `|A|² = g(c)`). -/
def physPrior (c : ℝ) : Measure V4 := physDir.map (physAmp c)

/-! ## Independent cells observing 4-vectors -/

/-- Standard normal law on `ℝ⁴`. -/
def stdG4 : Measure V4 := Measure.pi fun _ => gaussianReal 0 1

/-- Null law of `n` cells: iid standard normal 4-vectors. -/
def cellNull (n : ℕ) : Measure (Fin n → V4) := Measure.pi fun _ => stdG4

/-- Uniform law of `c` on `[0,1]`. -/
def unifC : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Planting map: cell `u` receives the physical amplitude at depth `D`
(`|A|² = λ(D,c) = R(D) g(c)`, `GwQ1.lamOf`). -/
def plantMap (n : ℕ) (u : Fin n) (D : ℝ) (q : (ℝ × Bool × ℝ × ℝ) × (Fin n → V4)) : Fin n → V4 :=
  Function.update q.2 u (q.2 u + Real.sqrt (GwQ1.Rdepth D) • physAmp q.1.1 q.1.2)

/-- Alternative law of `n` cells: a uniformly random cell carries a source of the physical population at depth `D`. -/
def cellAlt (n : ℕ) (D : ℝ) : Measure (Fin n → V4) :=
  (n : ℝ≥0∞)⁻¹ • ∑ u : Fin n, ((unifC.prod physDir).prod (cellNull n)).map (plantMap n u D)

/-- `2F = |y|²` of one cell. -/
def twoF4 (y : V4) : ℝ := ∑ k, y k ^ 2

/-- The vector of 2F values of the cells. -/
def twoFvec (n : ℕ) (y : Fin n → V4) : Fin n → ℝ := fun i => twoF4 (y i)

/-! ## Cr's correlated 2F field with the physical prior -/

/-- Real 4x4 form of the `SU(2)` matrix `[[z₁, −z̄₂], [z₂, z̄₁]]`, `z₁ = a 0 + i a 1`, `z₂ = a 2 + i a 3`
(coordinates `Re w₁, Im w₁, Re w₂, Im w₂`). For `|a| = 1` it is orthogonal, complex linear (commutes with every
`Cr.Rcov g`) and maps `e₀` to `a`. -/
def suMat (a : V4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a 0, -a 1, -a 2, -a 3; a 1, a 0, a 3, -a 2; a 2, -a 3, a 0, a 1; a 3, a 2, -a 1, a 0]

/-- Population law of Cr's observation (2F field on `Kbox`) under the physical prior at depth `D`. -/
def physPopLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Cr.Θ → Ω → Cr.V4) (D : ℝ) :
    Measure Cr.Obs :=
  (Cr.unifC.prod (Cr.unifK.prod (physDir.prod P))).map
    (fun q : ℝ × Cr.Θ × (Bool × ℝ × ℝ) × Ω =>
      Cr.obs1 X q.2.1 (Real.sqrt (GwQ1.Rdepth D) • physAmp q.1 q.2.2.1) q.2.2.2)

/-- Population power of a test of the 2F field under the physical prior. -/
def physPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Cr.Θ → Ω → Cr.V4) (D : ℝ)
    (ψ : Cr.Obs → ℝ) : ℝ :=
  ∫ y, ψ y ∂(physPopLaw P X D)

/-! ## Circular coordinates and two-dimensional radial functions -/

/-- `|y_R|²`, `y_R = (y₁ + i y₂)/√2`. -/
def circR (y : V4) : ℝ := ((y 0 - y 3) ^ 2 + (y 1 + y 2) ^ 2) / 2

/-- `|y_L|²`, `y_L = (y₁ − i y₂)/√2`. -/
def circL (y : V4) : ℝ := ((y 0 + y 3) ^ 2 + (y 1 - y 2) ^ 2) / 2

/-- Right-circular power of the physical amplitude: `(1+μ)⁴/6.4`. -/
def aR2 (μ : ℝ) : ℝ := (1 + μ) ^ 4 / (64 / 10)

/-- Left-circular power of the physical amplitude: `(1−μ)⁴/6.4`. -/
def aL2 (μ : ℝ) : ℝ := (1 - μ) ^ 4 / (64 / 10)

/-- Modified Bessel function `I₀(x) = Σ_k (x/2)^{2k}/(k!)²`. -/
def besI0 (x : ℝ) : ℝ := ∑' k : ℕ, (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)

/-- Two-dimensional radial mixture likelihood ratio `e^{-λ/2} I₀(√(λu)) = e^{-λ/2} Σ_k (λu/4)^k/(k!)²`
(uniform phase, `|a|² = λ`, observed squared modulus `u`). -/
def ell2 (lam u : ℝ) : ℝ :=
  Real.exp (-lam / 2) * ∑' k : ℕ, (lam * u / 4) ^ k / ((k.factorial : ℝ) ^ 2)

/-- χ²₂ density `e^{-u/2}/2`. -/
def rho2 (u : ℝ) : ℝ := Real.exp (-u / 2) / 2

/-- Mass `E[H(U)]`, `U ~ χ²₂`. -/
def mass2 (H : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), H u * rho2 u

/-- Second moment `E[H(U)²]`, `U ~ χ²₂`. -/
def sq2 (H : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), H u ^ 2 * rho2 u

/-- Gradient energy of `x ↦ H(|x|²)` on `ℝ²` under `N(0, I₂)`: `E[4U H'(U)²]`. -/
def en2 (H : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), 4 * u * deriv H u ^ 2 * rho2 u

/-- Admissible two-dimensional cap profile below `ell2 λ`. -/
structure Prof2 (lam : ℝ) (H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 H
  nonneg : ∀ u, 0 ≤ H u
  bdd : ∃ B, ∀ u, H u ≤ B
  gbdd : ∃ B, ∀ u, 0 ≤ u → u * deriv H u ^ 2 ≤ B
  le_ell : ∀ u, 0 ≤ u → H u ≤ ell2 lam u

/-- Symmetrised product cap `[H₁(|y_R|²) H₂(|y_L|²) + H₂(|y_R|²) H₁(|y_L|²)]/2`. -/
def prodCap (H1 H2 : ℝ → ℝ) (y : V4) : ℝ :=
  (H1 (circR y) * H2 (circL y) + H2 (circR y) * H1 (circL y)) / 2

/-! ## Sg's network-sample model with the physical prior -/

/-- Physical amplitude prior at depth `D` in Sg's model (amplitude scaled by `1/D`, as `Sg.priorGW`). -/
def priorPhysGW (D c : ℝ) : Measure V4 := GWCeiling.Q12.depthPrior physPrior D c

/-- Population power of a transcript test under the physical prior (Sg's model otherwise unchanged). -/
def popPowerPhysGW (S : ℕ) {N : ℕ} (dd : GwQ7.Design Sg.Coord N) (φ : (Fin N → ℝ) → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ c in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (GWCeiling.Q11.mixPower dd (Sg.wtBox S) Sg.uGW (priorPhysGW D c) φ)

/-- Right-circular noncentrality after `mb` instants at depth `D`: `εInst · mb · aR2 c / D²`. -/
def lamRGW (mb : ℕ) (D c : ℝ) : ℝ := Sg.epsInst * mb * aR2 c / D ^ 2

/-- Left-circular noncentrality after `mb` instants at depth `D`: `εInst · mb · aL2 c / D²`. -/
def lamLGW (mb : ℕ) (D c : ℝ) : ℝ := Sg.epsInst * mb * aL2 c / D ^ 2

/-- One active edge of a physical-prior Theorem S2 certificate (rational data): ranges of the two circular
noncentralities on its bin, lower bounds `mR, mL` of the profile masses, upper bounds `sR, sL` of their second
moments and `eR, eL` of their energies, tangent knot `p0`, frame constant `cF`, claimed coefficients `u`, `sAct`. -/
structure EdgePhysQ where
  lamRLo : ℚ
  lamRHi : ℚ
  lamLLo : ℚ
  lamLHi : ℚ
  mR : ℚ
  mL : ℚ
  sR : ℚ
  sL : ℚ
  eR : ℚ
  eL : ℚ
  p0 : ℚ
  cF : ℚ
  u : ℚ
  sAct : ℚ
  deriving DecidableEq, Repr

/-- Real meaning of a physical edge: for every pair of circular noncentralities in its box either the trivial
branch holds, or there are admissible profiles below `ell2 λR`, `ell2 λL` with the stated mass / second-moment /
energy bounds, and the product cap (mass `mR mL`, energy `≤ eR sL + sR eL`) gives the claimed coefficients. -/
def EdgePhysValid (e : EdgePhysQ) : Prop :=
  ∀ lamR ∈ Set.Icc (e.lamRLo : ℝ) e.lamRHi, ∀ lamL ∈ Set.Icc (e.lamLLo : ℝ) e.lamLHi,
    ((e.u : ℝ) ≤ 0 ∧ (e.u : ℝ) + e.sAct ≤ 0) ∨
    ((0 : ℝ) ≤ e.mR ∧ (0 : ℝ) ≤ e.mL ∧ (0 : ℝ) ≤ e.sR ∧ (0 : ℝ) ≤ e.sL ∧ (0 : ℝ) ≤ e.eR ∧ (0 : ℝ) ≤ e.eL ∧
      (0 : ℝ) < e.p0 ∧ (e.p0 : ℝ) < 1 ∧
      (∃ H1 H2 : ℝ → ℝ, Prof2 lamR H1 ∧ Prof2 lamL H2 ∧
        (e.mR : ℝ) ≤ mass2 H1 ∧ (e.mL : ℝ) ≤ mass2 H2 ∧ sq2 H1 ≤ e.sR ∧ sq2 H2 ≤ e.sL ∧
        en2 H1 ≤ e.eR ∧ en2 H2 ≤ e.eL) ∧
      (let H0 : ℝ := (e.mR : ℝ) * e.mL
       let E : ℝ := (e.eR : ℝ) * e.sL + (e.sR : ℝ) * e.eL
       let v₀ := Real.sqrt ((e.p0 : ℝ) * (1 - e.p0))
       let v₁ := (1 / 2 - (e.p0 : ℝ)) / v₀
       let σ := Real.sqrt ((e.cF : ℝ) * E)
       (e.u : ℝ) ≤ (v₁ * e.p0 - v₀) * σ ∧ (e.sAct : ℝ) ≤ H0 - v₁ * σ))

/-- **A physical-prior Theorem S2 certificate at depth `D` and sample budget `Cmax`** (all clauses of
`GWCeiling.Q12.powerS2_lt_of_cert_region` except the model facts of Sa, with `α = 1/100`, `β = 9/10`,
checkpoints `mb` in instants, `cF = 3/mb`, final bound in real reads `2 Cmax`). Identical to `Sg.S2CertAt` except
that every edge is an `EdgePhysQ` whose two noncentrality boxes contain the bin's circular noncentralities
(`aR2` increases and `aL2` decreases on `[0,1]`). -/
def S2PhysCertAt (D Cmax : ℝ) : Prop :=
  ∃ (K : ℕ) (mb : Fin (K + 1) → ℕ) (M L : ℕ) (a_act : Fin L → ℕ) (b_act : Fin L → Fin K)
    (i_act : Fin L → Fin M) (w_act : Fin L → ℝ) (e : Fin L → EdgePhysQ) (ν : Fin K → ℝ)
    (U_miss D_neg Λ : ℝ),
    0 < M ∧ mb 0 = 0 ∧ Monotone mb ∧ mb (Fin.last K) ≤ Sg.nInst ∧ (∀ j : Fin K, 0 < mb j.succ) ∧
    (∀ l, a_act l < (b_act l : ℕ) + 1) ∧ (∀ l, 0 ≤ w_act l) ∧
    (∀ i : Fin M, ∀ v : Fin K,
      ∑ l ∈ univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        w_act l ≤ (1 : ℝ) / M) ∧
    (∀ l, (e l).cF = Sg.lamCert / (mb (b_act l).succ : ℚ) ∧
      ((e l).lamRLo : ℝ) ≤ lamRGW (mb (b_act l).succ) D ((i_act l : ℝ) / M) ∧
      lamRGW (mb (b_act l).succ) D (((i_act l : ℕ) + 1 : ℝ) / M) ≤ (e l).lamRHi ∧
      ((e l).lamLLo : ℝ) ≤ lamLGW (mb (b_act l).succ) D (((i_act l : ℕ) + 1 : ℝ) / M) ∧
      lamLGW (mb (b_act l).succ) D ((i_act l : ℝ) / M) ≤ (e l).lamLHi ∧
      EdgePhysValid (e l)) ∧
    (∀ j, 0 ≤ ν j) ∧ D_neg ≤ 0 ∧ 0 < Λ ∧
    U_miss ≤ ∑ l : Fin L, w_act l * (e l).u ∧
    (∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * (e l).sAct -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * (e l).sAct) ∧
    (∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (4 * mb r.succ : ℝ)) ∧
    2 * Cmax < ((1 - 1 / 100) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - 9 / 10)) / Λ

end GwPaper.Op
