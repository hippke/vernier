-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import TauCeti.Statistics.Experiments.Tests
import GwQ1.MaxTest

/-!
# Group Cr: shared definitions for the unlimited-cost ceiling on the correlated template field

Paper, Sect. 4.1, Table 1 (rows "Correlated, supremum 141.71" and
"Correlated, upper 142.37"), abstract, conclusions.
Sources: the U5 correlated-field notes, Sect. 1 (model M_IQ), U6 (overlap integrals,
local gain), U7/U11 (Kac-Rice with the Schur term, threshold 130.7285), U9 (population-mixture second moment).

## Model (M_IQ, the paper's "correlated template field")
* Parameters `θ = (f, fdot, fddot) ∈ Θ = ℝ³` in Hz, Hz/s, Hz/s² (physical units, no whitening in the statements).
  Box `Kbox = {20 ≤ f ≤ 1500, -f/τ ≤ fdot ≤ 0, 0 ≤ fddot ≤ 5 f/τ²}`, `τ = 330 yr` (Julian years),
  span `T = 365 d`, time `t ∈ [-T/2, T/2]` measured from the span centre.
* Phase `φ_θ(t) = 2π (f t + fdot t²/2 + fddot t³/6)`; template correlation
  `γ(Δ) = T⁻¹ ∫_{-T/2}^{T/2} exp(i φ_Δ(t)) dt`.
* Noise field: `X : Θ → Ω → ℝ⁴` (real and imaginary parts of the two complex channel matched filters), a centred
  Gaussian process with `E[X_θ i · X_θ' j] = Rcov(γ(θ' - θ)) i j` (the real 4x4 form of multiplication by the complex
  number `γ` on `ℂ²`) and C² sample paths (`IsMIQField`). `2F(θ) = |X_θ|²`.
* Signal at `θ₀ ∈ Kbox` with amplitude `A ∈ ℝ⁴`: the data field is `X_θ + Rcov(γ(θ₀ - θ)) A` (mean = covariance column,
  so `2F(θ₀) ~ ncx2_4(|A|²)`).
* Observation: the 2F field on `Kbox` (`obs0`, `obs1`; zero outside `Kbox`). A test is any measurable
  `ψ : (Θ → ℝ) → [0,1]` of this observation (`TauCeti.IsStatisticalTest`).
* Population (the project's convention, `GwQ1.lamOf`): `λ = R(D) g(c)`, `c ~ U(0,1)`, `θ₀` uniform on `Kbox`
  (Lebesgue = metric volume, the metric is flat), amplitude direction uniform on `S³` (isotropic), drawn as
  `z / |z|` with `z` standard normal on `ℝ⁴`.
* Size `size P X ψ = E₀ ψ`, population power `power P X D ψ`.
* Continuum-supremum test: reject iff `sup_{θ ∈ Kbox} 2F(θ) ≥ x`; the supremum is taken over the rational points of
  `Kbox` (measurable; equal to the supremum over `Kbox` for continuous paths).

## Quantities used by the sub-part interfaces
* Upper bound (Cb, Cc, Cd, Cf): `Lam4` (radial ncx2_4/chi2_4 likelihood ratio), `popWeight`, `LamPop`, `lrPop`,
  truncation `htr`, Laguerre polynomials `lagL` (`L_m^{(1)}`), radial moments `radMean`, `radSecond`, chaos coefficients
  `chaosCoef`, overlap moments `ovMom`, metric volume `volgK`, overlap-integral targets `IhatW`, `muHat`,
  bound `capBound`, `varBound`.
* Achievable side (Cg, Ch, Ci): faces of `Kbox` (`Face`, `faceRelint`, `faceEmb`, `faceTan`, `faceVol`), the
  jet of the field at a point (`jetVec`, `jetCov`) and the Rice density `riceDensity`.
All definitions are complete (no sorry); `kapW_ge_old`, `kapW_pos`, `kapW_ge_six_fifths` are proved here.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-! ## Parameter space, box, phase, template correlation -/

/-- Parameter space `(f, fdot, fddot)`. -/
abbrev Θ := Fin 3 → ℝ
/-- The 4 real components of the two complex channels. -/
abbrev V4 := Fin 4 → ℝ

/-- Observation span `T = 365 d` in seconds. -/
def Tspan : ℝ := 365 * 86400
/-- Spin-down age `τ = 330` Julian years in seconds. -/
def tauSD : ℝ := 330 * (36525 / 100) * 86400
def fLo : ℝ := 20
def fHi : ℝ := 1500

/-- Lower and upper constraint of coordinate `i` (affine in `f = θ 0`). -/
def loC (i : Fin 3) (θ : Θ) : ℝ :=
  if i = 0 then fLo else if i = 1 then -(θ 0 / tauSD) else 0
def hiC (i : Fin 3) (θ : Θ) : ℝ :=
  if i = 0 then fHi else if i = 1 then 0 else 5 * θ 0 / tauSD ^ 2

/-- The parameter box `K`. -/
def Kbox : Set Θ := {θ | ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ}

/-- Template phase. -/
def phase (θ : Θ) (t : ℝ) : ℝ := 2 * π * (θ 0 * t + θ 1 * t ^ 2 / 2 + θ 2 * t ^ 3 / 6)

/-- Template correlation `γ(Δ) = T⁻¹ ∫_{-T/2}^{T/2} exp(i φ_Δ(t)) dt`. -/
def gam (Δ : Θ) : ℂ :=
  (Tspan : ℂ)⁻¹ * ∫ t in (-(Tspan / 2))..(Tspan / 2), Complex.exp (Complex.I * (phase Δ t : ℂ))

/-- Real 4x4 form of multiplication by the complex number `g` on `ℂ²`
(components ordered `Re Z₁, Im Z₁, Re Z₂, Im Z₂`). -/
def Rcov (g : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![g.re, -g.im, 0, 0; g.im, g.re, 0, 0; 0, 0, g.re, -g.im; 0, 0, g.im, g.re]

/-! ## The field model -/

/-- `X` is the noise field of model M_IQ: centred Gaussian process with covariance `Rcov ∘ γ`, measurable
coordinates and C² paths (every path, not only almost every path). -/
structure IsMIQField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) : Prop where
  isProb : IsProbabilityMeasure P
  meas : ∀ θ, Measurable (X θ)
  gaussian : IsGaussianProcess X P
  mean_zero : ∀ θ i, ∫ ω, X θ ω i ∂P = 0
  cov : ∀ θ θ' i j, ∫ ω, X θ ω i * X θ' ω j ∂P = Rcov (gam (θ' - θ)) i j
  smooth : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω)

/-- `2F = |y|²`. -/
def twoF (y : V4) : ℝ := ∑ i, y i ^ 2

/-- Signal contribution at template `θ` of a source at `θ₀` with amplitude `A`. -/
def sigMean (θ₀ : Θ) (A : V4) (θ : Θ) : V4 := (Rcov (gam (θ₀ - θ))).mulVec A

/-- Observation space: the 2F field (set to 0 outside `Kbox`). -/
abbrev Obs := Θ → ℝ

def obs0 {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) : Obs := Kbox.indicator fun θ => twoF (X θ ω)

def obs1 {Ω : Type*} (X : Θ → Ω → V4) (θ₀ : Θ) (A : V4) (ω : Ω) : Obs :=
  Kbox.indicator fun θ => twoF (X θ ω + sigMean θ₀ A θ)

def nullLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) : Measure Obs :=
  P.map (obs0 X)

/-- Standard normal law on `ℝ⁴`. -/
def eta4 : Measure V4 := Measure.pi fun _ => gaussianReal 0 1

def unitDir (z : V4) : V4 := (Real.sqrt (twoF z))⁻¹ • z

/-- Amplitude of a source at depth `D`, orientation `c`, direction `z/|z|`. -/
def ampOf (D c : ℝ) (z : V4) : V4 := Real.sqrt (GwQ1.lamOf D c) • unitDir z

def unifK : Measure Θ := (volume Kbox)⁻¹ • volume.restrict Kbox
def unifC : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Population law of the observation at depth `D`. -/
def popLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (D : ℝ) : Measure Obs :=
  (unifC.prod (unifK.prod (eta4.prod P))).map
    (fun q : ℝ × Θ × V4 × Ω => obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2)

def size {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (ψ : Obs → ℝ) : ℝ :=
  ∫ y, ψ y ∂(nullLaw P X)

def power {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (D : ℝ) (ψ : Obs → ℝ) : ℝ :=
  ∫ y, ψ y ∂(popLaw P X D)

/-- Rational points of `Kbox`. -/
def KboxQ : Set Θ := {θ | θ ∈ Kbox ∧ ∀ i, θ i ∈ Set.range ((↑) : ℚ → ℝ)}

/-- Supremum of the observed 2F field over `Kbox` (through its rational points). -/
def supStat (y : Obs) : ℝ≥0∞ := ⨆ θ ∈ KboxQ, ENNReal.ofReal (y θ)

/-- Continuum-supremum test with threshold `x`. -/
def supTest (x : ℝ) : Obs → ℝ := {y | ENNReal.ofReal x ≤ supStat y}.indicator 1

/-- Threshold `130.73` (paper; U11's certified 130.7285 rounded up). -/
def xThr : ℝ := 13073 / 100

/-! ## Likelihood ratios and the second-moment quantities (upper bound) -/

/-- Radial likelihood ratio `dncx2_4(λ)/dchi2_4` at `y`:
`Λ₄(λ; y) = e^{-λ/2} Σ_j (λ/2)^j (y/2)^j / (j! (j+1)!)`. -/
def Lam4 (lam y : ℝ) : ℝ :=
  Real.exp (-(lam / 2)) * ∑' j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

/-- Population Poisson weight `w_j(D) = ∫_0^1 Pois(j; λ(D,c)/2) dc`. -/
def popWeight (D : ℝ) (j : ℕ) : ℝ := ∫ c in (0 : ℝ)..1, GwQ1.poisW (GwQ1.lamOf D c / 2) j

/-- Population radial likelihood ratio `Λ_pop(D; y) = Σ_j w_j(D) (y/2)^j / (j+1)!` (= `∫_0^1 Λ₄(λ(D,c); y) dc`). -/
def LamPop (D y : ℝ) : ℝ := ∑' j : ℕ, popWeight D j * (y / 2) ^ j / ((j + 1).factorial : ℝ)

/-- Likelihood ratio of the population law against the null law, as a function of the observation. -/
def lrPop (D : ℝ) (y : Obs) : ℝ := ((volume Kbox).toReal)⁻¹ * ∫ θ in Kbox, LamPop D (y θ)

/-- Indicator truncation with lower weights: `h(y) = 1{y ≤ y*} Σ_{j<J} ŵ_j (y/2)^j/(j+1)!`. -/
def htr (ystar : ℝ) (what : ℕ → ℝ) (J : ℕ) (y : ℝ) : ℝ :=
  if y ≤ ystar then ∑ j ∈ Finset.range J, what j * (y / 2) ^ j / ((j + 1).factorial : ℝ) else 0

/-- Generalized Laguerre polynomial `L_m^{(1)}(x) = Σ_k (-1)^k C(m+1, m-k) x^k / k!`. -/
def lagL (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m + 1).choose (m - k) : ℝ) * x ^ k / (k.factorial : ℝ)

/-- `E₀ h(2F)` for `2F ~ chi2_4` (`x = 2F/2 ~ Gamma(2)`). -/
def radMean (h : ℝ → ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), h (2 * x) * x * Real.exp (-x)

/-- `E₀ h(2F)²`. -/
def radSecond (h : ℝ → ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), h (2 * x) ^ 2 * x * Real.exp (-x)

/-- Variance of the `m`-th radial chaos of `h(|U|²)`, `U ~ N(0, I₄)`: `(E₀[h L_m^{(1)}(x)])² / (m+1)`. -/
def chaosCoef (h : ℝ → ℝ) (m : ℕ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), h (2 * x) * lagL m x * x * Real.exp (-x)) ^ 2 / ((m : ℝ) + 1)

/-- Overlap moment `μ_m = E_{θ,θ' ~ U(K)} |γ(θ' - θ)|^{2m}`. -/
def ovMom (m : ℕ) : ℝ :=
  ((volume Kbox).toReal)⁻¹ ^ 2 * ∫ θ in Kbox, ∫ θ' in Kbox, ‖gam (θ' - θ)‖ ^ (2 * m)

/-- Second-moment variance bound with chaos orders `1..M1` and tail weight `μ̂_{M1+1}`. -/
def varBound (h : ℝ → ℝ) (M1 : ℕ) (μhat : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M1, chaosCoef h m * μhat m +
    (radSecond h - radMean h ^ 2 - ∑ m ∈ Finset.Icc 1 M1, chaosCoef h m) * μhat (M1 + 1)

/-- Capped second-moment power bound `(1 - E) + α E + √(α(1-α)) √V` (L-A, Lemma I1). -/
def capBound (α E V : ℝ) : ℝ := (1 - E) + α * E + Real.sqrt (α * (1 - α)) * Real.sqrt V

/-- `√det g` of the phase metric `g = Cov_t(∂φ/∂θ)`, `t ~ U(-T/2, T/2)`:
`det g = π⁶ T¹² / 13608000`. -/
def sqrtDetG : ℝ := π ^ 3 * Tspan ^ 6 / Real.sqrt 13608000

/-- Metric volume of `Kbox`: `√det g · 5 (f₁³ - f₀³) / (3 τ³)` (≈ 4.1177e22). -/
def volgK : ℝ := sqrtDetG * (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3))

/-- Slack factors `κ_m` of the overlap-integral targets (table of the Cm repair,
the design notes of part Cm): per-m values for `10 ≤ m ≤ 20`, chosen so that the
provable outside-core integrals `∫_{cdOut} |G|^{20} ≤ 20`, `∫_{cdOut} |G|^{32} ≤ 1` (`CdDefs.cdX10`, `cdX16`) fit;
`2` for the other `m < 16` and `6/5` for the other `m ≥ 16`. Every value is at least the earlier table
(`2` for `m < 16`, `6/5` for `m ≥ 16`). The population bound at `D = 143` keeps the margin 3.5e-4. -/
def kapW (m : ℕ) : ℝ :=
  if m = 10 then 5 else if m = 11 then 4 else if m = 12 then 7 / 2 else if m = 13 then 3 else
  if m = 14 then 27 / 10 else if m = 15 then 12 / 5 else if m = 16 then 3 / 2 else if m = 17 then 7 / 5 else
  if m = 18 then 27 / 20 else if m = 19 then 13 / 10 else if m = 20 then 5 / 4 else
  if m < 16 then 2 else 6 / 5

/-- Target upper bounds for the whitened overlap integrals `I_m = ∫_{ℝ³} |γ(x)|^{2m} dx`, `m ≥ 10`:
`κ_m (π/m)^{3/2} (1 + 3/(10 m))` with the slack table `κ_m = kapW m`
(the exact `I_m` is within 0.4 % of `(π/m)^{3/2}(1 + 0.3/m)` for `10 ≤ m ≤ 201`; U5 Sect. 4, U6 Table). -/
def IhatW (m : ℕ) : ℝ :=
  kapW m * (π / m) ^ ((3 : ℝ) / 2) * (1 + 3 / (10 * (m : ℝ)))

/-- The table `kapW` is at least the earlier slack (`2` for `m < 16`, `6/5` after). -/
theorem kapW_ge_old (m : ℕ) : (if m < 16 then 2 else 6 / 5 : ℝ) ≤ kapW m := by
  by_cases h10 : m = 10
  · subst h10; norm_num [kapW]
  by_cases h11 : m = 11
  · subst h11; norm_num [kapW]
  by_cases h12 : m = 12
  · subst h12; norm_num [kapW]
  by_cases h13 : m = 13
  · subst h13; norm_num [kapW]
  by_cases h14 : m = 14
  · subst h14; norm_num [kapW]
  by_cases h15 : m = 15
  · subst h15; norm_num [kapW]
  by_cases h16 : m = 16
  · subst h16; norm_num [kapW]
  by_cases h17 : m = 17
  · subst h17; norm_num [kapW]
  by_cases h18 : m = 18
  · subst h18; norm_num [kapW]
  by_cases h19 : m = 19
  · subst h19; norm_num [kapW]
  by_cases h20 : m = 20
  · subst h20; norm_num [kapW]
  simp only [kapW, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ↓reduceIte, le_refl]

theorem kapW_pos (m : ℕ) : 0 < kapW m :=
  lt_of_lt_of_le (by split_ifs <;> norm_num) (kapW_ge_old m)

theorem kapW_ge_six_fifths (m : ℕ) : 6 / 5 ≤ kapW m :=
  le_trans (by split_ifs <;> norm_num) (kapW_ge_old m)

/-- Parseval bound on `μ₁`: `3 f₁² / (T (f₁³ - f₀³))`. -/
def mu1B : ℝ := 3 * fHi ^ 2 / (Tspan * (fHi ^ 3 - fLo ^ 3))

/-- Overlap-moment table: `μ̂₁ = mu1B`, Hölder interpolation for `2 ≤ m ≤ 9`, `IhatW m / volgK` for `m ≥ 10`. -/
def muHat (m : ℕ) : ℝ :=
  if m ≤ 1 then mu1B
  else if m < 10 then mu1B ^ ((10 - (m : ℝ)) / 9) * (IhatW 10 / volgK) ^ (((m : ℝ) - 1) / 9)
  else IhatW m / volgK

/-! ## Faces of the box and the Rice density (achievable side) -/

/-- A face of `Kbox`: per coordinate `0` = lower constraint active, `1` = free, `2` = upper constraint active
(27 faces: 1 interior, 6 facets, 12 edges, 8 vertices). -/
abbrev Face := Fin 3 → Fin 3

/-- Free coordinates of a face. -/
abbrev FreeIdx (J : Face) := {i : Fin 3 // J i = 1}

/-- Relative interior of a face. -/
def faceRelint (J : Face) : Set Θ :=
  {θ | ∀ i, (J i = 0 → θ i = loC i θ) ∧ (J i = 1 → loC i θ < θ i ∧ θ i < hiC i θ) ∧
    (J i = 2 → θ i = hiC i θ)}

/-- Affine parametrisation of the affine hull of a face by its free coordinates. -/
def faceEmb (J : Face) (v : FreeIdx J → ℝ) : Θ :=
  let c0 : ℝ := if h : J 0 = 1 then v ⟨0, h⟩ else if J 0 = 0 then fLo else fHi
  let c1 : ℝ := if h : J 1 = 1 then v ⟨1, h⟩ else if J 1 = 0 then -(c0 / tauSD) else 0
  let c2 : ℝ := if h : J 2 = 1 then v ⟨2, h⟩ else if J 2 = 0 then 0 else 5 * c0 / tauSD ^ 2
  ![c0, c1, c2]

/-- Tangent vector of the face along free coordinate `i` (image of the unit vector under `faceEmb`). -/
def faceTan (J : Face) (i : Fin 3) : Θ :=
  if i = 0 then
    ![1, if J 1 = 0 then -(1 / tauSD) else 0, if J 2 = 2 then 5 / tauSD ^ 2 else 0]
  else Pi.single i 1

/-- Volume of a face in its free coordinates. -/
def faceVol (J : Face) : ℝ≥0∞ := volume {v : FreeIdx J → ℝ | faceEmb J v ∈ faceRelint J}

open Classical in
/-- Rice density of face `J` at level `u`, evaluated at the reference point `θ = 0` (the field is stationary):
`limsup_{ε→0+} (2ε)^{-k} E[1{|∂_i 2F| ≤ (1+10⁻⁶)ε ∀ free i} |det H_J| 1{H_J ≤ 0} 1{2F ≥ u - 1500 ε}]`,
with `∂_i` the derivative along `faceTan J i` and `H_J` the face Hessian of `2F` at `0`. -/
def riceDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4) (J : Face) (u : ℝ) : ℝ≥0∞ :=
  limsup (fun ε : ℝ =>
    ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
      ∫⁻ ω, ENNReal.ofReal
        (let G : Θ → ℝ := fun θ => twoF (X θ ω)
         let H : Matrix (FreeIdx J) (FreeIdx J) ℝ :=
           fun i j => fderiv ℝ (fun θ => fderiv ℝ G θ (faceTan J i)) 0 (faceTan J j)
         if (∀ i : FreeIdx J, |fderiv ℝ G 0 (faceTan J i)| ≤ (1 + 1 / 10 ^ 6) * ε) ∧ (-H).PosSemidef ∧
             u - 1500 * ε ≤ G 0
           then |H.det| else 0) ∂P)
    (𝓝[>] 0)

/-! ## Jet of the field at the reference point -/

/-- Jet coordinates: value, first partials `∂_k`, second partials `∂_k ∂_l`, per component. -/
abbrev JetIdx := Fin 4 × (Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3))

/-- Order of a jet coordinate. -/
def jetOrd : (Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- Directions of a jet coordinate. -/
def jetDirs : (a : Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3)) → Fin (jetOrd a) → Θ
  | Sum.inl _ => Fin.elim0
  | Sum.inr (Sum.inl k) => fun _ => Pi.single k 1
  | Sum.inr (Sum.inr (k, l)) => ![Pi.single k 1, Pi.single l 1]

/-- The jet vector of the field at `θ = 0`. -/
def jetVec {Ω : Type*} (X : Θ → Ω → V4) (ω : Ω) : JetIdx → ℝ := fun p =>
  iteratedFDeriv ℝ (jetOrd p.2) (fun θ => X θ ω p.1) 0 (jetDirs p.2)

/-- Covariance of the jet: `(-1)^{|a|} D^{|a|+|b|} (Rcov ∘ γ)_{ij}(0)[dirs a, dirs b]`. -/
def jetCov (p q : JetIdx) : ℝ :=
  (-1 : ℝ) ^ jetOrd p.2 *
    iteratedFDeriv ℝ (jetOrd p.2 + jetOrd q.2) (fun Δ => Rcov (gam Δ) p.1 q.1) 0
      (Fin.append (jetDirs p.2) (jetDirs q.2))

end GwPaper.Cr
