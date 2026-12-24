-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q11TheoremS2
import GwQ7.Oracle

/-!
# Sg: Theorem S2 as a theorem about the GW search — shared definitions (fully defined, no sorry)

Paper, Sect. 4 and Sect. 4.2, App. A.

## The GW data model (network-sample model)

* Instants `j : Fin nInst`, `nInst = 1480 · Tobs` (`Tobs = 365 · 86400 s`), time `t_j = j / 1480 s`.
  At every instant the network delivers two complex samples (detectors 1 and 2), i.e. four real
  coordinates `(j, a)`, `a : Fin 4` = (Re₁, Im₁, Re₂, Im₂). Real coordinates: `Coord = Fin nInst × Fin 4`.
  Paper cost unit = one complex sample = two real coordinates (`2 × 1480` complex samples per second,
  `n = 2 · nInst ≈ 9.3e10` samples per year).
* Amplitude `m : Fin 4 → ℝ` (the four F-statistic amplitudes); detector 1 sees `m 0 + i m 1`,
  detector 2 sees `m 2 + i m 3` (orthonormal network response, the idealisation under which the
  isotropic 4-amplitude prior with `|m|² = ρ²` of the paper's certificates is exact; see report).
  Signal at instant `j`: `√εInst · e^{iΦ_θ(t_j)} · (m0 + i m1, m2 + i m3)`, i.e. the real vector
  `√εInst · rotMat (Φ_θ t_j) m` with the block rotation `rotMat`.
* Noise: iid `N(0,1)` on every real coordinate (`GwQ7.dataLaw`).
* Per-instant noncentrality: `εInst = 2 · 0.24 / 2960` (two samples, `ρ²(L) = 0.24 g L / D²` per
  second of span ⇔ `0.24 / 2960` per complex sample, notes' `λ(m) = 0.24 (m/2960) g / D²`).
* Orientation prior at depth 1: `νGW c = isoPrior 4 (gOrient c)`; at depth `D`:
  `GWCeiling.Q12.depthPrior νGW D c` (amplitude scaled by `1/D`), `c ~ U[0,1]` (`lintegral` over `[0,1]`).
* Template population (`Tmpl S`): frequency on the Fourier grid `f_k = 20 + k / Tobs`, `k < nInst`
  (so `f_k ∈ [20, 1500)`), spin-down slices `x, y < S` with `ḟ = -(1500/τ)(x/S)`,
  `f̈ = (5·1500/τ²)(y/S)`, `τ = 330 yr`. Weight uniform on the grid points inside the paper's box
  (`f ≥ τ|ḟ|`, `f ≥ τ² f̈ / 5`, i.e. `k ≥ kMin S x y`), zero outside (`wtBox`).
* Algorithms: `GwQ7.Design Coord N` that read whole network samples (`IsNetDesign`): reads
  `4b, 4b+1, 4b+2, 4b+3` are the four coordinates `0,1,2,3` of one instant. Cost in paper samples:
  `τ / 2` (`τ` = real coordinates read).
* Checkpoint `mb` instants: normalised waveform `Wck mb = u / √(εInst · mb)` and amplitude map
  `Ack mb m = √(εInst · mb) • m` (so `signal (uGW θ) m = signal (Wck mb θ) (Ack mb m)`).

## Shared functions of the cap (used by Sb, Sc, Sd, Sf)
* `ell lam y = e^{-lam/2} Σ_k (lam y / 4)^k / (k! (k+1)!)`: the mixture likelihood ratio of
  `isoPrior 4 lam` at squared radius `y` (`= e^{-lam/2} 2 I₁(√(lam y))/√(lam y)`), proved in Sb.
* `rho4 y = (y/4) e^{-y/2}` (χ²₄ density on `y ≥ 0`).
* `obsF t y = log(y/t)/2 + 1/t - 1/y` (U4 obstacle profile), `capProf lam t s y` = radial profile of
  the capped/obstacle-extended likelihood, `capProfD` its derivative in `y`.
* `capH0 lam t s = ∫_0^∞ capProf · rho4`, `capE lam t s = ∫_0^∞ 4 y capProfD² · rho4`
  (mass and gradient energy under `N(0, I_4)`, since `|∇_x H(|x|²)|² = 4|x|² H'(|x|²)²`).
* `sTan lam t = 2 ℓ'(t) t² / (t + 2)` (U4 smooth-fit slope; `ℓ' = deriv (ell lam)`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

/-! ### Constants of the model -/

/-- Observation span `Tobs = 365 · 86400 s` (paper: one year). -/
def TobsS : ℕ := 365 * 86400

/-- Complex sample rate per detector (Hz). -/
def rate : ℕ := 1480

/-- Number of instants in one year: `1480 · 31 536 000 = 46 673 280 000`. -/
def nInst : ℕ := rate * TobsS

/-- Real coordinates: instant × (Re₁, Im₁, Re₂, Im₂). -/
abbrev Coord : Type := Fin nInst × Fin 4

/-- Characteristic age `τ = 330 yr` in seconds (year = 365 days, as `Tobs`). -/
def tauAge : ℝ := 330 * (TobsS : ℝ)

/-- Noncentrality per instant (two complex samples) at depth 1 and orientation factor 1. -/
def epsInst : ℝ := 2 * (24 / 100) / 2960

/-- Sky-averaged orientation factor `g(c) = [(1+c²)²/4 + c²]/0.8` (mean 1 on `c ∈ [0,1]`). -/
def gOrient (c : ℝ) : ℝ := ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / (8 / 10)

/-- Noncentrality after `mb` instants at depth `D` and inclination `c`
(`= 0.24 (2 mb / 2960) g(c) / D²`, the notes' `λ(m, c, D)` at `m = 2 mb` samples). -/
def lamGW (mb : ℕ) (D c : ℝ) : ℝ := epsInst * mb * gOrient c / D ^ 2

/-! ### Templates -/

/-- Template index: spin-down slice `(x, y) : Fin S × Fin S` and frequency index `k : Fin nInst`. -/
abbrev Tmpl (S : ℕ) : Type := (Fin S × Fin S) × Fin nInst

/-- Frequency `f_k = 20 + k / Tobs` (Fourier grid; `f_k < 1500`). -/
def freq (k : ℕ) : ℝ := 20 + (k : ℝ) / (TobsS : ℝ)

/-- First derivative of slice `x`: `ḟ = -(1500/τ) (x/S)`. -/
def fdot (S x : ℕ) : ℝ := -(1500 / tauAge) * ((x : ℝ) / S)

/-- Second derivative of slice `y`: `f̈ = (5 · 1500/τ²) (y/S)`. -/
def fddot (S y : ℕ) : ℝ := 5 * 1500 / tauAge ^ 2 * ((y : ℝ) / S)

/-- Lowest frequency allowed in slice `(x, y)` by the box `ḟ ≥ -f/τ`, `f̈ ≤ 5f/τ²`, `f ≥ 20`. -/
def fMin (S x y : ℕ) : ℝ := max 20 (max (1500 * ((x : ℝ) / S)) (1500 * ((y : ℝ) / S)))

/-- Smallest grid index inside the box in slice `(x, y)`: `⌈(fMin - 20) Tobs⌉`. -/
def kMin (S x y : ℕ) : ℕ := ⌈(fMin S x y - 20) * (TobsS : ℝ)⌉₊

/-- Number of population grid points: `∑_{x,y<S} (nInst - kMin)` (natural subtraction). -/
def nPop (S : ℕ) : ℕ := ∑ x : Fin S, ∑ y : Fin S, (nInst - kMin S x y)

/-- Uniform population weight on the grid points inside the box. -/
def wtBox (S : ℕ) (θ : Tmpl S) : ℝ :=
  if kMin S θ.1.1 θ.1.2 ≤ (θ.2 : ℕ) then 1 / (nPop S : ℝ) else 0

/-- Template phase `Φ_θ(t) = 2π (f t + ḟ t²/2 + f̈ t³/6)` at instant `j` (`t = j / 1480`). -/
def phase {S : ℕ} (θ : Tmpl S) (j : ℕ) : ℝ :=
  let t : ℝ := (j : ℝ) / rate
  2 * π * (freq θ.2 * t + fdot S θ.1.1 * t ^ 2 / 2 + fddot S θ.1.2 * t ^ 3 / 6)

/-- Real form of the complex multiplication by `e^{iφ}` on `ℂ² ≅ ℝ⁴`
(coordinates `(Re₁, Im₁, Re₂, Im₂)`): block diagonal rotation. `rotMat φ a i` = row `a`, column `i`. -/
def rotMat (φ : ℝ) (a i : Fin 4) : ℝ :=
  match a.val, i.val with
  | 0, 0 => Real.cos φ | 0, 1 => -Real.sin φ
  | 1, 0 => Real.sin φ | 1, 1 => Real.cos φ
  | 2, 2 => Real.cos φ | 2, 3 => -Real.sin φ
  | 3, 2 => Real.sin φ | 3, 3 => Real.cos φ
  | _, _ => 0

/-- Raw waveform: coordinate `(j, a)`, amplitude component `i`. -/
def uGW {S : ℕ} (θ : Tmpl S) (p : Coord) (i : Fin 4) : ℝ :=
  Real.sqrt epsInst * rotMat (phase θ p.1) p.2 i

/-- Normalised waveform for a checkpoint of `mb` instants. -/
def Wck (mb : ℕ) {S : ℕ} (θ : Tmpl S) (p : Coord) (i : Fin 4) : ℝ :=
  uGW θ p i / Real.sqrt (epsInst * mb)

/-- Amplitude map for a checkpoint of `mb` instants. -/
def Ack (mb : ℕ) (m : Fin 4 → ℝ) : Fin 4 → ℝ := Real.sqrt (epsInst * mb) • m

/-- Orientation prior at depth 1: isotropic on the sphere `|m|² = g(c)`. -/
def νGW (c : ℝ) : Measure (Fin 4 → ℝ) := GwQ7.isoPrior 4 (gOrient c)

instance (c : ℝ) : IsProbabilityMeasure (νGW c) := by unfold νGW; infer_instance

/-- Amplitude prior at depth `D`. -/
def priorGW (D c : ℝ) : Measure (Fin 4 → ℝ) := GWCeiling.Q12.depthPrior νGW D c

/-! ### Algorithms that read whole network samples -/

/-- Reads `4b + a` (`a < 4`) are coordinate `a` of one instant (the instant of read `4b`). -/
def IsNetDesign {N : ℕ} (dd : GwQ7.Design Coord N) : Prop :=
  ∀ z (k : Fin N), (dd.pos k z).2.val = (k : ℕ) % 4 ∧
    ∀ k0 : Fin N, (k0 : ℕ) = 4 * ((k : ℕ) / 4) → (dd.pos k z).1 = (dd.pos k0 z).1

/-- Population power at depth `D` of the transcript test `φ` (inclination `c ~ U[0,1]`,
template `θ ~ wtBox S`, amplitude `~ priorGW D c`), as in `GWCeiling.Q11`. -/
def popPowerGW (S : ℕ) {N : ℕ} (dd : GwQ7.Design Coord N) (φ : (Fin N → ℝ) → ℝ) (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ c in Set.Icc (0 : ℝ) 1,
    ENNReal.ofReal (GWCeiling.Q11.mixPower dd (wtBox S) uGW (priorGW D c) φ)

/-- Null size of the transcript test. -/
def sizeGW {N : ℕ} (dd : GwQ7.Design Coord N) (φ : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : Coord → ℝ)

/-- Expected number of the paper samples (complex detector samples) read under noise: `E₀[τ] / 2`. -/
def samplesGW {N : ℕ} (dd : GwQ7.Design Coord N) (τ : (Fin N → ℝ) → ℕ) : ℝ :=
  (∫ x, (τ (dd.tr x) : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ)) / 2

/-! ### Cap functions (radial profiles in `y = |x|²`) -/

/-- Mixture likelihood ratio of `isoPrior 4 lam` at squared radius `y`. -/
def ell (lam y : ℝ) : ℝ :=
  Real.exp (-lam / 2) * ∑' k : ℕ, (lam * y / 4) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

/-- χ²₄ density. -/
def rho4 (y : ℝ) : ℝ := y / 4 * Real.exp (-y / 2)

/-- U4 obstacle profile beyond the cap radius. -/
def obsF (t y : ℝ) : ℝ := Real.log (y / t) / 2 + 1 / t - 1 / y

/-- Radial profile of the capped, obstacle-extended likelihood (`s = 0`: plain cap). -/
def capProf (lam t s y : ℝ) : ℝ :=
  if y ≤ t then ell lam y else ell lam t + s * obsF t y

/-- Its derivative in `y` (a.e.): `ℓ'(y)` inside, `s (y+2)/(2y²)` outside. -/
def capProfD (lam t s y : ℝ) : ℝ :=
  if y ≤ t then deriv (ell lam) y else s * (y + 2) / (2 * y ^ 2)

/-- Mass of the cap under `N(0, I_4)`. -/
def capH0 (lam t s : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), capProf lam t s y * rho4 y

/-- Gradient energy of the cap under `N(0, I_4)`. -/
def capE (lam t s : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), 4 * y * capProfD lam t s y ^ 2 * rho4 y

/-- Largest admissible obstacle slope (smooth fit). -/
def sTan (lam t : ℝ) : ℝ := 2 * deriv (ell lam) t * t ^ 2 / (t + 2)

/-- Spectral constant of the population: `S² · nInst / nPop` (frame constant times `mb`). -/
def lamBox (S : ℕ) : ℝ := (S : ℝ) ^ 2 * nInst / nPop S

/-! ### Certificate interface (between Sc, Sd and Sf) -/

/-- One active edge of a Theorem S2 dual certificate, rational data: the noncentrality range of its
inclination bin, cap threshold `t`, obstacle slope `s`, tangent knot `p0`, frame constant `cF` of its
checkpoint, and the claimed tangent coefficients `u`, `sAct`. -/
structure EdgeQ where
  lamLo : ℚ
  lamHi : ℚ
  t : ℚ
  s : ℚ
  p0 : ℚ
  cF : ℚ
  u : ℚ
  sAct : ℚ
  deriving DecidableEq, Repr

/-- Real meaning of an edge: for every noncentrality in its range either the trivial branch holds,
or the cap `(t, s)` is admissible and its mass/energy bounds give the claimed tangent coefficients
(the `hact` clause of `GWCeiling.Q11.theoremS2_expected_cost`, with the cap made explicit). -/
def EdgeValid (e : EdgeQ) : Prop :=
  ∀ lam ∈ Set.Icc (e.lamLo : ℝ) e.lamHi,
    ((e.u : ℝ) ≤ 0 ∧ (e.u : ℝ) + e.sAct ≤ 0) ∨
    ∃ H0 E : ℝ, 0 ≤ H0 ∧ 0 ≤ E ∧ (0 : ℝ) < e.p0 ∧ (e.p0 : ℝ) < 1 ∧ (0 : ℝ) ≤ e.t ∧
      (0 : ℝ) ≤ e.s ∧ ((e.t : ℝ) = 0 → (e.s : ℝ) = 0) ∧ (e.s : ℝ) ≤ sTan lam e.t ∧
      H0 ≤ capH0 lam e.t e.s ∧ capE lam e.t e.s ≤ E ∧
      (let v₀ := Real.sqrt ((e.p0 : ℝ) * (1 - e.p0))
       let v₁ := (1 / 2 - (e.p0 : ℝ)) / v₀
       let σ := Real.sqrt ((e.cF : ℝ) * E)
       (e.u : ℝ) ≤ (v₁ * e.p0 - v₀) * σ ∧ (e.sAct : ℝ) ≤ H0 - v₁ * σ)

/-- Frame constant used by the certificates: `cF = 3 / mb` (`lamBox S ≤ 3`, Sa). -/
def lamCert : ℚ := 3

/-- **A Theorem S2 certificate for the GW model at depth `D` and sample budget `Cmax`.**
Checkpoints `mb j` in instants (real reads `4 mb j`), `M` inclination bins, `L` active edges; all
clauses of `GWCeiling.Q12.powerS2_lt_of_cert_region` except the model facts (Sa) and the caps (Sb),
with `α = 1/100`, `β = 9/10`, and the final bound in real reads: `2 Cmax` (paper samples `Cmax`). -/
def S2CertAt (D Cmax : ℝ) : Prop :=
  ∃ (K : ℕ) (mb : Fin (K + 1) → ℕ) (M L : ℕ) (a_act : Fin L → ℕ) (b_act : Fin L → Fin K)
    (i_act : Fin L → Fin M) (w_act : Fin L → ℝ) (e : Fin L → EdgeQ) (ν : Fin K → ℝ)
    (U_miss D_neg Λ : ℝ),
    0 < M ∧ mb 0 = 0 ∧ Monotone mb ∧ mb (Fin.last K) ≤ nInst ∧ (∀ j : Fin K, 0 < mb j.succ) ∧
    (∀ l, a_act l < (b_act l : ℕ) + 1) ∧ (∀ l, 0 ≤ w_act l) ∧
    (∀ i : Fin M, ∀ v : Fin K,
      ∑ l ∈ univ.filter (fun l => i_act l = i ∧ a_act l ≤ (v : ℕ) ∧ (v : ℕ) ≤ (b_act l : ℕ)),
        w_act l ≤ (1 : ℝ) / M) ∧
    (∀ l, (e l).cF = lamCert / (mb (b_act l).succ : ℚ) ∧
      ((e l).lamLo : ℝ) ≤ lamGW (mb (b_act l).succ) D ((i_act l : ℝ) / M) ∧
      lamGW (mb (b_act l).succ) D (((i_act l : ℕ) + 1 : ℝ) / M) ≤ (e l).lamHi ∧
      EdgeValid (e l)) ∧
    (∀ j, 0 ≤ ν j) ∧ D_neg ≤ 0 ∧ 0 < Λ ∧
    U_miss ≤ ∑ l : Fin L, w_act l * (e l).u ∧
    (∀ r : Fin K,
      ∑ j ∈ univ.filter (r ≤ ·), ν j + D_neg ≤
        ∑ l ∈ univ.filter (fun l => r ≤ b_act l), w_act l * (e l).sAct -
        ∑ l ∈ univ.filter (fun l => (r : ℕ) + 1 ≤ a_act l), w_act l * (e l).sAct) ∧
    (∀ r : Fin K, ∑ j ∈ univ.filter (· ≤ r), ν j ≤ Λ * (4 * mb r.succ : ℝ)) ∧
    2 * Cmax < ((1 - 1 / 100) * (∑ j : Fin K, ν j) + U_miss + D_neg - (1 - 9 / 10)) / Λ

end GwPaper.Sg
