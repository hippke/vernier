-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# GwPaper.Pm: shared definitions (phase metric, template counts, model formulas)

Group Pm (paper, Sects. 2.1-2.3, 3.1, 5.1, 6.2, App. C).
All definitions are complete (no sorry). Conventions (checked against `python/vernier/planner_shapes.py`):

* Polynomial phase with `s` frequency derivatives and reference time `t0`:
  `phase s t0 λ t = 2π Σ_{i=0}^{s} λ_i (t - t0)^(i+1) / (i+1)!`.
  For `s = 2`, `t0 = 0` and `λ = (f, ḟ, f̈)` this is the paper's `φ_λ(t) = 2π(f t + ḟ t²/2 + f̈ t³/6)`.
* The phase is linear in `λ`; its partial derivative in `λ_i` is `phaseGrad s t0 i` (`PmPhase.hasDerivAt_phase`).
* Average over `[a, b]`: `avg a b h = (∫_a^b h) / (b - a)`; covariance `covOn`.
* Metric on `[a, b]`: covariance matrix of the phase gradient (`metricOn`). This is the second-order coefficient of the
  mismatch `m(Δ) = 1 - |avg e^{i Δφ}|²` (`PmMismLim.mismatch_second_order`), so it is the paper's phase metric.
* Coherent metric over `[0, L]`: `Gcoh s L`; semicoherent metric of `N` equal segments of `[0, L]` (phase reference `t0`):
  mean of the segment metrics, `Gsemi s t0 L N`.
* "Unit-mismatch coherent cells" of the parameter box: `Ncoh T τ = ∫_box √det Gcoh(T)` (the metric volume).
* Year conventions of the code: `T_obs = 365 d` (`planner_shapes.YEAR`), `τ = 330 Julian years` (`REF_TAU_S`).
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

/-! ## Phase and metric -/

/-- Polynomial phase with `s` frequency derivatives, parameters `lam : Fin (s+1) → ℝ`, reference time `t0`. -/
def phase (s : ℕ) (t0 : ℝ) (lam : Fin (s + 1) → ℝ) (t : ℝ) : ℝ :=
  2 * π * ∑ i : Fin (s + 1), lam i * (t - t0) ^ (i.val + 1) / ((i.val + 1).factorial : ℝ)

/-- Partial derivative of the phase in the parameter `λ_i`. The phase is linear in `λ`, so this is the phase of the
unit vector `e_i` (`PmPhase.hasDerivAt_phase` proves that it is the derivative). -/
def phaseGrad (s : ℕ) (t0 : ℝ) (i : Fin (s + 1)) (t : ℝ) : ℝ :=
  phase s t0 (Pi.single i 1) t

/-- Average of `h` over `[a, b]`. -/
def avg (a b : ℝ) (h : ℝ → ℝ) : ℝ := (∫ t in a..b, h t) / (b - a)

/-- Covariance of `h₁, h₂` for `t` uniform on `[a, b]`. -/
def covOn (a b : ℝ) (h₁ h₂ : ℝ → ℝ) : ℝ := avg a b (fun t => h₁ t * h₂ t) - avg a b h₁ * avg a b h₂

/-- Phase metric on `[a, b]` (reference time `t0`): covariance matrix of the phase gradient. -/
def metricOn (s : ℕ) (t0 a b : ℝ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  fun i j => covOn a b (phaseGrad s t0 i) (phaseGrad s t0 j)

/-- Coherent metric over `[0, L]` (reference time `0`). -/
def Gcoh (s : ℕ) (L : ℝ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := metricOn s 0 0 L

/-- Semicoherent metric: mean of the metrics of the `N` equal segments `[kL/N, (k+1)L/N]` of `[0, L]`
(phase reference time `t0`). -/
def Gsemi (s : ℕ) (t0 L : ℝ) (N : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
  (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, metricOn s t0 (k * L / N) ((k + 1) * L / N)

/-- Fractional mismatch of a phase offset `Δ` on `[a, b]`: `1 - |avg_{[a,b]} e^{i φ_Δ}|²`. Since the phase is linear
in `λ`, `φ_{λ+Δ} - φ_λ = φ_Δ` (`PmPhase.phase_add`). -/
def mismatch (s : ℕ) (t0 a b : ℝ) (Δ : Fin (s + 1) → ℝ) : ℝ :=
  1 - ‖(∫ t in a..b, Complex.exp (Complex.I * (phase s t0 Δ t : ℂ))) / ((b - a : ℝ) : ℂ)‖ ^ 2

/-! ## The constant `c(N)` of Eq. (cm) -/

/-- `c(N)² = (5N²-4)(35N⁴-140N²+108)/(3N⁶)`, Eq. (cm). -/
def cSq (N : ℕ) : ℝ :=
  (5 * (N : ℝ) ^ 2 - 4) * (35 * (N : ℝ) ^ 4 - 140 * (N : ℝ) ^ 2 + 108) / (3 * (N : ℝ) ^ 6)

/-- `c(N) = √(c(N)²)`. -/
def cN (N : ℕ) : ℝ := √(cSq N)

/-- `c(∞) = 5√21/3`. -/
def cInf : ℝ := 5 * √21 / 3

/-! ## Parameter box and cell count -/

/-- One day in seconds. -/
def day : ℝ := 86400

/-- Observation span `T_obs = 365 d` (Vernier `planner_shapes.YEAR`). -/
def Tyear : ℝ := 365 * day

/-- Characteristic age `τ = 330` Julian years (Vernier `planner_shapes.REF_TAU_S = 330 · 365.25 d`). -/
def tauRef : ℝ := 330 * (365.25 * day)

/-- Young-supernova-remnant box `f ∈ [20, 1500]`, `ḟ ∈ [-f/τ, 0]`, `f̈ ∈ [0, 5f/τ²]`, points `((f, ḟ), f̈)`. -/
def box (τ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 20 ≤ p.1.1 ∧ p.1.1 ≤ 1500 ∧ -p.1.1 / τ ≤ p.1.2 ∧ p.1.2 ≤ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5 * p.1.1 / τ ^ 2}

/-- Number of unit-mismatch coherent cells of the box over a coherent span `T`: metric volume `∫_box √det Gcoh(T)`. -/
def Ncoh (T τ : ℝ) : ℝ := ∫ _p in box τ, √((Gcoh 2 T).det)

/-- Number of complex samples on two detectors over a span `L` at band `1480 Hz` (sample rate `2 × 1480 s⁻¹`). -/
def nSamples (L : ℝ) : ℝ := 2 * 1480 * L

/-! ## Signal strength model (Sect. 2.1) -/

/-- Orientation factor `g(c) = ((1+c²)²/4 + c²)/0.8`, `c = |cos ι|`. -/
def gOrient (c : ℝ) : ℝ := ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / 0.8

/-- Squared SNR model `ρ² = (4/25) T_data g / D²` (a definition of the model, Sect. 2.1). -/
def rho2 (Tdata g D : ℝ) : ℝ := 4 / 25 * Tdata * g / D ^ 2

/-- Live data of a span `L` on two detectors at duty factor 0.75. -/
def Tdata (L : ℝ) : ℝ := 2 * 0.75 * L

/-- Critical span `L_* = X D² / (0.24 g)` (Sect. 5.1). -/
def Lstar (X g D : ℝ) : ℝ := X * D ^ 2 / (0.24 * g)

/-! ## Amplitudes on intervals (Sect. 3.1) -/

/-- Complex amplitude `Z_{[a,b]}(λ) = ∫_a^b x(t) e^{-i φ_λ(t)} dt` of the cubic phase (`s = 2`, reference time 0). -/
def ampZ (x : ℝ → ℂ) (lam : Fin 3 → ℝ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, x t * Complex.exp (-(Complex.I * (phase 2 0 lam t : ℂ)))

/-- Local kinematics at time `c`, Eq. (local): `(f + ḟ c + f̈ c²/2, ḟ + f̈ c, f̈)`. -/
def localKin (lam : Fin 3 → ℝ) (c : ℝ) : Fin 3 → ℝ :=
  ![lam 0 + lam 1 * c + lam 2 * c ^ 2 / 2, lam 1 + lam 2 * c, lam 2]

/-- Midpoint-referred amplitude of the interval of midpoint `c` and length `ℓ`:
`z(μ) = ∫_{-ℓ/2}^{ℓ/2} x(c+u) e^{-i φ_μ(u)} du`. -/
def zloc (x : ℝ → ℂ) (c ℓ : ℝ) (mu : Fin 3 → ℝ) : ℂ :=
  ∫ u in (-ℓ / 2)..(ℓ / 2), x (c + u) * Complex.exp (-(Complex.I * (phase 2 0 mu u : ℂ)))

/-! ## Incoherent sum of chi-square statistics (Gaussian model) -/

/-- Law of `k` independent standard Gaussian components. -/
def gaussPi (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => gaussianReal 0 1

instance gaussPi_isProb (k : ℕ) : IsProbabilityMeasure (gaussPi k) := by
  unfold gaussPi; infer_instance

/-- Incoherent power sum `S = Σ_j (x_j + a_j)²` (noncentral chi-square with `k` degrees of freedom and noncentrality
`Σ a_j²` under `gaussPi k`). For `N` segments of `2F` statistics, `k = 4N`. -/
def sumSq {k : ℕ} (a : Fin k → ℝ) (x : Fin k → ℝ) : ℝ := ∑ j, (x j + a j) ^ 2

/-- Chebyshev threshold `k + √(2k/α)` (false-alarm probability at most `α`). -/
def chebThr (k : ℕ) (α : ℝ) : ℝ := k + √(2 * k / α)

end GwPaper.Pm
