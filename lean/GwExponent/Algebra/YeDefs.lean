-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs

/-!
# Group Ye: shared definitions (the five-order extension estimate and the k-linear footprints)

Architect: Ye (r54_arch, 2026-12-23). Sub-parts Ya, Yb, Yc, Yd, Yf, Yg, Yh import this file.
Source: `EXTENSION.md` (sect. A-D), `THEOREM.md`,
`THEOREM.md` sect. 1-2. Map of the proof: the design report.

* `yeSgn b` is `+1` for `true`, `-1` for `false`; a sign pattern is `ε : Fin k → Bool`, `yeNet ε = ∑ εᵢ ∈ ℤ`.
* `yeF ε x = ∑ᵢ εᵢ p(xᵢ)` with the cubic phase curve `p = cubicp` (`Footprint/Defs.lean`).
* `yePhase λ y = e^{2πi λ·y}`; `yeExtG ν F f λ = ∫ f(x) e^{2πi λ·F(x)} dν(x)` is the extension operator of a
  general map `F : X → ℝ³`; `yeExt ε f = yeExtG volume (yeF ε) f` is the k-fold signed extension `E_k f` of the note.
* `yeDisc ε t A λ = ∑_J A_J e^{2πi λ·∑ᵢ εᵢ p(t_{Jᵢ})}` is the sampled k-fold sum (no normalisation), `yeFrob A = ∑ |A_J|²`.
* `yeBox L = [-L, L]³` (source parameters), `yeCube k T = [-T, T]ᵏ` (time support).
* `yeRegime L T B t`: sample times `t j = t₀ + m j / B` (`m : Fin n → ℤ` injective: uniform samples at rate `B`, gaps
  allowed, as part Yt's `ytTimes`) in `[-T, T]`, guard `B ≥ 8 L (1 + T)²` (instantaneous frequencies `≤ B/8` on
  `yeBox L`), `T ≥ 2`.
* `yePiece a b m R c δ` (sect. B1/B2): configurations with extreme indices `a` (minimum) and `b` (maximum), diameter in
  `[R, 2R]`, left endpoint in `[c, c + R)`, and index `m` maximising the distance to the nearer endpoint, that distance
  lying in `[δR, 2δR]`.
* Sect. C: `yeEps4 = (+,-,+,-)`, `yeH4 x = (x₀ - x₁) + (x₂ - x₃)` (the first output coordinate), the surfaces
  `yeSurf g (h, v) = (h, h v, h v²/2 + g h)`, the scale-free variable `yeS (H, Y, Z) = (Z - Y²/(2H))/H³` and the weight
  `yeW s = ∫ dz / (√|z(1-z)| √|s - 1/96 - (z-1/2)²/8|)` (value `0` of the integrand at its singular points).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sign `±1` of a Boolean. -/
def yeSgn (b : Bool) : ℝ := if b then 1 else -1

/-- The net sign `∑ᵢ εᵢ` of a sign pattern. -/
def yeNet {k : ℕ} (ε : Fin k → Bool) : ℤ := ∑ i, if ε i then (1 : ℤ) else -1

/-- The signed k-fold sum of points of the cubic phase curve: `∑ᵢ εᵢ p(xᵢ)`. -/
noncomputable def yeF {k : ℕ} (ε : Fin k → Bool) (x : Fin k → ℝ) : ℝ × ℝ × ℝ :=
  ∑ i, yeSgn (ε i) • cubicp (x i)

/-- The phase factor `e^{2πi λ·y}`. -/
noncomputable def yePhase (lam y : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (dot3 lam y : ℂ))

/-- The extension operator of a map `F : X → ℝ³`: `λ ↦ ∫ f(x) e^{2πi λ·F(x)} dν(x)`. -/
noncomputable def yeExtG {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∫ x, f x * yePhase lam (F x) ∂ν

/-- The k-fold signed extension `E_k f(λ) = ∫_{ℝᵏ} f(t) e^{2πi λ·∑ᵢ εᵢ p(tᵢ)} dt` (EXTENSION.md, eq. (1)). -/
noncomputable def yeExt {k : ℕ} (ε : Fin k → Bool) (f : (Fin k → ℝ) → ℂ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  yeExtG volume (yeF ε) f lam

/-- The sampled k-fold signed sum `∑_J A_J e^{2πi λ·∑ᵢ εᵢ p(t_{Jᵢ})}`. -/
noncomputable def yeDisc {k n : ℕ} (ε : Fin k → Bool) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∑ J : Fin k → Fin n, A J * yePhase lam (yeF ε (fun i => t (J i)))

/-- The squared Frobenius norm `∑_J |A_J|²` of a complex k-tensor. -/
noncomputable def yeFrob {k n : ℕ} (A : (Fin k → Fin n) → ℂ) : ℝ := ∑ J, ‖A J‖ ^ 2

/-- The source box `[-L, L]³`. -/
def yeBox (L : ℝ) : Set (ℝ × ℝ × ℝ) := Set.Icc (-L) L ×ˢ (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)

/-- The time cube `[-T, T]ᵏ`. -/
def yeCube (k : ℕ) (T : ℝ) : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-T) T)

/-- The sampling regime: lattice sample times `t j = t₀ + m j / B` (`m` injective: uniform samples at rate `B`, gaps
allowed; the same times as `ytTimes t₀ B m` of part Yt) in `[-T, T]`, guard `B ≥ 8 L (1 + T)²`, `T ≥ 2`, `L ≥ 1`. -/
def yeRegime {n : ℕ} (L T B : ℝ) (t : Fin n → ℝ) : Prop :=
  1 ≤ L ∧ 2 ≤ T ∧ 8 * L * (1 + T) ^ 2 ≤ B ∧ (∀ j, |t j| ≤ T) ∧
    ∃ (t₀ : ℝ) (m : Fin n → ℤ), Function.Injective m ∧ ∀ j, t j = t₀ + (m j : ℝ) / B

/-- Distance of `x i` to the nearer of the two endpoints `x a`, `x b`. -/
def yeNearDist {k : ℕ} (x : Fin k → ℝ) (a b i : Fin k) : ℝ := min (x i - x a) (x b - x i)

/-- The configuration piece of sect. B1/B2: `x a` is the minimum and `x b` the maximum, the diameter lies in `[R, 2R]`,
the left endpoint in `[c, c + R)`, and `m` maximises the distance to the nearer endpoint, which lies in `[δR, 2δR]`. -/
def yePiece {k : ℕ} (a b m : Fin k) (R c δ : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, x a ≤ x i ∧ x i ≤ x b) ∧ R ≤ x b - x a ∧ x b - x a ≤ 2 * R ∧ c ≤ x a ∧ x a < c + R ∧
    (∀ i, yeNearDist x a b i ≤ yeNearDist x a b m) ∧ δ * R ≤ yeNearDist x a b m ∧
    yeNearDist x a b m ≤ 2 * δ * R}

/-- The balanced fourth-order pattern `(+, -, +, -)` of sect. C. -/
def yeEps4 : Fin 4 → Bool := ![true, false, true, false]

/-- The total lag `H = (x₀ - x₁) + (x₂ - x₃)` (the first coordinate of `yeF yeEps4 x`). -/
def yeH4 (x : Fin 4 → ℝ) : ℝ := x 0 - x 1 + (x 2 - x 3)

/-- The signed-lag surfaces of sect. A/C: `(h, v) ↦ (h, h v, h v²/2 + g h)` (`g h = h³/24` gives `cubicP`). -/
noncomputable def yeSurf (g : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.1 * q.2, q.1 * q.2 ^ 2 / 2 + g q.1)

/-- The scale-free variable `s = (Z - Y²/(2H))/H³` at an output `(H, Y, Z)`. -/
noncomputable def yeS (y : ℝ × ℝ × ℝ) : ℝ := (y.2.2 - y.2.1 ^ 2 / (2 * y.1)) / y.1 ^ 3

/-- The integrand of the weight `W` of sect. C. -/
noncomputable def yeWint (s z : ℝ) : ℝ :=
  1 / (Real.sqrt |z * (1 - z)| * Real.sqrt |s - 1 / 96 - (z - 1 / 2) ^ 2 / 8|)

/-- The weight `W(s) = ∫_ℝ dz / (√|z(1-z)| √|s - 1/96 - (z-1/2)²/8|)` of sect. C. -/
noncomputable def yeW (s : ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (yeWint s z)

end GwExponent.Algebra
