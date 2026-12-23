-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YtDefs

/-!
# Part Yf: continuous-to-sampled transfer for every order `k ≤ 5` (definitions)

Designer: Yf (r54_arch, 2026-12-23). Target: `yf_transfer` in `YfMain.lean` (frozen by the Ye architect).
Source: `EXTENSION.md` sect. D (second paragraph), `THEOREM.md`
sect. 2.

Reused from part Yt (`YtDefs.lean`): the band-limited Schwartz profile `ytW` (`𝓕 ytW = b`, `b = 1` on `[-1/4, 1/4]`),
the synthesis functions `ytPhi B τ t = √B w(B (t - τ))`, the chirp phasor `ytPhase`, the pairing `ytAmp`, the lattice
times `ytTimes`, the moments `ytMom` and the per-sample pairing error `ytDelta`.

* `yfPsi b B τ` is `φ_τ` for the sign `b = true` and `conj φ_τ` for `b = false`; `yfPh b λ t` is `e(λ·p(t))` resp. its
  conjugate. Then `yfAmp b B τ λ = ∫ yfPsi b B τ · yfPh b λ` is `ytAmp` resp. `conj ytAmp` (no realness of `ytW` needed).
* `yfKer ε B t A x = ∑_J A_J ∏ᵢ yfPsi (εᵢ) B (t_{Jᵢ}) (xᵢ)` is the synthesised k-kernel (not compactly supported),
  `yfKerC ε B t A T` its restriction to the cube `[-(T+1), T+1]ᵏ` (the kernel fed to the continuous hypothesis).
* Constants (all absolute or depending only on `k` and `L`):
  `yfDel1 = π (m₂ + m₃)/16` (bound for the pairing error `δ = ytDelta L (2T) B` in the regime),
  `yfErrE k L T B = (exp (k δ) - 1) + k m₀^{k-1} m₂ / B²` (relative pointwise error per tensor entry: pairing + tail),
  `yfC2 k = k e^{k yfDel1} 4π (m₂ + m₃) + k m₀^{k-1} m₂`, `yfC3 k = yfC2 k / 8`,
  `yfCf k L a = 2^{12/k - 1} (2^a + 8 L³ yfC3(k)^{12/k})` (the constant `C_f` of `yf_transfer`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Synthesis function with sign: `φ_τ` for `true`, `conj φ_τ` for `false`. -/
noncomputable def yfPsi (b : Bool) (B τ t : ℝ) : ℂ :=
  if b then ytPhi B τ t else (starRingEnd ℂ) (ytPhi B τ t)

/-- Chirp phasor with sign: `e(λ·p(t))` for `true`, `conj e(λ·p(t)) = e(-λ·p(t))` for `false`. -/
noncomputable def yfPh (b : Bool) (lam : ℝ × ℝ × ℝ) (t : ℝ) : ℂ :=
  if b then ytPhase lam t else (starRingEnd ℂ) (ytPhase lam t)

/-- Signed pairing `∫ yfPsi b B τ t · yfPh b λ t dt` (equal to `ytAmp` or `conj ytAmp`). -/
noncomputable def yfAmp (b : Bool) (B τ : ℝ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∫ t : ℝ, yfPsi b B τ t * yfPh b lam t

/-- The synthesised k-kernel `x ↦ ∑_J A_J ∏ᵢ yfPsi (εᵢ) B (t_{Jᵢ}) (xᵢ)`. -/
noncomputable def yfKer {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (x : Fin k → ℝ) : ℂ :=
  ∑ J : Fin k → Fin n, A J * ∏ i, yfPsi (ε i) B (t (J i)) (x i)

/-- The synthesised kernel restricted to the cube `[-(T+1), T+1]ᵏ`. -/
noncomputable def yfKerC {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (T : ℝ) : (Fin k → ℝ) → ℂ :=
  Set.indicator (yeCube k (T + 1)) (yfKer ε B t A)

/-- Absolute bound `π (m₂ + m₃) / 16` for the pairing error `ytDelta L (2T) B` in the regime `B ≥ 8 L (1+T)²`. -/
noncomputable def yfDel1 : ℝ := Real.pi * (ytMom 2 + ytMom 3) / 16

/-- Relative pointwise error per tensor entry: `(exp (k δ) - 1) + k m₀^{k-1} m₂ / B²`, `δ = ytDelta L (2T) B`. -/
noncomputable def yfErrE (k : ℕ) (L T B : ℝ) : ℝ :=
  (Real.exp (k * ytDelta L (2 * T) B) - 1) + k * ytMom 0 ^ (k - 1) * ytMom 2 / B ^ 2

/-- `yfC2 k = k e^{k yfDel1} 4π (m₂ + m₃) + k m₀^{k-1} m₂`: `yfErrE k L T B ≤ yfC2 k · L (1+T) / B²`. -/
noncomputable def yfC2 (k : ℕ) : ℝ :=
  k * Real.exp (k * yfDel1) * (4 * Real.pi * (ytMom 2 + ytMom 3)) + k * ytMom 0 ^ (k - 1) * ytMom 2

/-- `yfC3 k = yfC2 k / 8`: `(√n)^k yfErrE k L T B ≤ yfC3 k (√B)^k` in the regime. -/
noncomputable def yfC3 (k : ℕ) : ℝ := yfC2 k / 8

/-- The constant `C_f = 2^{12/k - 1} (2^a + 8 L³ yfC3(k)^{12/k})` of `yf_transfer`. -/
noncomputable def yfCf (k : ℕ) (L : ℝ) (a : ℕ) : ℝ :=
  2 ^ ((12 : ℝ) / k - 1) * (2 ^ a + 8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k))

theorem yeBox_eq_ytBox (L : ℝ) : yeBox L = ytBox L := rfl

end GwExponent.Algebra
