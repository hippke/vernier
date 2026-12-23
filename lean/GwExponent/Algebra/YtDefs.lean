-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs

/-!
# Part Yt: continuous-to-sampled transfer of the pair response (definitions)

Source: `THEOREM.md` sect. 2 (sampling paragraph) and
`EXTENSION.md` sect. D (case `k = 2` only).

Goal of the part: prove the hypothesis `htransfer` of `gw_footprint` / `exponent_twelve_gw_footprint`,
`
∫⁻ λ, ‖discResponse t B Kc λ‖ₑ ^ 6 ∂μ ≤ ofReal CT * ofReal ((∑ j k, ‖Kc j k‖²)³)   for every matrix Kc,
`
for lattice sample times `t j = t₀ + m j / B` (`m` injective, so uniform samples with gaps are allowed)
inside a centred interval `|t j| ≤ T/2`, under the guard `B ≥ 1`, `B ≥ 4 L (1 + T)²`, and a source law
`μ ≤ M · Lebesgue|[-L, L]³`, with the explicit constant `CT = ytCT M L`.

Method (the note's, made precise). A band-limited synthesis profile `w = 𝓕⁻¹ b`, where `b` is a smooth bump
with `b = 1` on `[-1/4, 1/4]`, `b = 0` outside `(-1/2, 1/2)`, `0 ≤ b ≤ 1` (Mathlib `ContDiffBump`), is a
Schwartz function (`HasCompactSupport.toSchwartzMap`). The synthesis functions `φ_j(t) = √B w(B(t - t_j))`
* form a Bessel family with bound one (Plancherel for Schwartz functions + orthogonality of `e(m ξ)` on a
  period, `ytBessel`);
* pair with the chirp to `B^{-1/2} e(λ·p(t_j)) (1 + ε_j)`, `|ε_j| ≤ ytDelta L T B`: the linear part of the
  phase is reproduced exactly because `b = 1` on the guarded frequency band, the quadratic and cubic
  remainders cost the absolute moments `ytMom 2`, `ytMom 3` of `w` (`ytAmp`).
The continuous kernel `K(t,u) = ∑ Kc_jk φ_j(t) conj φ_k(u)` has `‖K‖₂² ≤ ‖Kc‖_F²` and its pair response
`R_K(λ) = ∑ Kc_jk a_j conj a_k` differs from `discResponse` by at most `ytE0 ‖Kc‖_F` on the box
(Cauchy–Schwarz over the `n²` entries, `n ≤ BT + 1`). Then `pairResponse_sixth` and
`(x + y)⁶ ≤ 32 (x⁶ + y⁶)` give the claim with `CT = 32 M (32 π² + 8 L³ ytE0⁶)`.

The constant `ytE0` is an explicit expression in the absolute moments of the fixed Schwartz profile `ytW`;
it does not depend on `n, B, T, L, M`.
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ContDiff

namespace GwExponent.Algebra

/-- The frequency-side bump `b`: smooth, `b = 1` on `[-1/4, 1/4]`, `b = 0` outside `(-1/2, 1/2)`, `0 ≤ b ≤ 1`. -/
noncomputable def ytBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The bump as a complex-valued function. -/
noncomputable def ytBumpC (ξ : ℝ) : ℂ := ((ytBump ξ : ℝ) : ℂ)

theorem ytBumpC_hasCompactSupport : HasCompactSupport ytBumpC :=
  ytBump.hasCompactSupport.comp_left Complex.ofReal_zero

theorem ytBumpC_contDiff : ContDiff ℝ ∞ ytBumpC :=
  Complex.ofRealCLM.contDiff.comp ytBump.contDiff

/-- The bump as a Schwartz function. -/
noncomputable def ytBumpS : 𝓢(ℝ, ℂ) :=
  ytBumpC_hasCompactSupport.toSchwartzMap ytBumpC_contDiff

/-- The band-limited synthesis profile `w = 𝓕⁻¹ b` (a Schwartz function with `𝓕 w = b`). -/
noncomputable def ytW : 𝓢(ℝ, ℂ) := 𝓕⁻ ytBumpS

/-- The absolute moments `m_k = ∫ |s|^k |w(s)| ds` of the synthesis profile. -/
noncomputable def ytMom (k : ℕ) : ℝ := ∫ s : ℝ, |s| ^ k * ‖ytW s‖

/-- `δ₀ = π (m₂ + m₃) / 2`: bound for `(1 + T) δ` under the guard. -/
noncomputable def ytDelta0 : ℝ := Real.pi * (ytMom 2 + ytMom 3) / 2

/-- The absolute pointwise error constant `E₀ = 2 δ₀ + δ₀²`. -/
noncomputable def ytE0 : ℝ := 2 * ytDelta0 + ytDelta0 ^ 2

/-- The transfer constant `CT = 32 M (32 π² + 8 L³ E₀⁶)`. -/
noncomputable def ytCT (M L : ℝ) : ℝ := 32 * M * (32 * Real.pi ^ 2 + 8 * L ^ 3 * ytE0 ^ 6)

/-- The source box `[-L, L]³`. -/
def ytBox (L : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (-L) L ×ˢ (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)

/-- Lattice sample times `t j = t₀ + m j / B`. -/
noncomputable def ytTimes {n : ℕ} (t₀ B : ℝ) (m : Fin n → ℤ) : Fin n → ℝ :=
  fun j => t₀ + (m j : ℝ) / B

/-- Uniform sample times at rate `B`, centred at `0`: `t j = (j - (n-1)/2) / B`. -/
noncomputable def ytUniform (n : ℕ) (B : ℝ) : Fin n → ℝ :=
  fun j => ((j : ℝ) - ((n : ℝ) - 1) / 2) / B

/-- The synthesis function of a sample at time `τ`: `φ(t) = √B w(B (t - τ))`. -/
noncomputable def ytPhi (B τ t : ℝ) : ℂ := (Real.sqrt B : ℂ) * ytW (B * (t - τ))

/-- The chirp phasor `e(λ·p(t))`. -/
noncomputable def ytPhase (lam : ℝ × ℝ × ℝ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp t) : ℂ))

/-- The pairing `a(λ) = ∫ φ(t) e(λ·p(t)) dt` of a synthesis function with the chirp. -/
noncomputable def ytAmp (B τ : ℝ) (lam : ℝ × ℝ × ℝ) : ℂ :=
  ∫ t : ℝ, ytPhi B τ t * ytPhase lam t

/-- The synthesised continuous kernel `K(t, u) = ∑ⱼₖ Kc_jk φ_j(t) conj(φ_k(u))`. -/
noncomputable def ytKernel {n : ℕ} (B : ℝ) (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (q : ℝ × ℝ) : ℂ :=
  ∑ j, ∑ k, Kc j k * ytPhi B (t j) q.1 * (starRingEnd ℂ) (ytPhi B (t k) q.2)

/-- The instantaneous frequency `λ·p'(τ) = λ₁ + λ₂ τ + λ₃ τ²/2`. -/
noncomputable def ytFreq (lam : ℝ × ℝ × ℝ) (τ : ℝ) : ℝ := lam.1 + lam.2.1 * τ + lam.2.2 * τ ^ 2 / 2

/-- The Taylor remainder of the phase: `λ·p(τ+σ) - λ·p(τ) - (λ·p'(τ)) σ`. -/
noncomputable def ytRem (lam : ℝ × ℝ × ℝ) (τ σ : ℝ) : ℝ :=
  (lam.2.1 + lam.2.2 * τ) * σ ^ 2 / 2 + lam.2.2 * σ ^ 3 / 6

/-- The per-sample pairing error `δ = 2π L ((1 + T) m₂ / B² + m₃ / B³)`. -/
noncomputable def ytDelta (L T B : ℝ) : ℝ :=
  2 * Real.pi * L * ((1 + T) * ytMom 2 / B ^ 2 + ytMom 3 / B ^ 3)

/-- Squared Frobenius norm of a complex matrix. -/
noncomputable def ytFrob {n : ℕ} (Kc : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ j, ∑ k, ‖Kc j k‖ ^ 2

end GwExponent.Algebra
