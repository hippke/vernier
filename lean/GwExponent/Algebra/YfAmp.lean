-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfAmpT

/-!
# Part Yf, package `YfAmp`: the signed pairing for both signs

Source: EXTENSION.md sect. D (sign pattern `ε`; the conjugate sign pairs `conj φ_j` with `e(-λ·p)`).

Statement. `yf_amp`: for `b : Bool`, under the hypotheses of `yf_amp_true`:
`yfAmp b B τ λ = B^{-1/2} · yfPh b λ τ · (1 + r)` with `‖r‖ ≤ ytDelta L (2T) B`.

Plan. `obtain ⟨r, hr, he⟩ := yf_amp_true hL hB hB4 hlam hτ`. `cases b`:
* `true`: `⟨r, hr, by rw [yfAmp_true, he]; simp [yfPh]⟩`.
* `false`: take `conj r`; `‖conj r‖ = ‖r‖` (`RCLike.norm_conj`); `rw [yfAmp_false, he]`; `simp only [yfPh, map_mul,
  map_add, map_one, map_inv₀, Complex.conj_ofReal]` (the factor `(√B : ℂ)⁻¹` is real, so fixed by `conj`), `Bool.false_eq_true`,
  `if_false`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_amp (b : Bool) {L T B τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hlam : lam ∈ yeBox L) (hτ : |τ| ≤ T) :
    ∃ r : ℂ, ‖r‖ ≤ ytDelta L (2 * T) B ∧
      yfAmp b B τ lam = ((Real.sqrt B : ℂ))⁻¹ * yfPh b lam τ * (1 + r) := by
  obtain ⟨r, hr, he⟩ := yf_amp_true hL hB hB4 hlam hτ
  cases b with
  | true =>
    exact ⟨r, hr, by rw [yfAmp_true, he]; simp [yfPh]⟩
  | false =>
    refine ⟨(starRingEnd ℂ) r, by rw [RCLike.norm_conj]; exact hr, ?_⟩
    rw [yfAmp_false, he]
    simp [yfPh, map_mul, map_add, map_one, map_inv₀, Complex.conj_ofReal]

end GwExponent.Algebra
