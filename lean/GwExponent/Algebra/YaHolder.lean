-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaHolderExp

/-!
# Part Ya, package YaHolder: Hölder between `L²` and `L⁴` (= `ya_holder_two_four`)

Statement: for `0 ≤ θ ≤ 1`, `1/q = (1-θ)/2 + θ/4` and a.e.-measurable `G : Z → ℂ`,
`∫⁻ |G|^q ≤ (∫⁻ |G|²)^{(1-θ)q/2} (∫⁻ |G|⁴)^{θq/4}` in `ℝ≥0∞` (no finiteness assumptions; endpoint cases included).
Source: `EXTENSION.md` sect. B2/C (interpolation of the `L²` and `L⁴` bounds, exactly scale invariant).

Proof plans.
* `yaHolder_interior` (`0 < θ < 1`, about 35 lines). Put `a = (1-θ) q`, `b = θ q` (both `> 0` by
  `yaHolder_q_pos`), `u z = ‖G z‖ₑ`, `hu : AEMeasurable u ρ := hG.enorm`.
  1. Pointwise `u ^ q = u ^ a * u ^ b`: `a + b = q` (`ring`), `ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le`.
  2. `ENNReal.lintegral_mul_le_Lp_mul_Lq ρ (yaHolder_conj q θ hθ0 hθ1 hq0 (yaHolder_exp_sum ..))
     (hu.pow_const a) (hu.pow_const b)` (`AEMeasurable.pow_const` for rpow).
  3. Simplify the factors: `(u ^ a) ^ (1 / ((1-θ) q / 2)) = u ^ (2:ℝ)` (`← ENNReal.rpow_mul`, `field_simp` on the exponent
     `a * (1 / (a/2)) = 2`), likewise `(u ^ b) ^ (1 / (θ q / 4)) = u ^ (4:ℝ)`; and the outer exponents
     `1 / (1 / ((1-θ) q / 2)) = (1-θ) * q / 2` (`one_div_one_div`), `1 / (1 / (θ q / 4)) = θ * q / 4`.
     Use `lintegral_congr` for the integrands.
* `yaHolder_two_four` (about 20 lines): `rcases hθ0.eq_or_lt` and `hθ1.eq_or_lt`:
  `θ = 0`: `yaHolder_q_zero` gives `q = 2`; `subst`; the right side is `(∫⁻ u^2)^((1-0)*2/2) * (∫⁻ u^4)^(0*2/4)`;
  `norm_num` reduces the exponents to `1` and `0`; `ENNReal.rpow_one`, `ENNReal.rpow_zero`, `mul_one` (note `⊤ ^ 0 = 1`).
  `θ = 1`: `q = 4`, symmetric (`one_mul`). Otherwise `yaHolder_interior`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Hölder with conjugate exponents `1/A`, `1/B` (`A + B = 1`) for `u^q = u^(2A) * u^(4B)`, with `q = 2A + 4B`:
`∫⁻ u^q ≤ (∫⁻ u^2)^A * (∫⁻ u^4)^B`. -/
private theorem yaHolder_gen_aux {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (u : Z → ℝ≥0∞)
    (hu : AEMeasurable u ρ) (q A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hsum : A + B = 1)
    (hq : q = 2 * A + 4 * B) :
    ∫⁻ z, u z ^ q ∂ρ ≤ (∫⁻ z, u z ^ (2 : ℝ) ∂ρ) ^ A * (∫⁻ z, u z ^ (4 : ℝ) ∂ρ) ^ B := by
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  have hconj : Real.HolderConjugate (1 / A) (1 / B) := Real.holderConjugate_one_div hA hB hsum
  have hf : AEMeasurable (fun z => u z ^ (2 * A)) ρ := hu.pow_const _
  have hg : AEMeasurable (fun z => u z ^ (4 * B)) ρ := hu.pow_const _
  have hpt : ∀ z, u z ^ q = u z ^ (2 * A) * u z ^ (4 * B) := by
    intro z
    rw [hq, ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
  have hlhs : ∫⁻ z, u z ^ q ∂ρ = ∫⁻ z, (fun z => u z ^ (2 * A)) z * (fun z => u z ^ (4 * B)) z ∂ρ :=
    lintegral_congr hpt
  have e1 : ∀ z, (u z ^ (2 * A)) ^ (1 / A) = u z ^ (2 : ℝ) := by
    intro z
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e2 : ∀ z, (u z ^ (4 * B)) ^ (1 / B) = u z ^ (4 : ℝ) := by
    intro z
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  rw [hlhs]
  refine le_trans (ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hconj hf hg) (le_of_eq ?_)
  simp only [e1, e2, one_div_one_div]

/-- Hölder between `L²` and `L⁴`, interior case `0 < θ < 1`. -/
theorem yaHolder_interior {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (G : Z → ℂ)
    (hG : AEMeasurable G ρ) (q θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) :
    ∫⁻ z, ‖G z‖ₑ ^ q ∂ρ ≤
      (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ) ^ ((1 - θ) * q / 2) * (∫⁻ z, ‖G z‖ₑ ^ (4 : ℝ) ∂ρ) ^ (θ * q / 4) := by
  have hq0 : 0 < q := yaHolder_q_pos q θ hθ0.le hθ1.le hq
  have hsum : (1 - θ) * q / 2 + θ * q / 4 = 1 := yaHolder_exp_sum q θ hθ0.le hθ1.le hq
  have hA : 0 < (1 - θ) * q / 2 := div_pos (mul_pos (sub_pos.2 hθ1) hq0) two_pos
  have hB : 0 < θ * q / 4 := div_pos (mul_pos hθ0 hq0) (by norm_num)
  exact yaHolder_gen_aux ρ (fun z => ‖G z‖ₑ) hG.eNorm q ((1 - θ) * q / 2) (θ * q / 4) hA hB hsum
    (by ring)

/-- Hölder between `L²` and `L⁴` (= `ya_holder_two_four`). -/
theorem yaHolder_two_four {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (G : Z → ℂ)
    (hG : AEMeasurable G ρ) (q θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) :
    ∫⁻ z, ‖G z‖ₑ ^ q ∂ρ ≤
      (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ) ^ ((1 - θ) * q / 2) * (∫⁻ z, ‖G z‖ₑ ^ (4 : ℝ) ∂ρ) ^ (θ * q / 4) := by
  rcases hθ0.eq_or_lt with h0 | h0
  · -- endpoint θ = 0: q = 2, the right side is (∫⁻ u²)^1 * (∫⁻ u⁴)^0
    have hθ : θ = 0 := h0.symm
    have hq2 : q = 2 := yaHolder_q_zero q θ hθ hq
    have e1 : (1 - θ) * q / 2 = 1 := by rw [hθ, hq2]; norm_num
    have e2 : θ * q / 4 = 0 := by rw [hθ]; ring
    rw [e1, e2, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one, hq2]
  · rcases hθ1.eq_or_lt with h1 | h1
    · -- endpoint θ = 1: q = 4, the right side is (∫⁻ u²)^0 * (∫⁻ u⁴)^1
      have hq4 : q = 4 := yaHolder_q_one q θ h1 hq
      have e1 : (1 - θ) * q / 2 = 0 := by rw [h1]; ring
      have e2 : θ * q / 4 = 1 := by rw [h1, hq4]; norm_num
      rw [e1, e2, ENNReal.rpow_one, ENNReal.rpow_zero, one_mul, hq4]
    · exact yaHolder_interior ρ G hG q θ h0 h1 hq

end GwExponent.Algebra
