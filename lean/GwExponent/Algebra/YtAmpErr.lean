-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtAmpCV
import GwExponent.Algebra.YtFourier
import GwExponent.Algebra.YtTaylor

/-!
# Part Yt, package `YtAmpErr`: the chirp pairing is the sampled phasor up to `B^{-1/2} δ`

Source: THEOREM.md sect. 2 ("equals B^{-1/2} times the phasor at the center, up to an error inside the
parentheses of size O((1+T)B^{-2} + B^{-3}) ... retaining the exact linear phase and bounding the quadratic and
cubic remainder by absolute moments of w"); EXTENSION.md sect. D.

Statement. `ytAmp_approx`: for `λ ∈ [-L, L]³`, `|τ| ≤ T/2`, `B > 0`, `4 L (1+T)² ≤ B`:
`a(λ) = B^{-1/2} e(λ·p(τ)) (1 + ε)` with `|ε| ≤ δ = 2π L ((1 + T) m₂ / B² + m₃ / B³)`.

Plan. Let `f = ytFreq lam τ`, `r s = ytRem lam τ (s / B)`, `E x = Complex.exp (2π I x)`.
1. `ytAmp_eq hB`, then `ytPhase_add lam τ (s / B)`: integrand `= e(λ·p(τ)) * (w s * E(f (s/B)) * E(r s))`;
   pull `e(λ·p(τ))` out (`integral_const_mul`).
2. Write `E(r s) = 1 + (E(r s) - 1)` and split (`mul_add`, `integral_add`; integrability:
   `ytW_integrable.mul_bdd`/`Integrable.bdd_mul` with `‖E(·)‖ = 1`, continuity for measurability).
3. Main term: `f (s/B) = (f/B) * s` (`ring`), `ytW_pair_one` with `|f / B| ≤ 1/4`
   (`abs_div`, `abs_of_pos hB`, `yt_freq_le`, `div_le_iff₀`, `hB4`, `linarith`). So it equals `1`.
4. `ε := ∫ w s * E(f s / B) * (E(r s) - 1)`. Bound: `norm_integral_le_of_norm_le` (or
   `norm_integral_le_integral_norm` + `integral_mono`) with the majorant
   `s ↦ 2π L ((1+T) / B² * (|s|² ‖w s‖) + 1 / B³ * (|s|³ ‖w s‖))` (integrable: `ytMom_integrable 2`, `3`);
   pointwise: `‖E(f s/B)‖ = 1`; `‖E x - 1‖ ≤ 2π |x|` from `Real.norm_exp_I_mul_ofReal_sub_one_le` (`‖exp (I * x) - 1‖ ≤ ‖x‖`)
   (rewrite `2π I x = I * ↑(2π x)`); `|r s| ≤ L ((1+T) (s/B)² + |s/B|³)` (`yt_rem_le`), `div_pow`, `abs_div`.
   Then `integral_add`, `integral_const_mul`, `ytMom` (unfold, `sq_abs`/`pow_abs`) and `ytDelta` (unfold, ring).
5. Assemble: `a = (√B)⁻¹ * (e(λ·p(τ)) * (1 + ε))`, `ring`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

/-- The unit-modulus exponential `e(x) = exp (2π i x)` of a real `x`. -/
private theorem norm_e (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- `‖e(x) - 1‖ ≤ 2π |x|`. -/
private theorem norm_e_sub_one_le (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ ≤ 2 * Real.pi * |x| := by
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  refine h.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos Real.pi_pos]

private theorem continuous_e (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun s => Complex.exp (2 * Real.pi * Complex.I * ((g s : ℝ) : ℂ))) := by
  fun_prop

theorem ytAmp_approx {L T B τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hlam : lam ∈ ytBox L) (hτ : |τ| ≤ T / 2) :
    ∃ ε : ℂ, ‖ε‖ ≤ ytDelta L T B ∧
      ytAmp B τ lam = ((Real.sqrt B : ℂ))⁻¹ * ytPhase lam τ * (1 + ε) := by
  set f := ytFreq lam τ with hf
  set e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) with he
  set g : ℝ → ℂ := fun s => ytW s * e (f / B * s) with hg
  set r : ℝ → ℝ := fun s => ytRem lam τ (s / B) with hr
  set h : ℝ → ℂ := fun s => e (r s) - 1 with hh
  have hfB : |f / B| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
    have := yt_freq_le (T := T) hL hlam hτ
    linarith
  have hgint : Integrable g := by
    refine ytW_integrable.norm.mono' ?_ ?_
    · exact (ytW_continuous.mul (continuous_e (fun s => f / B * s) (by fun_prop))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      simp only [hg, he, norm_mul, norm_e, mul_one, le_refl]
  have hrc : Continuous r := by
    simp only [hr, ytRem]; fun_prop
  have hghint : Integrable (fun s => g s * h s) := by
    have hmaj : Integrable (fun s => 2 * ‖ytW s‖) := ytW_integrable.norm.const_mul 2
    refine hmaj.mono' ?_ ?_
    · have : Continuous g := ytW_continuous.mul (continuous_e (fun s => f / B * s) (by fun_prop))
      have : Continuous h := (continuous_e r hrc).sub continuous_const
      fun_prop
    · refine Filter.Eventually.of_forall fun s => ?_
      have h1 : ‖g s‖ = ‖ytW s‖ := by simp only [hg, he, norm_mul, norm_e, mul_one]
      have h2 : ‖h s‖ ≤ 2 := by
        simp only [hh, he]
        calc _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((r s : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [norm_e]; simp; norm_num
      rw [norm_mul, h1]
      nlinarith [norm_nonneg (ytW s)]
  -- integrand decomposition
  have hdecomp : ∀ s : ℝ, ytW s * ytPhase lam (τ + s / B) =
      ytPhase lam τ * (g s + g s * h s) := by
    intro s
    rw [ytPhase_add]
    have : f * (s / B) = f / B * s := by ring
    simp only [hg, hh, he, hr, hf] at *
    rw [this]
    ring
  have hmain : ∫ s, g s = 1 := by
    simp only [hg, he]
    have := ytW_pair_one hfB
    simpa using this
  refine ⟨∫ s, g s * h s, ?_, ?_⟩
  · -- bound
    have hmaj : Integrable (fun s : ℝ => 2 * Real.pi * L *
        ((1 + T) / B ^ 2 * (|s| ^ 2 * ‖ytW s‖) + 1 / B ^ 3 * (|s| ^ 3 * ‖ytW s‖))) :=
      (((ytMom_integrable 2).const_mul _).add ((ytMom_integrable 3).const_mul _)).const_mul _
    have hle : ‖∫ s, g s * h s‖ ≤ ∫ s, 2 * Real.pi * L *
        ((1 + T) / B ^ 2 * (|s| ^ 2 * ‖ytW s‖) + 1 / B ^ 3 * (|s| ^ 3 * ‖ytW s‖)) := by
      refine norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall fun s => ?_)
      have h1 : ‖g s‖ = ‖ytW s‖ := by simp only [hg, he, norm_mul, norm_e, mul_one]
      have h2 : ‖h s‖ ≤ 2 * Real.pi * (L * ((1 + T) * (s / B) ^ 2 + |s / B| ^ 3)) := by
        have := norm_e_sub_one_le (r s)
        have h3 := yt_rem_le (T := T) hL hlam hτ (s / B)
        calc ‖h s‖ ≤ 2 * Real.pi * |r s| := this
          _ ≤ _ := by gcongr
      rw [norm_mul, h1]
      calc ‖ytW s‖ * ‖h s‖ ≤ ‖ytW s‖ * (2 * Real.pi * (L * ((1 + T) * (s / B) ^ 2 + |s / B| ^ 3))) :=
            by gcongr
        _ = _ := by
          rw [abs_div, abs_of_pos hB, div_pow, div_pow, sq_abs]
          field_simp
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (((ytMom_integrable 2).const_mul _))
      ((ytMom_integrable 3).const_mul _), integral_const_mul, integral_const_mul]
    simp only [ytDelta, ytMom]
    ring
  · have hc : ∫ s, ytW s * ytPhase lam (τ + s / B) = ytPhase lam τ * (1 + ∫ s, g s * h s) := by
      simp_rw [hdecomp]
      rw [integral_const_mul, integral_add hgint hghint, hmain]
    rw [ytAmp_eq hB, hc]
    ring

end GwExponent.Algebra
