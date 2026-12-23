-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDensity
import GwExponent.Algebra.XqSymm
import GwExponent.Algebra.XqHolder

/-!
# Part Xq: spectral tail incoherent loss for functions of 1-dim powers (package `XqBig`)

Source: `CROSSCORR.md` Thm CC Step 2 and Lemma STIL (sect. 3). For a measurable
`0 ≤ G ≤ 1` on `β → ℝ` that depends only on `(|wᵢ|)ᵢ` (a function of the 1-dim powers `wᵢ²`), every shift `m` and
`λ > 1` with `λ mᵢ² < 1`:
  `E G(Z + m) ≤ (E G(Z))^{1 - 1/λ} exp(∑ λ mᵢ⁴ / (4 (1 - λ mᵢ²)))`,  `Z ∼ gNull β`.

Proof plan.
1. `xq_shift_lintegral m (ofReal ∘ G)`: `∫⁻ ofReal (G (z + m)) = ∫⁻ ofReal (G w) * ofReal (∏ exp (mᵢwᵢ - mᵢ²/2))`.
2. `xq_symm_cosh` (evenness from `hGe`): replace the product by `∏ cosh(mᵢwᵢ) e^{-mᵢ²/2}`.
3. Pointwise `cosh(mᵢwᵢ) e^{-mᵢ²/2} ≤ exp(mᵢ²wᵢ²/2 - mᵢ²/2)` (`Real.cosh_le_exp_half_sq`, `(mᵢwᵢ)² = mᵢ²wᵢ²`,
   `Real.exp_add`), product of nonnegative terms (`Finset.prod_le_prod`), `ENNReal.ofReal_le_ofReal`,
   `lintegral_mono`.
4. `xq_holder_chi`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem xq_big_holder {β : Type*} [Fintype β] (G : (β → ℝ) → ℝ) (hG : Measurable G)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1) (hGe : ∀ z w : β → ℝ, (∀ i, |z i| = |w i|) → G z = G w)
    (m : β → ℝ) {lam : ℝ} (hlam : 1 < lam) (hm : ∀ i, lam * m i ^ 2 < 1) :
    ∫⁻ z, ENNReal.ofReal (G (z + m)) ∂(gNull β) ≤
      ENNReal.ofReal ((∫ z, G z ∂(gNull β)) ^ (1 - 1 / lam) *
        Real.exp (∑ i, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))) := by
  have hf : Measurable (fun z => ENNReal.ofReal (G z)) := hG.ennreal_ofReal
  have hfe : ∀ z w : β → ℝ, (∀ i, |z i| = |w i|) →
      (fun u => ENNReal.ofReal (G u)) z = (fun u => ENNReal.ofReal (G u)) w :=
    fun z w h => congrArg ENNReal.ofReal (hGe z w h)
  -- Step 1: translation by `m` becomes a density.
  have h1 : ∫⁻ z, ENNReal.ofReal (G (z + m)) ∂(gNull β) =
      ∫⁻ w, ENNReal.ofReal (G w) * ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2))
        ∂(gNull β) :=
    xq_shift_lintegral m (fun z => ENNReal.ofReal (G z)) hf
  -- Step 2: evenness of `G` lets us replace the exponential by the cosh product.
  have h2 : ∫⁻ w, ENNReal.ofReal (G w) * ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2))
        ∂(gNull β) =
      ∫⁻ w, ENNReal.ofReal (G w) *
        ENNReal.ofReal (∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))) ∂(gNull β) :=
    xq_symm_cosh (fun z => ENNReal.ofReal (G z)) hf hfe m
  -- Step 3: pointwise `cosh x e^{-a} ≤ e^{x²/2 - a}` with `x = mᵢwᵢ`, `a = mᵢ²/2`.
  have h3 : ∫⁻ w, ENNReal.ofReal (G w) *
        ENNReal.ofReal (∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))) ∂(gNull β) ≤
      ∫⁻ w, ENNReal.ofReal (G w) *
        ENNReal.ofReal (∏ i, Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2)) ∂(gNull β) := by
    apply lintegral_mono
    intro w
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    apply ENNReal.ofReal_le_ofReal
    have hterm : ∀ i : β, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2)) ≤
        Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2) := by
      intro i
      have hc : Real.cosh (m i * w i) ≤ Real.exp ((m i * w i) ^ 2 / 2) :=
        Real.cosh_le_exp_half_sq (m i * w i)
      have he : 0 ≤ Real.exp (-(m i ^ 2 / 2)) := (Real.exp_pos _).le
      calc Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))
          ≤ Real.exp ((m i * w i) ^ 2 / 2) * Real.exp (-(m i ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hc he
        _ = Real.exp (m i ^ 2 * w i ^ 2 / 2 - m i ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le)
      (fun i _ => hterm i)
  -- Step 4: Hölder with the chi-square likelihood bound.
  rw [h1, h2]
  exact le_trans h3 (xq_holder_chi G hG hG0 hG1 m hlam hm)

end GwExponent.Algebra
