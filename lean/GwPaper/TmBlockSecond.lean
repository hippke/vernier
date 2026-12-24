-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBlockBasic

/-!
# Tm: second moment of the U(1) block ratio

E0[blockLR lam ²] = (2π)⁻¹ ∫₀^{2π} exp(lam cos θ) dθ = `circAvg lam` (= I₀(lam)).

Proof plan (about 150 lines).
1. `blockLR lam g ^ 2 = (2π)⁻² ∫∫ exp(√lam ⟨g, u_ψ + u_ψ'⟩ − lam) dψ dψ'` (`sq`, `intervalIntegral.integral_mul_const`,
   product of two interval integrals as a double integral: `intervalIntegral_mul_intervalIntegral`-style rewriting or
   `MeasureTheory.integral_prod_mul` on `[0,2π]²`).
2. Integrate in `g` and swap (Fubini; domination by `exp(2√lam(|g₁|+|g₂|))`): for fixed `ψ, ψ'`,
   E exp(√lam ⟨g, u_ψ + u_ψ'⟩) = exp(lam |u_ψ + u_ψ'|²/2) = exp(lam (1 + cos(ψ − ψ'))) (`integral_exp_gauss2`,
   `Real.cos_sub`, `cos² + sin² = 1`). With the factor `exp(−lam)`: `exp(lam cos(ψ − ψ'))`.
3. `∫₀^{2π} exp(lam cos(ψ − ψ')) dψ = ∫₀^{2π} exp(lam cos θ) dθ` for every ψ' (periodicity:
   `Function.Periodic.intervalIntegral_add_eq` with `Real.cos_periodic`, after `intervalIntegral.integral_comp_sub_right`).
4. Collect constants: (2π)⁻² · 2π · ∫₀^{2π} exp(lam cos θ) = circAvg lam.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

private def tmsF (lam : ℝ) (ψ : ℝ) (g : ℝ × ℝ) : ℝ :=
  Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2)

private def tmsE (c : ℝ) (g : ℝ × ℝ) : ℝ := Real.exp (c * |g.1|) * Real.exp (c * |g.2|)

private lemma tms_int1 (c : ℝ) : Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine Integrable.mono' ((integrable_exp_mul_gaussianReal c).add
    (integrable_exp_mul_gaussianReal (-c))) (by fun_prop) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := Real.exp_pos (c * x)
  have h2 := Real.exp_pos (-c * x)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · simp only [Pi.add_apply]; linarith
  · simp only [Pi.add_apply]; rw [show c * -x = -c * x by ring]; linarith

private lemma tmsE_int (c : ℝ) : Integrable (tmsE c) gauss2 :=
  Integrable.mul_prod (tms_int1 c) (tms_int1 c)

private lemma tmsE_pos (c : ℝ) (g : ℝ × ℝ) : 0 < tmsE c g := by unfold tmsE; positivity

private lemma tmsE_mul (c : ℝ) (g : ℝ × ℝ) : tmsE c g * tmsE c g = tmsE (2 * c) g := by
  unfold tmsE
  rw [show 2 * c * |g.1| = c * |g.1| + c * |g.1| by ring,
    show 2 * c * |g.2| = c * |g.2| + c * |g.2| by ring, Real.exp_add, Real.exp_add]
  ring

private lemma tmsF_le (lam ψ : ℝ) (hlam : 0 ≤ lam) (g : ℝ × ℝ) :
    tmsF lam ψ g ≤ tmsE (Real.sqrt lam) g := by
  unfold tmsF tmsE
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set a := Real.sqrt lam
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hc : g.1 * Real.cos ψ ≤ |g.1| := by
    calc g.1 * Real.cos ψ ≤ |g.1 * Real.cos ψ| := le_abs_self _
      _ = |g.1| * |Real.cos ψ| := abs_mul _ _
      _ ≤ |g.1| * 1 := by gcongr; exact Real.abs_cos_le_one ψ
      _ = |g.1| := mul_one _
  have hs : g.2 * Real.sin ψ ≤ |g.2| := by
    calc g.2 * Real.sin ψ ≤ |g.2 * Real.sin ψ| := le_abs_self _
      _ = |g.2| * |Real.sin ψ| := abs_mul _ _
      _ ≤ |g.2| * 1 := by gcongr; exact Real.abs_sin_le_one ψ
      _ = |g.2| := mul_one _
  nlinarith [mul_le_mul_of_nonneg_left hc ha0, mul_le_mul_of_nonneg_left hs ha0]

private lemma tmsF_pos (lam ψ : ℝ) (g : ℝ × ℝ) : 0 < tmsF lam ψ g := Real.exp_pos _

private lemma blockLR_eq (lam : ℝ) (g : ℝ × ℝ) :
    blockLR lam g = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmsF lam ψ g := rfl

private lemma blockLR_le (lam : ℝ) (hlam : 0 ≤ lam) (g : ℝ × ℝ) :
    blockLR lam g ≤ tmsE (Real.sqrt lam) g := by
  have hb : ‖∫ ψ in (0 : ℝ)..2 * π, tmsF lam ψ g‖ ≤ tmsE (Real.sqrt lam) g * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun ψ _ => ?_)
    rw [Real.norm_of_nonneg (tmsF_pos _ _ _).le]
    exact tmsF_le lam ψ hlam g
  rw [sub_zero, abs_of_pos (by positivity)] at hb
  rw [blockLR_eq]
  calc (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmsF lam ψ g
      ≤ (2 * π)⁻¹ * ‖∫ ψ in (0 : ℝ)..2 * π, tmsF lam ψ g‖ := by
        gcongr; exact Real.le_norm_self _
    _ ≤ (2 * π)⁻¹ * (tmsE (Real.sqrt lam) g * (2 * π)) := by gcongr
    _ = tmsE (Real.sqrt lam) g := by field_simp

/-- Fubini swap for a continuous integrand dominated by `tmsE c`. -/
private lemma tms_swap (h : ℝ → ℝ × ℝ → ℝ) (hc : Continuous (Function.uncurry h)) (c : ℝ)
    (hb : ∀ ψ g, |h ψ g| ≤ tmsE c g) :
    ∫ g, (∫ ψ in (0 : ℝ)..2 * π, h ψ g) ∂gauss2 = ∫ ψ in (0 : ℝ)..2 * π, ∫ g, h ψ g ∂gauss2 := by
  have hint : Integrable (Function.uncurry h)
      ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := by
      rw [Set.uIoc_of_le (by positivity)]; infer_instance
    have hD : Integrable (fun p : ℝ × (ℝ × ℝ) => (1 : ℝ) * tmsE c p.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) :=
      Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := tmsE c) (integrable_const _) (tmsE_int c)
    refine Integrable.mono' hD hc.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [one_mul, Real.norm_eq_abs]
    exact hb p.1 p.2
  exact (intervalIntegral_integral_swap hint).symm

private lemma tms_cont_blockLR (lam : ℝ) : Continuous (blockLR lam) := continuous_blockLR lam

/-- The Gaussian expectation of a product of two phase integrands. -/
private lemma tms_inner (lam ψ ψ' : ℝ) (hlam : 0 ≤ lam) :
    ∫ g, tmsF lam ψ g * tmsF lam ψ' g ∂gauss2 = Real.exp (lam * Real.cos (ψ' - ψ)) := by
  have e : ∀ g : ℝ × ℝ, tmsF lam ψ g * tmsF lam ψ' g
      = Real.exp (Real.sqrt lam * (Real.cos ψ + Real.cos ψ') * g.1 +
          Real.sqrt lam * (Real.sin ψ + Real.sin ψ') * g.2) * Real.exp (-lam) := by
    intro g
    unfold tmsF
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_mul_const, integral_exp_gauss2, ← Real.exp_add]
  congr 1
  have hs := Real.sq_sqrt hlam
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq ψ
  have h2 := Real.sin_sq_add_cos_sq ψ'
  calc ((Real.sqrt lam * (Real.cos ψ + Real.cos ψ')) ^ 2 +
        (Real.sqrt lam * (Real.sin ψ + Real.sin ψ')) ^ 2) / 2 + -lam
      = (Real.sqrt lam) ^ 2 * ((Real.sin ψ ^ 2 + Real.cos ψ ^ 2) + (Real.sin ψ' ^ 2 + Real.cos ψ' ^ 2)
          + 2 * (Real.cos ψ' * Real.cos ψ + Real.sin ψ' * Real.sin ψ)) / 2 - lam := by ring
    _ = lam * (Real.cos ψ' * Real.cos ψ + Real.sin ψ' * Real.sin ψ) := by
        rw [hs, h1, h2]; ring

private lemma tms_period (lam ψ : ℝ) :
    ∫ ψ' in (0 : ℝ)..2 * π, Real.exp (lam * Real.cos (ψ' - ψ))
      = ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Real.cos θ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun θ => Real.exp (lam * Real.cos θ)) ψ]
  have hp : Function.Periodic (fun θ => Real.exp (lam * Real.cos θ)) (2 * π) := by
    intro θ; simp [Real.cos_add_two_pi]
  have := hp.intervalIntegral_add_eq (0 - ψ) 0
  rw [show (0 : ℝ) - ψ + 2 * π = 2 * π - ψ by ring, zero_add] at this
  exact this

theorem integral_blockLR_sq (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫ g, blockLR lam g ^ 2 ∂gauss2 = circAvg lam := by
  set a := Real.sqrt lam
  -- Step 1: expand one factor of the square.
  have e1 : ∀ g, blockLR lam g ^ 2 =
      (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmsF lam ψ g * blockLR lam g := by
    intro g
    rw [sq, intervalIntegral.integral_mul_const, ← mul_assoc, ← blockLR_eq]
  simp_rw [e1]
  rw [integral_const_mul]
  -- Step 2: swap the outer phase integral with the Gaussian one.
  have hcF : Continuous (Function.uncurry (tmsF lam)) := by
    unfold tmsF Function.uncurry; fun_prop
  rw [tms_swap (fun ψ g => tmsF lam ψ g * blockLR lam g)
    (by
      have : Function.uncurry (fun ψ g => tmsF lam ψ g * blockLR lam g)
          = fun p : ℝ × (ℝ × ℝ) => Function.uncurry (tmsF lam) p * blockLR lam p.2 := rfl
      rw [this]
      exact hcF.mul ((continuous_blockLR lam).comp continuous_snd)) (2 * a)
    (by
      intro ψ g
      rw [abs_of_pos (mul_pos (tmsF_pos _ _ _) (blockLR_pos _ _)), ← tmsE_mul]
      exact mul_le_mul (tmsF_le lam ψ hlam g) (blockLR_le lam hlam g) (blockLR_pos _ _).le
        (tmsE_pos _ _).le)]
  -- Step 3: for each ψ, the inner Gaussian integral is circAvg lam.
  have hin : ∀ ψ, ∫ g, tmsF lam ψ g * blockLR lam g ∂gauss2 = circAvg lam := by
    intro ψ
    have e2 : ∀ g, tmsF lam ψ g * blockLR lam g =
        (2 * π)⁻¹ * ∫ ψ' in (0 : ℝ)..2 * π, tmsF lam ψ g * tmsF lam ψ' g := by
      intro g
      rw [blockLR_eq, intervalIntegral.integral_const_mul]; ring
    simp_rw [e2]
    rw [integral_const_mul]
    rw [tms_swap (fun ψ' g => tmsF lam ψ g * tmsF lam ψ' g)
      (by
        have : Function.uncurry (fun ψ' g => tmsF lam ψ g * tmsF lam ψ' g)
            = fun p : ℝ × (ℝ × ℝ) => tmsF lam ψ p.2 * Function.uncurry (tmsF lam) p := rfl
        rw [this]
        have hc1 : Continuous (tmsF lam ψ) := by unfold tmsF; fun_prop
        exact (hc1.comp continuous_snd).mul hcF) (2 * a)
      (by
        intro ψ' g
        rw [abs_of_pos (mul_pos (tmsF_pos _ _ _) (tmsF_pos _ _ _)), ← tmsE_mul]
        exact mul_le_mul (tmsF_le lam ψ hlam g) (tmsF_le lam ψ' hlam g) (tmsF_pos _ _ _).le
          (tmsE_pos _ _).le)]
    simp_rw [tms_inner lam ψ _ hlam]
    rw [tms_period]
    rfl
  simp_rw [hin]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

end GwPaper.Tm
