-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBlockBasic

/-!
# Tm: Jensen moment bound for the U(1) block ratio

For `p ≥ 1`: E0[blockLR lam ^ p] ≤ exp(p (p − 1) lam / 2) (the moment of the phase-known Gaussian ratio), and
`blockLR lam ^ p` is integrable.

Proof plan (about 120 lines).
1. Jensen for the normalised Lebesgue measure on `[0, 2π]` and the convex function `x ↦ x ^ p` on `[0, ∞)`
   (`convexOn_rpow`, `ConvexOn.map_set_average_le` or `ConvexOn.map_integral_le` with the probability measure
   `(2π)⁻¹ • volume.restrict (Ioc 0 (2π))`): `blockLR lam g ^ p ≤ (2π)⁻¹ ∫₀^{2π} E(g, ψ) ^ p dψ` where
   `E(g, ψ) = exp(√lam ⟨g, u_ψ⟩ − lam/2)`.
2. `E(g, ψ) ^ p = exp(p √lam ⟨g, u_ψ⟩ − p lam/2)` (`Real.exp_mul`/`Real.rpow_def_of_pos`).
3. Integrate in `g` and swap (Tonelli, nonnegative integrands; `integral_integral_swap` with the domination of
   `TmBlockBasic`): E exp(p√lam⟨g,u_ψ⟩) = exp(p² lam/2) (`integral_exp_gauss2`, cos² + sin² = 1), so the inner value is
   `exp(p² lam/2 − p lam/2)` for every ψ; average over ψ.
4. Integrability: `blockLR lam g ^ p ≤ exp(p √lam (|g₁| + |g₂|))`, integrable (four exponentials).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

/-- Dominating function with coefficient `c`. -/
private def tmjD (c : ℝ) (g : ℝ × ℝ) : ℝ :=
  Real.exp (c * g.1 + c * g.2) + Real.exp (c * g.1 + (-c) * g.2) +
  Real.exp ((-c) * g.1 + c * g.2) + Real.exp ((-c) * g.1 + (-c) * g.2)

private lemma tmjD_int (c : ℝ) : Integrable (tmjD c) gauss2 := by
  unfold tmjD
  exact (((integrable_exp_gauss2 _ _).add (integrable_exp_gauss2 _ _)).add
    (integrable_exp_gauss2 _ _)).add (integrable_exp_gauss2 _ _)

private lemma tmjD_ge (c : ℝ) (_hc : 0 ≤ c) (g : ℝ × ℝ) :
    Real.exp (c * |g.1| + c * |g.2|) ≤ tmjD c g := by
  unfold tmjD
  have p1 := Real.exp_pos (c * g.1 + c * g.2)
  have p2 := Real.exp_pos (c * g.1 + (-c) * g.2)
  have p3 := Real.exp_pos ((-c) * g.1 + c * g.2)
  have p4 := Real.exp_pos ((-c) * g.1 + (-c) * g.2)
  rcases abs_cases g.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases g.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2]
  · linarith
  · have : c * g.1 + c * -g.2 = c * g.1 + (-c) * g.2 := by ring
    rw [this]; linarith
  · have : c * -g.1 + c * g.2 = (-c) * g.1 + c * g.2 := by ring
    rw [this]; linarith
  · have : c * -g.1 + c * -g.2 = (-c) * g.1 + (-c) * g.2 := by ring
    rw [this]; linarith

/-- The phase integrand with exponent `p`. -/
private def tmjF (lam p : ℝ) (ψ : ℝ) (g : ℝ × ℝ) : ℝ :=
  Real.exp (p * (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2))

private lemma tmjF_cont (lam p : ℝ) : Continuous (Function.uncurry (tmjF lam p)) := by
  unfold tmjF Function.uncurry
  fun_prop

private lemma tmjF_le (lam p ψ : ℝ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) (g : ℝ × ℝ) :
    tmjF lam p ψ g ≤ Real.exp (p * Real.sqrt lam * |g.1| + p * Real.sqrt lam * |g.2|) := by
  unfold tmjF
  refine Real.exp_le_exp.mpr ?_
  set a := Real.sqrt lam with ha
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
  have hpa : 0 ≤ p * a := mul_nonneg hp ha0
  nlinarith [mul_le_mul_of_nonneg_left hc hpa, mul_le_mul_of_nonneg_left hs hpa,
    mul_nonneg hp hlam]

private lemma tmjF_eq (lam ψ : ℝ) (g : ℝ × ℝ) :
    Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2) =
      tmjF lam 1 ψ g := by
  unfold tmjF; rw [one_mul]

private lemma tmjF_rpow (lam p ψ : ℝ) (g : ℝ × ℝ) :
    Real.exp (Real.sqrt lam * (g.1 * Real.cos ψ + g.2 * Real.sin ψ) - lam / 2) ^ p =
      tmjF lam p ψ g := by
  unfold tmjF; rw [← Real.exp_mul]; ring_nf

private lemma tmj_blockLR_eq (lam : ℝ) (g : ℝ × ℝ) :
    blockLR lam g = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmjF lam 1 ψ g := by
  simp only [blockLR, tmjF_eq]

private lemma tmj_blockLR_le (lam : ℝ) (hlam : 0 ≤ lam) (g : ℝ × ℝ) :
    blockLR lam g ≤ Real.exp (Real.sqrt lam * |g.1| + Real.sqrt lam * |g.2|) := by
  rw [tmj_blockLR_eq]
  have hb : ‖∫ ψ in (0 : ℝ)..2 * π, tmjF lam 1 ψ g‖ ≤
      Real.exp (1 * Real.sqrt lam * |g.1| + 1 * Real.sqrt lam * |g.2|) * |2 * π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun ψ _ => ?_)
    rw [Real.norm_of_nonneg (by unfold tmjF; exact (Real.exp_pos _).le)]
    exact tmjF_le lam 1 ψ hlam zero_le_one g
  have h2 : |2 * π - 0| = 2 * π := by
    rw [sub_zero]; exact abs_of_pos (by positivity)
  rw [h2] at hb
  have hnn : 0 ≤ ∫ ψ in (0 : ℝ)..2 * π, tmjF lam 1 ψ g :=
    intervalIntegral.integral_nonneg (by positivity) (fun ψ _ => by unfold tmjF; exact (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hnn] at hb
  simp only [one_mul] at hb
  calc (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmjF lam 1 ψ g
      ≤ (2 * π)⁻¹ * (Real.exp (Real.sqrt lam * |g.1| + Real.sqrt lam * |g.2|) * (2 * π)) := by
        gcongr
    _ = _ := by field_simp

theorem integrable_blockLR_rpow (lam p : ℝ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    Integrable (fun g => blockLR lam g ^ p) gauss2 := by
  refine Integrable.mono' (tmjD_int (p * Real.sqrt lam))
    ((continuous_blockLR lam).rpow_const (fun _ => Or.inr hp)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun g => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (blockLR_pos lam g).le _)]
  have h1 := Real.rpow_le_rpow (blockLR_pos lam g).le (tmj_blockLR_le lam hlam g) hp
  refine h1.trans ?_
  rw [← Real.exp_mul]
  exact le_trans (Real.exp_le_exp.2 (le_of_eq (by ring)))
    (tmjD_ge (p * Real.sqrt lam) (mul_nonneg hp (Real.sqrt_nonneg _)) g)

private lemma tmj_pointwise (lam p : ℝ) (hp : 1 ≤ p) (g : ℝ × ℝ) :
    blockLR lam g ^ p ≤ (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, tmjF lam p ψ g := by
  have hle : (0 : ℝ) ≤ 2 * π := by positivity
  set f : ℝ → ℝ := fun ψ => tmjF lam 1 ψ g with hf
  have hfc : Continuous f := by
    simp only [hf]; unfold tmjF; fun_prop
  have hfpos : ∀ ψ, 0 < f ψ := fun ψ => by simp only [hf]; unfold tmjF; exact Real.exp_pos _
  have hrp : ∀ ψ, f ψ ^ p = tmjF lam p ψ g := fun ψ => by
    rw [← tmjF_rpow]; simp only [hf, tmjF_eq]
  have hcont : Continuous fun ψ => f ψ ^ p := hfc.rpow_const (fun _ => Or.inr (by linarith))
  have hvol : volume (Set.Ioc (0 : ℝ) (2 * π)) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioc, sub_zero]
  have h0 : volume (Set.Ioc (0 : ℝ) (2 * π)) ≠ 0 := by
    rw [hvol]; simp [Real.pi_pos]
  have ht : volume (Set.Ioc (0 : ℝ) (2 * π)) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hJ := (convexOn_rpow hp).map_set_average_le (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
    isClosed_Ici h0 ht (f := f) (Filter.Eventually.of_forall (fun ψ => (hfpos ψ).le))
    (hfc.integrableOn_Ioc) (hcont.integrableOn_Ioc)
  have hav : ∀ h : ℝ → ℝ, ⨍ ψ in Set.Ioc (0 : ℝ) (2 * π), h ψ = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, h ψ := by
    intro h
    rw [setAverage_eq, intervalIntegral.integral_of_le hle]
    simp only [Measure.real, hvol, ENNReal.toReal_ofReal hle, smul_eq_mul]
  rw [hav f, hav (fun ψ => f ψ ^ p)] at hJ
  have e1 : blockLR lam g = (2 * π)⁻¹ * ∫ ψ in (0 : ℝ)..2 * π, f ψ := tmj_blockLR_eq lam g
  rw [e1]
  refine hJ.trans (le_of_eq ?_)
  congr 1
  exact intervalIntegral.integral_congr (fun ψ _ => hrp ψ)

private lemma tmj_phase (lam p ψ : ℝ) (hlam : 0 ≤ lam) :
    ∫ g, tmjF lam p ψ g ∂gauss2 = Real.exp (p * (p - 1) * lam / 2) := by
  have h := integral_exp_gauss2 (p * Real.sqrt lam * Real.cos ψ) (p * Real.sqrt lam * Real.sin ψ)
  have e : ∀ g : ℝ × ℝ, tmjF lam p ψ g =
      Real.exp (p * Real.sqrt lam * Real.cos ψ * g.1 + p * Real.sqrt lam * Real.sin ψ * g.2) *
        Real.exp (-(p * lam / 2)) := by
    intro g
    unfold tmjF
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_mul_const, h, ← Real.exp_add]
  have : (p * Real.sqrt lam * Real.cos ψ) ^ 2 + (p * Real.sqrt lam * Real.sin ψ) ^ 2 = p ^ 2 * lam := by
    have := Real.sq_sqrt hlam
    have h2 := Real.sin_sq_add_cos_sq ψ
    calc _ = p ^ 2 * (Real.sqrt lam) ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by ring
      _ = _ := by rw [this, h2]; ring
  rw [this]
  congr 1; ring

theorem integral_blockLR_rpow_le (lam p : ℝ) (hlam : 0 ≤ lam) (hp : 1 ≤ p) :
    ∫ g, blockLR lam g ^ p ∂gauss2 ≤ Real.exp (p * (p - 1) * lam / 2) := by
  have hp0 : 0 ≤ p := by linarith
  have hint : Integrable (Function.uncurry (tmjF lam p))
      ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := by
      rw [Set.uIoc_of_le (by positivity)]; infer_instance
    have hD : Integrable (fun q : ℝ × (ℝ × ℝ) => (1 : ℝ) * tmjD (p * Real.sqrt lam) q.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * π))).prod gauss2) := by
      refine Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := tmjD (p * Real.sqrt lam)) ?_
        (tmjD_int _)
      refine integrable_const _
    refine Integrable.mono' hD (tmjF_cont lam p).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun q => ?_)
    rw [one_mul, Real.norm_of_nonneg (show 0 ≤ Function.uncurry (tmjF lam p) q from (Real.exp_pos _).le)]
    exact (tmjF_le lam p q.1 hlam hp0 q.2).trans
      (tmjD_ge (p * Real.sqrt lam) (mul_nonneg hp0 (Real.sqrt_nonneg _)) q.2)
  have hsw := intervalIntegral_integral_swap (a := 0) (b := 2 * π) (f := tmjF lam p) (μ := gauss2) hint
  simp_rw [tmj_phase lam p _ hlam] at hsw
  have hmono : ∫ g, blockLR lam g ^ p ∂gauss2 ≤
      ∫ g, (2 * π)⁻¹ * (∫ ψ in (0 : ℝ)..2 * π, tmjF lam p ψ g) ∂gauss2 := by
    refine integral_mono (integrable_blockLR_rpow lam p hlam hp0) ?_ (fun g => tmj_pointwise lam p hp g)
    -- integrability of the phase average
    refine Integrable.const_mul ?_ _
    refine hint.integral_prod_right.congr (Filter.Eventually.of_forall (fun g => ?_))
    show ∫ ψ, tmjF lam p ψ g ∂(volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) = _
    beta_reduce
    rw [Set.uIoc_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, ← hsw]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

end GwPaper.Tm
