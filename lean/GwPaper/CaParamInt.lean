-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: smoothness of parametric interval integrals with a continuous weight

**Statement.** If `F : Θ → ℝ → E` is jointly `C^n` for every `n` and `K` is continuous, then
`θ ↦ ∫_a^b K t • F θ t dt` is `C^n` for every `n`. Complex corollary with `F θ t * K t`, `K : ℝ → ℂ`.
Used for `γ` (CaGam, `K = 1`) and for the smoothness of the constructed field (CaSmooth).

**Plan.** Induction on `n`, generalising over `E` (statement for all complete `E`).
* `n = 0`: continuity, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous`
  (needs `Continuous (uncurry fun θ t => K t • F θ t)`).
* step: `contDiff_succ_iff_hasFDerivAt` (or `contDiff_succ_iff_fderiv`): derivative
  `θ ↦ ∫ K t • D₁F θ t` where `D₁F θ t = fderiv ℝ (fun θ => F θ t) θ`; this is
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` (interval version
  `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`) on `ball θ₀ 1` with the bound
  `|K t| · sup_{closedBall θ₀ 1 × [a,b]} ‖D₁F‖` (`IsCompact.exists_bound_of_continuousOn`).
  `(θ, t) ↦ D₁F θ t` is jointly `C^n` for all `n` (`ContDiff.fderiv` applied to `uncurry F` composed with
  `(θ, t) ↦ ((θ, t))`, or `contDiff_succ_iff_fderiv` + `fderiv` of the `Prod` inclusion), so the induction
  hypothesis (with `E := Θ →L[ℝ] E`) applies to it.
* complex corollary: `K = Re K + i Im K`, `F θ t * K t = (Re K t) • F θ t + (Im K t) • (I • F θ t)`,
  `intervalIntegral.integral_add`, `integral_smul`; `ContDiff.add`. About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u_1

namespace GwPaper.Cr

theorem ca_paramInt_aux : ∀ (n : ℕ) {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Θ → ℝ → E), (∀ m : ℕ, ContDiff ℝ m (Function.uncurry F)) →
    ∀ (K : ℝ → ℝ), Continuous K → ∀ (a b : ℝ),
    ContDiff ℝ n (fun θ => ∫ t in a..b, K t • F θ t) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ F hF K hK a b
    rw [Nat.cast_zero, contDiff_zero]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h0 : Continuous (Function.uncurry F) := (hF 0).continuous
    have : Function.uncurry (fun θ t => K t • F θ t) = fun p : Θ × ℝ => K p.2 • Function.uncurry F p := rfl
    rw [this]
    exact (hK.comp continuous_snd).smul h0
  | succ n ih =>
    intro E _ _ _ F hF K hK a b
    -- derivative family
    set D : Θ → ℝ → (Θ →L[ℝ] E) := fun θ t => fderiv ℝ (fun θ => F θ t) θ with hD
    have hDeq : ∀ θ t, D θ t = (fderiv ℝ (Function.uncurry F) (θ, t)).comp
        (ContinuousLinearMap.inl ℝ Θ ℝ) := by
      intro θ t
      have h1 : (fun θ => F θ t) = (Function.uncurry F) ∘ (fun θ => (θ, t)) := rfl
      have hd : DifferentiableAt ℝ (Function.uncurry F) (θ, t) :=
        ((hF 1).differentiable (by norm_num)) _
      have h2 : HasFDerivAt (fun θ : Θ => (θ, t)) (ContinuousLinearMap.inl ℝ Θ ℝ) θ :=
        (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ) |>.congr_fderiv (by
          ext <;> simp)
      show fderiv ℝ (fun θ => F θ t) θ = _
      rw [h1]
      exact (hd.hasFDerivAt.comp θ h2).fderiv
    have hDsm : ∀ m : ℕ, ContDiff ℝ m (Function.uncurry D) := by
      intro m
      have h1 : ContDiff ℝ m (fderiv ℝ (Function.uncurry F)) :=
        (hF (m + 1)).fderiv_right (le_refl _)
      have h2 : ContDiff ℝ m (fun p : Θ × ℝ => (fderiv ℝ (Function.uncurry F) p).comp
          (ContinuousLinearMap.inl ℝ Θ ℝ)) :=
        h1.clm_comp contDiff_const
      have : Function.uncurry D = fun p : Θ × ℝ => (fderiv ℝ (Function.uncurry F) p).comp
          (ContinuousLinearMap.inl ℝ Θ ℝ) := by
        funext p; exact hDeq p.1 p.2
      rw [this]; exact h2
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun θ => ∫ t in a..b, K t • D θ t, ih D hDsm K hK a b, ?_⟩
    intro θ₀
    have hcont : Continuous (Function.uncurry F) := (hF 0).continuous
    have hDcont : Continuous (Function.uncurry D) := (hDsm 0).continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall θ₀ (1:ℝ)).prod isCompact_uIcc
      |>.exists_bound_of_continuousOn (f := Function.uncurry D) hDcont.continuousOn
    have hKint : IntervalIntegrable (fun t => ‖K t‖ * M) MeasureTheory.volume a b :=
      (hK.norm.mul continuous_const).intervalIntegrable _ _
    have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume) (a := a) (b := b) (𝕜 := ℝ) (s := Metric.ball θ₀ 1)
      (F := fun θ t => K t • F θ t) (F' := fun θ t => K t • D θ t) (x₀ := θ₀)
      (Metric.ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ hKint ?_
    · exact key
    · refine Filter.Eventually.of_forall fun θ => ?_
      have : Continuous (fun t => K t • F θ t) :=
        hK.smul (hcont.comp (Continuous.prodMk_right θ))
      exact this.aestronglyMeasurable
    · have : Continuous (fun t => K t • F θ₀ t) :=
        hK.smul (hcont.comp (Continuous.prodMk_right θ₀))
      exact this.intervalIntegrable _ _
    · have : Continuous (fun t => K t • D θ₀ t) :=
        hK.smul (hDcont.comp (Continuous.prodMk_right θ₀))
      exact this.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t ht θ hθ => ?_
      have ht' : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
      have := hM (θ, t) ⟨Metric.ball_subset_closedBall hθ, ht'⟩
      calc ‖K t • D θ t‖ = ‖K t‖ * ‖D θ t‖ := norm_smul _ _
        _ ≤ ‖K t‖ * M := by
          apply mul_le_mul_of_nonneg_left this (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun t ht θ hθ => ?_
      have hd : DifferentiableAt ℝ (fun θ => F θ t) θ := by
        have : DifferentiableAt ℝ (Function.uncurry F) (θ, t) :=
          ((hF 1).differentiable (by norm_num)) _
        have h2 : HasFDerivAt (fun θ : Θ => (θ, t)) (ContinuousLinearMap.inl ℝ Θ ℝ) θ :=
          (hasFDerivAt_id θ).prodMk (hasFDerivAt_const t θ) |>.congr_fderiv (by
            ext <;> simp)
        exact (this.hasFDerivAt.comp θ h2).differentiableAt
      exact (hd.hasFDerivAt).const_smul (K t)

theorem ca_contDiff_paramInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Θ → ℝ → E) (hF : ∀ n : ℕ, ContDiff ℝ n (Function.uncurry F)) (K : ℝ → ℝ) (hK : Continuous K)
    (a b : ℝ) (n : ℕ) : ContDiff ℝ n (fun θ => ∫ t in a..b, K t • F θ t) := by
  exact ca_paramInt_aux n F hF K hK a b

theorem ca_contDiff_paramInt_complex (F : Θ → ℝ → ℂ) (hF : ∀ n : ℕ, ContDiff ℝ n (Function.uncurry F))
    (K : ℝ → ℂ) (hK : Continuous K) (a b : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun θ => ∫ t in a..b, F θ t * K t) := by
  have hF2 : ∀ m : ℕ, ContDiff ℝ m (Function.uncurry (fun θ t => Complex.I * F θ t)) := fun m =>
    contDiff_const.mul (hF m)
  have h1 := ca_paramInt_aux n F hF (fun t => (K t).re) (Complex.continuous_re.comp hK) a b
  have h2 := ca_paramInt_aux n _ hF2 (fun t => (K t).im) (Complex.continuous_im.comp hK) a b
  have hcont : ∀ θ, Continuous (F θ) := fun θ =>
    (hF 0).continuous.comp (Continuous.prodMk_right θ)
  convert h1.add h2 using 1
  funext θ
  have hi1 : IntervalIntegrable (fun t => (K t).re • F θ t) MeasureTheory.volume a b :=
    ((Complex.continuous_re.comp hK).smul (hcont θ)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => (K t).im • (Complex.I * F θ t)) MeasureTheory.volume a b :=
    ((Complex.continuous_im.comp hK).smul (continuous_const.mul (hcont θ))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2]
  congr 1
  funext t
  simp only [Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im (K t)]
  ring

end GwPaper.Cr
