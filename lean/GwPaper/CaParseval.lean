-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGam

/-!
# Ca: Parseval for the even periodic extension

**Statement.** `Σ_{n∈ℤ} caCoef θ n · conj (caCoef θ' n) = (2T)⁻¹ ∫_0^{2T} caGfun θ x · conj (caGfun θ' x) dx`.

**Plan.** Work on `AddCircle (2 * Tspan)` (`Fact (0 < 2 * Tspan)`).
1. `caGfun θ` is continuous (`Real.continuous_arccos`, `Real.continuous_cos`, `ca_caE_contDiff`) and
   `2T`-periodic (`Real.cos_add_two_pi`-type: `cos(π(x+2T)/T) = cos(πx/T + 2π)`), so it descends to
   `g θ : C(AddCircle (2T), ℂ)` (`Function.Periodic.lift`, continuity via `AddCircle` quotient map:
   `continuous_quot_lift` / `QuotientAddGroup.mk` is a quotient map, or `AddCircle.liftIco` with
   `AddCircle.liftIco_continuous` since the endpoint values agree).
2. `fourierCoeff (g θ) n = caCoef θ n`: `fourierCoeff_eq_intervalIntegral` (with `a = 0`), `fourier_coe_apply`
   (`fourier (-n) x = exp(2π i (-n) x / (2T)) = exp(-i π n x / T)`).
3. Parseval: `(fourierBasis).tsum_inner_mul_inner` / `HilbertBasis.hasSum_inner_mul_inner` with
   `x = toLp (g θ')`, `y = toLp (g θ)`; `fourierBasis_repr` identifies `⟪b n, f⟫` with `fourierCoeff`
   (`fourierCoeff_toLp`), `⟪x, y⟫ = ∫ conj x · y d haar` (`MeasureTheory.L2.inner_def`, `ContinuousMap.inner_toLp`),
   and `∫ over haarAddCircle = (2T)⁻¹ ∫_0^{2T}` (`AddCircle.intervalIntegral_preimage`,
   `AddCircle.volume_eq_smul_haarAddCircle`). Use `HasSum` (not `tsum`) throughout. About 150-200 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caParseval_Tspan_pos : 0 < Tspan := by unfold Tspan; norm_num

theorem ca_caGfun_continuous (θ : Θ) : Continuous (caGfun θ) := by
  have hE : Continuous (caE θ) := by
    unfold caE phase
    fun_prop
  have hT : Continuous caTri := by
    unfold caTri
    exact continuous_const.mul (Real.continuous_arccos.comp (Real.continuous_cos.comp (by fun_prop)))
  exact hE.comp (hT.sub continuous_const)

theorem ca_caGfun_periodic (θ : Θ) : Function.Periodic (caGfun θ) (2 * Tspan) := by
  intro x
  have hT : Tspan ≠ 0 := caParseval_Tspan_pos.ne'
  have h : caTri (x + 2 * Tspan) = caTri x := by
    unfold caTri
    have : π * (x + 2 * Tspan) / Tspan = π * x / Tspan + 2 * π := by
      field_simp
    rw [this, Real.cos_add_two_pi]
  simp only [caGfun, h]

theorem ca_caTri_eq {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2 * Tspan) :
    caTri x = if x ≤ Tspan then x else 2 * Tspan - x := by
  have hT := caParseval_Tspan_pos
  have hpi := Real.pi_pos
  unfold caTri
  split_ifs with hx
  · rw [Real.arccos_cos (by positivity)]
    · field_simp
    · rw [div_le_iff₀ hT]
      nlinarith
  · have hc : Real.cos (π * x / Tspan) = Real.cos (π * (2 * Tspan - x) / Tspan) := by
      have : π * (2 * Tspan - x) / Tspan = 2 * π - π * x / Tspan := by field_simp
      rw [this, Real.cos_two_pi_sub]
    rw [hc, Real.arccos_cos]
    · field_simp
    · have : 0 ≤ 2 * Tspan - x := by linarith
      positivity
    · rw [div_le_iff₀ hT]
      replace hx := (not_le.mp hx).le
      nlinarith


private lemma caParseval_norm_caGfun (θ : Θ) (x : ℝ) : ‖caGfun θ x‖ = 1 := by
  unfold caGfun caE
  rw [Complex.norm_exp]
  simp

private lemma caParseval_memLp (θ : Θ) :
    MemLp (caGfun θ) 2 (volume.restrict (Ioc (0 : ℝ) (0 + 2 * Tspan))) := by
  refine MemLp.of_bound (ca_caGfun_continuous θ).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => (caParseval_norm_caGfun θ x).le

theorem ca_parseval_circle (θ θ' : Θ) :
    HasSum (fun n : ℤ => caCoef θ n * starRingEnd ℂ (caCoef θ' n))
      (((2 * Tspan : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Tspan), caGfun θ x * starRingEnd ℂ (caGfun θ' x)) := by
  have hT := caParseval_Tspan_pos
  have hL : 0 < 2 * Tspan := by positivity
  have hF : Fact (0 < 2 * Tspan) := ⟨hL⟩
  have hm : ∀ φ : Θ, MemLp (AddCircle.liftIoc (2 * Tspan) 0 (caGfun φ)) 2 AddCircle.haarAddCircle := fun φ =>
    MeasureTheory.MemLp.haarAddCircle (caParseval_memLp φ).memLp_liftIoc
  -- coefficients
  have hcoef : ∀ (φ : Θ) (n : ℤ), fourierCoeff ((hm φ).toLp) n = caCoef φ n := by
    intro φ n
    rw [fourierCoeff_congr_ae (hm φ).coeFn_toLp, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
      caCoef, Complex.real_smul, one_div, Complex.ofReal_inv]
    refine congrArg (HMul.hMul _) ?_
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le hL.le] at hx
    rw [AddCircle.liftIoc_coe_apply (by simpa using hx), fourier_coe_apply, smul_eq_mul, mul_comm]
    refine congrArg (HMul.hMul _) (congrArg Complex.exp ?_)
    push_cast
    field_simp
  -- inner product
  have hinner : inner ℂ ((hm θ').toLp) ((hm θ).toLp) =
      ((2 * Tspan : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Tspan), caGfun θ x * starRingEnd ℂ (caGfun θ' x) := by
    rw [MeasureTheory.L2.inner_def]
    have h1 : (∫ a, inner ℂ (((hm θ').toLp : AddCircle (2 * Tspan) → ℂ) a) (((hm θ).toLp : AddCircle (2 * Tspan) → ℂ) a)
        ∂AddCircle.haarAddCircle) =
        ∫ a, AddCircle.liftIoc (2 * Tspan) 0 (fun x => caGfun θ x * starRingEnd ℂ (caGfun θ' x)) a ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [(hm θ').coeFn_toLp, (hm θ).coeFn_toLp] with a ha hb
      rw [ha, hb, RCLike.inner_apply', mul_comm]
      rfl
    rw [h1, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add,
      Complex.real_smul, Complex.ofReal_inv]
  have hs := (fourierBasis (T := 2 * Tspan)).hasSum_inner_mul_inner ((hm θ').toLp) ((hm θ).toLp)
  rw [hinner] at hs
  convert hs using 1
  funext n
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, hcoef, ← inner_conj_symm,
    ← HilbertBasis.repr_apply_apply, fourierBasis_repr, hcoef, mul_comm]

end GwPaper.Cr
