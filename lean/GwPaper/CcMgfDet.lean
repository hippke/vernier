-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcMgfDet: a finite measure on ℝ is determined by its mgf on an interval around 0 (package)

Statement `cc_measure_eq_of_mgf`: if `μ, ν` are finite measures on `ℝ`, `δ > 0`, `e^{t x}` is integrable under both
for `|t| < δ`, and `∫ e^{t x} dμ = ∫ e^{t x} dν` for `|t| < δ`, then `μ = ν`.

Classical (Curtiss 1942); Mathlib has the version with equal mgf on all of `ℝ`
(`ProbabilityTheory.eqOn_complexMGF_of_mgf'`, `Measure.ext_of_complexMGF_eq`) whose proof is the model here.
Used by CcRadial (law of `|Z|²/2`) and CcComplete (completeness of the Laguerre system).

## Proof plan (Mathlib `Mathlib/Probability/Moments/ComplexMGF.lean`, `.../Analytic/IsolatedZeros.lean`)
1. `S := {z : ℂ | z.re ∈ Ioo (-δ) δ}`: open (`isOpen_Ioo.preimage Complex.continuous_re`), convex
   (`(convex_Ioo _ _).linear_preimage Complex.reLm` or `Convex.is_linear_preimage`), hence preconnected
   (`Convex.isPreconnected`); `0 ∈ S`.
2. `Ioo (-δ) δ ⊆ integrableExpSet id μ` (definition: `{t | Integrable (fun x => exp (t * id x)) μ}`); `Ioo` open, so
   `Ioo (-δ) δ ⊆ interior (integrableExpSet id μ)` (`interior_maximal`). Hence `S ⊆ {z | z.re ∈ interior ...}` and
   `analyticOnNhd_complexMGF` restricts to `AnalyticOnNhd ℂ (complexMGF id μ) S`; same for `ν`.
3. On real points `t ∈ Ioo (-δ) δ`: `complexMGF_ofReal`: `complexMGF id μ t = mgf id μ t = ∫ exp (t x) dμ`, equal for
   `μ, ν` by `heq`. The reals `t ∈ (0, δ)` accumulate at `0` from `≠ 0` points: `∃ᶠ z in 𝓝[≠] (0:ℂ), f z = g z`
   (use the sequence `z_n = δ/(n+2)` and `Filter.Tendsto.frequently`, or `frequently_iff` on punctured balls with
   `z = (min (r/2) (δ/2) : ℝ)`).
4. Identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` gives `complexMGF id μ = complexMGF id ν` on `S`.
5. For `u : ℝ`, `u * I ∈ S` (real part `0`); `complexMGF_id_mul_I`: `complexMGF id μ (u * I) = charFun μ u`. Hence
   `charFun μ = charFun ν`, and `Measure.ext_of_charFun` concludes.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cc_measure_eq_of_mgf {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hμ : ∀ t ∈ Ioo (-δ) δ, Integrable (fun x => Real.exp (t * x)) μ)
    (hν : ∀ t ∈ Ioo (-δ) δ, Integrable (fun x => Real.exp (t * x)) ν)
    (heq : ∀ t ∈ Ioo (-δ) δ, ∫ x, Real.exp (t * x) ∂μ = ∫ x, Real.exp (t * x) ∂ν) :
    μ = ν := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Ioo (-δ) δ} with hS
  have hsub : ∀ (κ : Measure ℝ), (∀ t ∈ Ioo (-δ) δ, Integrable (fun x => Real.exp (t * x)) κ) →
      S ⊆ {z : ℂ | z.re ∈ interior (integrableExpSet id κ)} := by
    intro κ hκ z hz
    have h1 : Ioo (-δ) δ ⊆ integrableExpSet id κ := fun t ht => hκ t ht
    exact interior_maximal h1 isOpen_Ioo hz
  have hAμ : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (hsub μ hμ)
  have hAν : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (hsub ν hν)
  have hconv : Convex ℝ S := by
    have : S = Complex.re ⁻¹' Ioo (-δ) δ := rfl
    rw [this]
    exact (convex_Ioo _ _).linear_preimage Complex.reLm
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hδ]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z := by
    have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ), complexMGF id μ x = complexMGF id ν x := by
      rw [Filter.Frequently]
      intro hev
      have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x ∈ Ioo (-δ) δ :=
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hδ)
      have h2 := hev.and h1
      have := h2.exists
      obtain ⟨x, hx1, hx2⟩ := this
      apply hx1
      rw [complexMGF_ofReal, complexMGF_ofReal]
      exact congrArg (fun r : ℝ => (r : ℂ)) (heq x hx2)
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n ↦ xs n, ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
      constructor
      · rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, tendsto_ofReal_iff]
        exact hx_tendsto.1
      · simpa using hx_tendsto.2
    · simp [hx_eq]
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hAμ hAν hconv.isPreconnected h0 hfreq
  apply Measure.ext_of_charFun
  funext u
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact hEq (by simp [hS, hδ])

end GwPaper.Cr
