-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaSmoothRep
import GwPaper.CaParamInt
import GwPaper.CaGam

/-!
# Ca: every path of the constructed field is C²

**Plan.** Off the good set the path is `0` (`caX`, `caSerX`: `if_neg`), `contDiff_const`. On it use
`ca_smooth_rep`; `contDiff_pi` (coordinates). Each summand is `C^2`:
`θ ↦ caCoef θ 0 = T⁻¹ ∫ caE θ t · 1` (`ca_coef_cos` with `cos 0 = 1`; `ca_contDiff_paramInt_complex` with
`ca_caE_contDiff`), `θ ↦ caE1 θ (±T/2)` (`ca_caE1_contDiff` composed with `θ ↦ (θ, ±T/2)`),
`θ ↦ ∫ caE2 θ t K i t` (`ca_contDiff_paramInt_complex`, `ca_caE2_contDiff`); `Complex.reCLM.contDiff.comp`.
About 60 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_X_smooth (ω : CaΩ) : ContDiff ℝ 2 (fun θ => caX θ ω) := by
  by_cases hω : ω ∈ caGood caWeight
  · obtain ⟨a, b, c, K, hK, hrep⟩ := ca_smooth_rep hω
    apply contDiff_pi.2
    intro i
    have hc0 : ContDiff ℝ 2 (fun θ => caCoef θ 0) := by
      have hK0 : Continuous (fun t : ℝ => ((Real.cos (π * ((0 : ℤ) : ℝ) * (t + Tspan / 2) / Tspan) : ℝ) : ℂ)) := by
        fun_prop
      have h := (contDiff_const (c := ((Tspan : ℂ))⁻¹)).mul
        (ca_contDiff_paramInt_complex caE (fun n => ca_caE_contDiff n) _ hK0 (-(Tspan / 2)) (Tspan / 2) 2)
      convert h using 1
      funext θ
      exact ca_coef_cos θ 0
    have h1 : ContDiff ℝ 2 (fun θ => caE1 θ (Tspan / 2)) := by
      have hp : ContDiff ℝ 2 (fun θ : Θ => (θ, (Tspan / 2 : ℝ))) :=
        contDiff_id.prodMk contDiff_const
      have := (ca_caE1_contDiff 2).comp hp
      exact this
    have h2 : ContDiff ℝ 2 (fun θ => caE1 θ (-(Tspan / 2))) := by
      have hp : ContDiff ℝ 2 (fun θ : Θ => (θ, (-(Tspan / 2) : ℝ))) :=
        contDiff_id.prodMk contDiff_const
      have := (ca_caE1_contDiff 2).comp hp
      exact this
    have h3 : ContDiff ℝ 2 (fun θ => ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * K i t) :=
      ca_contDiff_paramInt_complex caE2 (fun n => ca_caE2_contDiff n) (K i) (hK i) _ _ 2
    have hsum : ContDiff ℝ 2 (fun θ => a i * caCoef θ 0 + b i * caE1 θ (Tspan / 2) +
        c i * caE1 θ (-(Tspan / 2)) + ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * K i t) :=
      ((((contDiff_const (c := a i)).mul hc0).add ((contDiff_const (c := b i)).mul h1)).add
        ((contDiff_const (c := c i)).mul h2)).add h3
    have hfun : (fun θ => caX θ ω i) = fun θ => (a i * caCoef θ 0 + b i * caE1 θ (Tspan / 2) +
        c i * caE1 θ (-(Tspan / 2)) + ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * K i t).re :=
      funext fun θ => hrep θ i
    rw [hfun]
    exact Complex.reCLM.contDiff.comp hsum
  · have h0 : ∀ θ, caX θ ω = 0 := fun θ => by simp [caX, caSerX, hω]
    simp only [h0]
    exact contDiff_const

end GwPaper.Cr
