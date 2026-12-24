-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: almost-sure limits of real Gaussians are Gaussian

**Statement.** If `Y n → Z` a.s., `Y n ~ N(m n, v n)`, `m n → m0` and `v n → v0`, then `Z ~ N(m0, v0)`.
Used by the series construction (CaGSeries) and the jet (CaJetLaw).

**Plan.** `Measure.ext_of_charFun`. For `t : ℝ`:
`charFun (P.map Z) t = ∫ exp(i t Z) dP` (`charFun_apply_real`, `integral_map` with `hZ`),
`= lim ∫ exp(i t Y n) dP` by `tendsto_integral_of_dominated_convergence` (bound `1`, integrable on a
probability space; pointwise limit from `hlim` and continuity of `x ↦ exp(i t x)`),
`∫ exp(i t Y n) dP = charFun (gaussianReal (m n) (v n)) t = exp(i t m n - v n t²/2)` (`charFun_gaussianReal`),
whose limit is `exp(i t m0 - v0 t²/2) = charFun (gaussianReal m0 v0) t` (continuity of `cexp`);
`tendsto_nhds_unique`. About 60 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

open Complex in

theorem ca_gauss_lim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P) (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {m0 : ℝ} {v0 : ℝ≥0}
    (hlaw : ∀ n, P.map (Y n) = gaussianReal (m n) (v n))
    (hm : Tendsto m atTop (𝓝 m0)) (hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (v0 : ℝ))) :
    P.map Z = gaussianReal m0 v0 := by
  have hprob : ∀ (W : Ω → ℝ), AEMeasurable W P → IsProbabilityMeasure (P.map W) :=
    fun W hW => ⟨by rw [Measure.map_apply_of_aemeasurable hW MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (P.map Z) := hprob Z hZ
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hcont : Continuous (fun x : ℝ => cexp ((t : ℂ) * x * I)) := by fun_prop
  have hmeas : ∀ (W : Ω → ℝ), AEMeasurable W P →
      charFun (P.map W) t = ∫ ω, cexp ((t : ℂ) * (W ω : ℂ) * I) ∂P := by
    intro W hW
    rw [charFun_apply_real, integral_map hW hcont.aestronglyMeasurable]
  have hlim' : Tendsto (fun n => ∫ ω, cexp ((t : ℂ) * (Y n ω : ℂ) * I) ∂P) atTop
      (𝓝 (∫ ω, cexp ((t : ℂ) * (Z ω : ℂ) * I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro n
      exact (hcont.comp_aestronglyMeasurable (hY n).aestronglyMeasurable) 
    · exact integrable_const _
    · intro n
      refine Filter.Eventually.of_forall fun ω => ?_
      have : ‖cexp ((t : ℂ) * (Y n ω : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      exact this.le
    · filter_upwards [hlim] with ω hω
      exact (hcont.tendsto _).comp hω
  have hseq : ∀ n, ∫ ω, cexp ((t : ℂ) * (Y n ω : ℂ) * I) ∂P =
      cexp ((t : ℂ) * (m n : ℂ) * I - (v n : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro n
    rw [← hmeas (Y n) (hY n), hlaw n, charFun_gaussianReal]
  have hlim2 : Tendsto (fun n => ∫ ω, cexp ((t : ℂ) * (Y n ω : ℂ) * I) ∂P) atTop
      (𝓝 (cexp ((t : ℂ) * (m0 : ℂ) * I - (v0 : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    simp_rw [hseq]
    have hm' : Tendsto (fun n => (m n : ℂ)) atTop (𝓝 (m0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hm
    have hv' : Tendsto (fun n => ((v n : ℝ) : ℂ)) atTop (𝓝 ((v0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hv
    have h1 : Tendsto (fun n => (t : ℂ) * (m n : ℂ) * I - ((v n : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        atTop (𝓝 ((t : ℂ) * (m0 : ℂ) * I - ((v0 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) :=
      ((hm'.const_mul (t : ℂ)).mul_const I).sub ((hv'.mul_const _).div_const 2)
    exact (Complex.continuous_exp.tendsto _).comp h1
  have := tendsto_nhds_unique hlim' hlim2
  rw [hmeas Z hZ, this, charFun_gaussianReal]

end GwPaper.Cr
