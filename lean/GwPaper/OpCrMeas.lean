-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpAmp

/-!
# OpCrMeas: joint measurability of Cr's observation map

## Proof plan
* `op_gam_continuous`: `Cr.gam Δ = T⁻¹ ∫_{-T/2}^{T/2} exp(i φ_Δ(t)) dt`; the integrand is jointly continuous in `(Δ, t)`
  (`Cr.phase` is polynomial), so `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` (or
  `continuous_parametric_intervalIntegral_of_continuous`) gives continuity; multiply by the constant.
* `op_obs1_measurable`: `measurable_pi_lambda`; for fixed `θ` the coordinate is `Kbox.indicator (…) θ`: if `θ ∉ Kbox` it is `0`,
  else `twoF (X θ q.2.2 + Rcov (gam (q.1 - θ)) *ᵥ q.2.1)`: `(hX.meas θ).comp (measurable_snd.snd)` plus a continuous (hence
  measurable) function of `(q.1, q.2.1)` (`op_gam_continuous`, `Cr.Rcov` continuous in `g` entrywise, `Matrix.mulVec`
  continuous), `twoF` continuous.
* `op_physPop_measurable`, `op_isoPop_measurable`: compose `op_obs1_measurable` with the measurable parameter maps
  (`op_measurable_physAmp₂`; `Cr.ampOf D c z = √(lamOf D c) • unitDir z` measurable: `Measurable.smul`, `Measurable.inv`,
  `Real.continuous_sqrt.measurable`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_gam_continuous : Continuous Cr.gam := by
  have hph : Continuous (fun p : Cr.Θ × ℝ => Cr.phase p.1 p.2) := by
    unfold Cr.phase
    fun_prop
  have hjoint : Continuous
      (fun p : Cr.Θ × ℝ => Complex.exp (Complex.I * (Cr.phase p.1 p.2 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hph))
  unfold Cr.gam
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _)

private lemma op_rcov_gam_continuous :
    Continuous (fun Δ : Cr.Θ => Cr.Rcov (Cr.gam Δ)) := by
  have hg := op_gam_continuous
  have hre : Continuous fun Δ => (Cr.gam Δ).re := Complex.continuous_re.comp hg
  have him : Continuous fun Δ => (Cr.gam Δ).im := Complex.continuous_im.comp hg
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Cr.Rcov] <;> fun_prop

private lemma op_twoF_continuous : Continuous Cr.twoF := by
  unfold Cr.twoF
  fun_prop

private lemma op_obs1_aux {Ω : Type*} [MeasurableSpace Ω] (F : Cr.Θ × Cr.V4 → Cr.V4)
    (hF : Continuous F) (a : Cr.Θ × Cr.V4 × Ω → Cr.V4) (ha : Measurable a) :
    Measurable (fun q : Cr.Θ × Cr.V4 × Ω => Cr.twoF (a q + F (q.1, q.2.1))) := by
  have hp : Measurable (fun q : Cr.Θ × Cr.V4 × Ω => ((q.1, q.2.1) : Cr.Θ × Cr.V4)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h3 : Measurable (fun q : Cr.Θ × Cr.V4 × Ω => F (q.1, q.2.1)) := hF.measurable.comp hp
  exact op_twoF_continuous.measurable.comp (ha.add h3)

theorem op_obs1_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) :
    Measurable (fun q : Cr.Θ × V4 × Ω => Cr.obs1 X q.1 q.2.1 q.2.2) := by
  refine Measurable.of_eval fun θ => ?_
  by_cases hθ : θ ∈ Cr.Kbox
  · have hfun : (fun q : Cr.Θ × V4 × Ω => Cr.obs1 X q.1 q.2.1 q.2.2 θ) =
        fun q => Cr.twoF (X θ q.2.2 + (Cr.Rcov (Cr.gam (q.1 - θ))).mulVec q.2.1) := by
      funext q
      simp [Cr.obs1, Cr.sigMean, Set.indicator_of_mem hθ]
    rw [hfun]
    exact op_obs1_aux (fun p => (Cr.Rcov (Cr.gam (p.1 - θ))).mulVec p.2)
      ((op_rcov_gam_continuous.comp (continuous_fst.sub continuous_const)).matrix_mulVec
        continuous_snd)
      (fun q => X θ q.2.2) ((hX.meas θ).comp (measurable_snd.comp measurable_snd))
  · have hfun : (fun q : Cr.Θ × V4 × Ω => Cr.obs1 X q.1 q.2.1 q.2.2 θ) = fun _ => (0 : ℝ) := by
      funext q
      simp [Cr.obs1, Set.indicator_of_notMem hθ]
    rw [hfun]
    exact measurable_const

private lemma op_obs1_comp {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {X : Cr.Θ → Ω → Cr.V4} (hX : Cr.IsMIQField P X) {f : S → Cr.Θ} {g : S → V4} {h : S → Ω}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun s : S => Cr.obs1 X (f s) (g s) (h s)) := by
  have hm := op_obs1_measurable hX
  have hs : Measurable (fun s : S => ((f s, g s, h s) : Cr.Θ × V4 × Ω)) :=
    hf.prodMk (hg.prodMk hh)
  have := hm.comp hs
  exact this

theorem op_physPop_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (D : ℝ) :
    Measurable (fun q : ℝ × Cr.Θ × (Bool × ℝ × ℝ) × Ω =>
      Cr.obs1 X q.2.1 (Real.sqrt (GwQ1.Rdepth D) • physAmp q.1 q.2.2.1) q.2.2.2) := by
  have hA : Measurable (fun q : ℝ × Cr.Θ × (Bool × ℝ × ℝ) × Ω =>
      Real.sqrt (GwQ1.Rdepth D) • physAmp q.1 q.2.2.1) :=
    (op_measurable_physAmp₂.comp (measurable_fst.prodMk (measurable_fst.comp
        (measurable_snd.comp measurable_snd)))).const_smul (Real.sqrt (GwQ1.Rdepth D))
  exact op_obs1_comp hX (measurable_fst.comp measurable_snd) hA
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem op_isoPop_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (D : ℝ) :
    Measurable (fun q : ℝ × Cr.Θ × V4 × Ω => Cr.obs1 X q.2.1 (Cr.ampOf D q.1 q.2.2.1) q.2.2.2) := by
  have hu : Measurable (fun q : ℝ × Cr.Θ × V4 × Ω => Cr.unitDir q.2.2.1) := by
    unfold Cr.unitDir
    have h : Measurable (fun q : ℝ × Cr.Θ × V4 × Ω => Cr.twoF q.2.2.1) :=
      op_twoF_continuous.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    exact (Real.continuous_sqrt.measurable.comp h).inv.smul
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hl : Measurable (fun q : ℝ × Cr.Θ × V4 × Ω => GwQ1.lamOf D q.1) := by
    have hc : Continuous (fun c : ℝ => GwQ1.lamOf D c) := by
      unfold GwQ1.lamOf GwQ1.gOrient
      fun_prop
    exact hc.measurable.comp measurable_fst
  have hA : Measurable (fun q : ℝ × Cr.Θ × V4 × Ω => Cr.ampOf D q.1 q.2.2.1) :=
    (Real.continuous_sqrt.measurable.comp hl).smul hu
  exact op_obs1_comp hX (measurable_fst.comp measurable_snd) hA
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

end GwPaper.Op
