-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbInnerPt
import GwPaper.CbLrLint
import GwPaper.CbGarbField

/-!
# Cb: averaging the population likelihood ratio of the garbled field over the second copy

For `0 < D < D'`, `a = D/D'`, `b = √(1 - a²)` and every `ω`:
`∫ lrPop_D(obs0 X̃(ω, ω')) dP(ω') = lrPop_{D'}(obs0 X(ω))`, `X̃ = cbGarb a b X`
(in `ℝ≥0∞`, i.e. as an identity of lintegrals of `ofReal`). Combined with `λ(D', c) = a² λ(D, c)` (GwQ6
`lamOf_scale`) this is the conditional-expectation identity behind the monotonicity in `D`.

## Proof plan
`haveI := hX.isProb`; `a := D / D'`, `0 < a < 1`, `b := √(1 - a²) > 0`, `a² + b² = 1` (`Real.sq_sqrt`), `b ≠ 0`.
1. LHS: rewrite each `ofReal (lrPop D (obs0 X̃ (ω, ω')))` with `cbLrPop_lintegral` (paths of `X̃` continuous:
   `(cbField_continuous hX ω).const_smul a |>.add ((cbField_continuous hX ω').const_smul b)`), and
   `X̃ θ (ω, ω') = a • X θ ω + b • X θ ω'` (`rfl`).
2. `lintegral_const_mul` (measurability in `ω'` via joint measurability), then swap `∫⁻ ω'` inside
   `∫⁻_K ∫⁻_c` (`lintegral_lintegral_swap` twice; `AEMeasurable` of
   `(θ, c, ω') ↦ ofReal (Lam4 (lamOf D c) (twoF (a • X θ ω + b • X θ ω')))` from `cbField_meas_uncurry hX`,
   `cbLam4_continuous`, continuity of `lamOf D` in `c`).
3. Inner: `cbInnerPt hX hab hb (lamOf_nonneg D c) θ (X θ ω)` gives `ofReal (Lam4 (a² lamOf D c) (twoF (X θ ω)))`,
   and `a² lamOf D c = lamOf D' c` (`GwQ6.lamOf_scale hD hD' c`).
4. Fold back with `cbLrPop_lintegral` for `X` at `D'`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbInnerLR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) {D D' : ℝ} (hD : 0 < D) (hDD : D < D') (ω : Ω) :
    ∫⁻ ω', ENNReal.ofReal
        (lrPop D (obs0 (cbGarb (D / D') (Real.sqrt (1 - (D / D') ^ 2)) X) (ω, ω'))) ∂P =
      ENNReal.ofReal (lrPop D' (obs0 X ω)) := by
  have hP := hX.isProb
  set a : ℝ := D / D' with ha
  have ha0 : 0 < a := div_pos hD (hD.trans hDD)
  have ha1 : a < 1 := (div_lt_one (hD.trans hDD)).2 hDD
  have hD' : 0 < D' := hD.trans hDD
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  set b : ℝ := Real.sqrt (1 - a ^ 2) with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.2 h1a
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [hbdef, Real.sq_sqrt h1a.le]; ring
  have hbne : b ≠ 0 := hb0.ne'
  have hYc : ∀ q : Ω × Ω, Continuous fun θ => cbGarb a b X θ q := fun q =>
    ((cbField_continuous hX q.1).const_smul a).add ((cbField_continuous hX q.2).const_smul b)
  have hmu : Measurable (Function.uncurry X) := cbField_meas_uncurry hX
  have hlam : Continuous fun c : ℝ => GwQ1.lamOf D c := by
    unfold GwQ1.lamOf GwQ1.gOrient GwQ1.Rdepth; fun_prop
  -- the integrand
  have hG0 : Measurable fun p : (Ω × Θ) × ℝ =>
      ENNReal.ofReal (Lam4 (GwQ1.lamOf D p.2) (twoF (a • X p.1.2 ω + b • X p.1.2 p.1.1))) := by
    have h1 : Measurable fun p : (Ω × Θ) × ℝ => X p.1.2 p.1.1 :=
      hmu.comp (measurable_snd.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable fun p : (Ω × Θ) × ℝ => X p.1.2 ω :=
      hmu.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
    have h3 : Measurable fun p : (Ω × Θ) × ℝ => twoF (a • X p.1.2 ω + b • X p.1.2 p.1.1) :=
      cbTwoF_continuous.measurable.comp
        ((h2.const_smul a).add (h1.const_smul b))
    have h4 : Measurable fun p : (Ω × Θ) × ℝ => GwQ1.lamOf D p.2 :=
      hlam.measurable.comp measurable_snd
    have h5 : Measurable fun p : (Ω × Θ) × ℝ =>
        Lam4 (GwQ1.lamOf D p.2) (twoF (a • X p.1.2 ω + b • X p.1.2 p.1.1)) :=
      Measurable.comp (g := fun p : ℝ × ℝ => Lam4 p.1 p.2) (f := fun p : (Ω × Θ) × ℝ =>
        (GwQ1.lamOf D p.2, twoF (a • X p.1.2 ω + b • X p.1.2 p.1.1)))
        cbLam4_continuous.measurable (h4.prodMk h3)
    exact ENNReal.measurable_ofReal.comp h5
  let G : (Ω × Θ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Lam4 (GwQ1.lamOf D p.2) (twoF (a • X p.1.2 ω + b • X p.1.2 p.1.1)))
  have hG : Measurable G := hG0
  have hH1 : Measurable fun p : Ω × Θ => ∫⁻ c in Icc (0 : ℝ) 1, G (p, c) :=
    Measurable.lintegral_prod_right' hG
  have hstep1 : ∫⁻ ω', ENNReal.ofReal (lrPop D (obs0 (cbGarb a b X) (ω, ω'))) ∂P =
      ENNReal.ofReal ((volume Kbox).toReal)⁻¹ *
        ∫⁻ θ in Kbox, ∫⁻ c in Icc (0 : ℝ) 1,
          ∫⁻ ω', ENNReal.ofReal (Lam4 (GwQ1.lamOf D c) (twoF (a • X θ ω + b • X θ ω'))) ∂P := by
    have e1 : ∀ ω', ENNReal.ofReal (lrPop D (obs0 (cbGarb a b X) (ω, ω'))) =
        ENNReal.ofReal ((volume Kbox).toReal)⁻¹ *
          ∫⁻ θ in Kbox, ∫⁻ c in Icc (0 : ℝ) 1, G ((ω', θ), c) := fun ω' =>
      cbLrPop_lintegral hYc D (ω, ω')
    simp_rw [e1]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := volume.restrict Kbox) hH1)]
    congr 1
    rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict Kbox)
      (f := fun ω' θ => ∫⁻ c in Icc (0 : ℝ) 1, G ((ω', θ), c)) hH1.aemeasurable]
    refine lintegral_congr fun θ => ?_
    have hGθ : Measurable fun q : Ω × ℝ => G ((q.1, θ), q.2) :=
      hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun ω' c => G ((ω', θ), c)) hGθ.aemeasurable
  rw [hstep1, cbLrPop_lintegral (cbField_continuous hX) D' ω]
  congr 1
  refine setLIntegral_congr_fun cbKbox_measurable fun θ _ => ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun c _ => ?_
  have := cbInnerPt hX hab hbne (GwQ1.lamOf_nonneg D c) θ (X θ ω)
  rw [this, GwQ6.lamOf_scale hD hD' c]

end GwPaper.Cr
