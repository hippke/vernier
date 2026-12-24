-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGarbLaw
import GwPaper.CbRotation
import GwPaper.CbLam4Basic

/-!
# Cb: radial garbling identity for `Λ₄`, integrated against radial test functions

For `a² + b² = 1`, `b ≠ 0`, `λ ≥ 0` and every measurable `φ : ℝ → [0, ∞]`:
`∫ φ(|z|²) E_W[Λ₄(λ; |a z + b W|²)] dη(z) = ∫ φ(|z|²) Λ₄(a² λ; |z|²) dη(z)`  (η = eta4).
This is the analytic heart of the monotonicity in `D` on the 2F field: averaging the likelihood ratio at
noncentrality `λ` of the garbled point `a z + b W` over the independent noise `W` gives the likelihood ratio at
noncentrality `a² λ` of `z` (U5 Lemma I5 is stated for the complex data `x`; on the 2F field this identity
replaces sufficiency).

## Proof plan (all integrals in `ℝ≥0∞`, Tonelli everywhere; `L λ y := ENNReal.ofReal (Lam4 λ y)`)
1. LHS `= ∫⁻∫⁻ φ(|z|²) L λ (|a z + b w|²) d(η⊗η)(z,w)` (`lintegral_prod`, `lintegral_const_mul'`/`mul_comm`;
   measurability: `cbLam4_continuous`, `twoF` continuous).
2. Change variables by `cbRot a b` (measure preserving, `cbRot_preserves`; involutive, `cbRot_involutive`):
   with `(z', w') = cbRot (z, w)`, `z = a z' + b w'` and `a z + b w = z'`, so the integrand becomes
   `φ(|a z' + b w'|²) L λ (|z'|²)` (`lintegral_map_equiv` or `MeasurePreserving.lintegral_comp`).
3. `= ∫⁻ L λ (|z'|²) [∫⁻ φ(|a z' + b w'|²) dη(w')] dη(z')` (`lintegral_prod`), and by `cbGarbLaw`
   (`lintegral_map` on both sides of the law equality) the inner integral is
   `Φ(|z'|²)`, `Φ y := ∫⁻ φ(garb a b (y, w)) dη(w)`.
4. The law of `|z'|²` under `η` is `chi2 1` (`GwQ1.law_sumsq_eq_ncx2 0 0` + `GwQ1.ncx2_zero`, i.e. `twoF` with
   zero shift), so step 3 `= ∫⁻ L λ y Φ(y) d chi2 1 (y)`. Since `chi2 1` lives on `(0,∞)` and there
   `Lam4 λ = ncx2LR λ` (`cbLam4_eq_ncx2LR`), `GwQ1.ncx2_eq_withDensity_chi2` turns it into `∫⁻ Φ d ncx2 λ`
   (`lintegral_withDensity_eq_lintegral_mul`, a.e. congruence on `(0,∞)`: `chi2 1 (Iic 0) = 0` from
   `chiDens 1 = 0` on `Iic 0`).
5. `∫⁻ Φ d ncx2 λ = ∫⁻ φ d((ncx2 λ ⊗ η).map garb) = ∫⁻ φ d ncx2 (a² λ)` (`lintegral_prod`,
   `lintegral_map`, `GwQ6.garb_ncx2 a b hab hb λ.toNNReal`, `(a^2).toNNReal * λ.toNNReal = (a²λ).toNNReal`).
6. Reverse steps 4 for `a² λ`: `∫⁻ φ d ncx2(a²λ) = ∫⁻ φ(y) L(a²λ) y d chi2 1 = ∫⁻ φ(|z|²) L(a²λ)(|z|²) dη`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

private instance cbrl_prob : IsProbabilityMeasure eta4 := by
  unfold eta4; infer_instance

private lemma cbrl_twoF_meas : Measurable twoF := by
  unfold twoF; fun_prop

private lemma cbrl_twoF_nonneg (z : V4) : 0 ≤ twoF z := by
  unfold twoF; positivity

private lemma cbrl_L_meas (lam : ℝ) : Measurable fun y : ℝ => ENNReal.ofReal (Lam4 lam y) :=
  ((cbLam4_continuous.comp (Continuous.prodMk continuous_const continuous_id)).measurable).ennreal_ofReal

/-- The law of `twoF` under `eta4` is `chi2 1`. -/
private lemma cbrl_law_twoF : eta4.map twoF = GwQ1.chi2 1 := by
  have h := GwQ1.law_sumsq_eq_ncx2 (fun _ => (0 : ℝ)) 0 (by simp)
  rw [GwQ1.ncx2_zero] at h
  rw [← h]
  have : (fun x : Fin 4 → ℝ => ∑ k, (x k + (fun _ => (0 : ℝ)) k) ^ 2) = twoF := by
    funext x; simp [twoF]
  rw [this]; rfl

/-- Radial tilting: `∫ ψ(|z|²) Λ₄(λ;|z|²) dη = ∫ ψ d ncx2 λ`. -/
private lemma cbrl_tilt {lam : ℝ} (hlam : 0 ≤ lam) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ z, ψ (twoF z) * ENNReal.ofReal (Lam4 lam (twoF z)) ∂eta4 =
      ∫⁻ y, ψ y ∂(GwQ1.ncx2 lam.toNNReal) := by
  have h1 : ∀ z, ψ (twoF z) * ENNReal.ofReal (Lam4 lam (twoF z)) =
      (fun y => ENNReal.ofReal (GwQ1.ncx2LR lam.toNNReal y) * ψ y) (twoF z) := by
    intro z
    simp only
    rw [cbLam4_eq_ncx2LR hlam (cbrl_twoF_nonneg z), mul_comm]
  simp_rw [h1]
  have hm : Measurable fun y => ENNReal.ofReal (GwQ1.ncx2LR lam.toNNReal y) * ψ y :=
    (GwQ1.measurable_ncx2LR _).ennreal_ofReal.mul hψ
  rw [← lintegral_map hm cbrl_twoF_meas, cbrl_law_twoF, GwQ1.ncx2_eq_withDensity_chi2,
    lintegral_withDensity_eq_lintegral_mul _ (GwQ1.measurable_ncx2LR _).ennreal_ofReal hψ]
  rfl

theorem cbRadialLint {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ (twoF z) * ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂eta4 ∂eta4 =
      ∫⁻ z, φ (twoF z) * ENNReal.ofReal (Lam4 (a ^ 2 * lam) (twoF z)) ∂eta4 := by
  have hL := cbrl_L_meas lam
  have hT := cbrl_twoF_meas
  have hlin : Measurable fun p : V4 × V4 => a • p.1 + b • p.2 := by fun_prop
  -- Step 1: joint integral
  have hG : Measurable fun p : V4 × V4 =>
      φ (twoF p.1) * ENNReal.ofReal (Lam4 lam (twoF (a • p.1 + b • p.2))) :=
    (hφ.comp (hT.comp measurable_fst)).mul (hL.comp (hT.comp hlin))
  have step1 : ∫⁻ z, φ (twoF z) * ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂eta4 ∂eta4 =
      ∫⁻ p, φ (twoF p.1) * ENNReal.ofReal (Lam4 lam (twoF (a • p.1 + b • p.2))) ∂(eta4.prod eta4) := by
    rw [lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun z => ?_
    have hz : Measurable fun w : V4 => ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) :=
      hL.comp (hT.comp (by fun_prop))
    exact (lintegral_const_mul _ hz).symm
  -- Step 2: rotation
  set F : V4 × V4 → ℝ≥0∞ := fun p =>
    φ (twoF (a • p.1 + b • p.2)) * ENNReal.ofReal (Lam4 lam (twoF p.1)) with hFdef
  have hF : Measurable F := (hφ.comp (hT.comp hlin)).mul (hL.comp (hT.comp measurable_fst))
  have hcomp : (fun p : V4 × V4 =>
      φ (twoF p.1) * ENNReal.ofReal (Lam4 lam (twoF (a • p.1 + b • p.2)))) = F ∘ cbRot a b := by
    funext p
    have e : a • (cbRot a b p).1 + b • (cbRot a b p).2 = p.1 := by
      funext k
      simp only [cbRot, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (p.1 k) * hab
    simp only [Function.comp, hFdef, e]
    rfl
  have step2 : ∫⁻ p, φ (twoF p.1) * ENNReal.ofReal (Lam4 lam (twoF (a • p.1 + b • p.2)))
      ∂(eta4.prod eta4) = ∫⁻ p, F p ∂(eta4.prod eta4) := by
    rw [hcomp]
    conv_rhs => rw [← cbRot_preserves hab]
    rw [lintegral_map hF (cbRot_measurable a b)]
    rfl
  -- Step 3: inner integral via the garbling law
  set Φ : ℝ → ℝ≥0∞ := fun y => ∫⁻ w, φ (GwQ6.garb a b (y, w)) ∂eta4 with hΦdef
  have hgarb : Measurable fun p : ℝ × V4 => φ (GwQ6.garb a b p) := hφ.comp (GwQ6.measurable_garb a b)
  have hΦ : Measurable Φ := hgarb.lintegral_prod_right'
  have step3 : ∫⁻ p, F p ∂(eta4.prod eta4) =
      ∫⁻ z, Φ (twoF z) * ENNReal.ofReal (Lam4 lam (twoF z)) ∂eta4 := by
    rw [lintegral_prod _ hF.aemeasurable]
    refine lintegral_congr fun z => ?_
    simp only [hFdef]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h1 : ∫⁻ w, φ (twoF (a • z + b • w)) ∂eta4 =
        ∫⁻ y, φ y ∂(eta4.map fun w => twoF (a • z + b • w)) :=
      (lintegral_map hφ (hT.comp (by fun_prop))).symm
    have hm : Measurable fun w : V4 => GwQ6.garb a b (twoF z, w) :=
      (GwQ6.measurable_garb a b).comp (by fun_prop)
    rw [h1, cbGarbLaw a hb z, lintegral_map hφ hm]
  -- Step 4: tilt
  have step4 := cbrl_tilt hlam hΦ
  -- Step 5: garbling of ncx2
  have step5 : ∫⁻ y, Φ y ∂(GwQ1.ncx2 lam.toNNReal) =
      ∫⁻ y, φ y ∂(GwQ1.ncx2 (a ^ 2 * lam).toNNReal) := by
    have hm : (a ^ 2 * lam).toNNReal = (a ^ 2).toNNReal * lam.toNNReal :=
      Real.toNNReal_mul (sq_nonneg a)
    rw [hm, ← GwQ6.garb_ncx2 a b hab hb lam.toNNReal, lintegral_map hφ (GwQ6.measurable_garb a b),
      lintegral_prod _ hgarb.aemeasurable]
    rfl
  -- Step 6
  have step6 := cbrl_tilt (mul_nonneg (sq_nonneg a) hlam) hφ
  rw [step1, step2, step3, step4, step5, step6]

end GwPaper.Cr
