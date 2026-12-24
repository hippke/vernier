-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbRadialAe

/-!
# Cb: the radial garbling identity for every `z`

`E_W Λ₄(λ; |a z + b W|²) = Λ₄(a²λ; |z|²)` for all `z ∈ ℝ⁴` (`W ~ eta4`, `a² + b² = 1`, `b ≠ 0`, `λ ≥ 0`),
together with integrability of `w ↦ Λ₄(λ; |a z + b w|²)`.
Checked numerically.

## Proof plan
* Domination: `0 ≤ Lam4 λ y ≤ exp(√(λ y))` (`cbLam4_nonneg`, `cbLam4_le_exp`) and
  `√(twoF v) ≤ Σ_k |v k|` (`Real.sqrt_le_sqrt` + `(Σ|v_k|)² ≥ Σ v_k²`), so for `‖z‖ ≤ R`:
  `Lam4 λ (twoF (a z + b w)) ≤ exp(√λ (|a| · 4R + |b| Σ_k |w k|))`; the bound is `η`-integrable
  (`= C · Π_k ∫ exp(√λ |b| |t|) dN(0,1)(t)`: `integral_fintype_prod_eq_prod` / `lintegral_fintype_prod`, and
  `exp(c|t|) ≤ exp(ct) + exp(-ct)` with the Gaussian mgf `integrable_exp_mul_gaussianReal`).
* `cbRadial_integrable`: from the domination at `R = ‖z‖`.
* Continuity of `z ↦ ∫ w, Lam4 λ (twoF (a z + b w)) ∂η` (`continuous_of_dominated` with the bound above on
  balls, continuity of the integrand in `z` by `cbLam4_continuous`) and of `z ↦ Lam4 (a²λ) (twoF z)`.
* From `cbRadialAe` (lintegral form) and integrability: `ofReal (∫ ...) = ∫⁻ ofReal ...`
  (`ofReal_integral_eq_lintegral_ofReal`), so the two real continuous functions agree `η`-a.e.;
  `volume ≪ eta4` (`Measure.pi` of `gaussianReal_absolutelyContinuous'`-type lemma: `volume ≪ gaussianReal 0 1`,
  and `Measure.AbsolutelyContinuous.pi`-style argument, or directly: `eta4 = volume.withDensity (positive pdf)`),
  hence they agree `volume`-a.e. and therefore everywhere (`Continuous.ae_eq_iff_eq volume`, `Real` Lebesgue measure
  on `Fin 4 → ℝ` is `Measure.IsOpenPosMeasure`). Take `ENNReal.toReal` of both sides (nonneg).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

private instance cbpt_openPos : Measure.IsOpenPosMeasure eta4 := by
  have h : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  unfold eta4; infer_instance

private lemma cbpt_twoF_cont : Continuous twoF := by
  unfold twoF; fun_prop

private lemma cbpt_twoF_nonneg (v : V4) : 0 ≤ twoF v := by
  unfold twoF; positivity

private lemma cbpt_sqrt_le (v : V4) : Real.sqrt (twoF v) ≤ ∑ k, |v k| := by
  unfold twoF
  simp only [Fin.sum_univ_four]
  rw [Real.sqrt_le_left (by positivity)]
  have h0 := abs_nonneg (v 0); have h1 := abs_nonneg (v 1)
  have h2 := abs_nonneg (v 2); have h3 := abs_nonneg (v 3)
  have e0 := sq_abs (v 0); have e1 := sq_abs (v 1); have e2 := sq_abs (v 2); have e3 := sq_abs (v 3)
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3, mul_nonneg h1 h2,
    mul_nonneg h1 h3, mul_nonneg h2 h3]

private lemma cbpt_sum_le (a b : ℝ) (z w : V4) :
    ∑ k, |(a • z + b • w) k| ≤ |a| * ∑ k, |z k| + |b| * ∑ k, |w k| := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * z k + b * w k| ≤ |a * z k| + |b * w k| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]

private lemma cbpt_bound {a b lam : ℝ} (hlam : 0 ≤ lam) {R : ℝ} (z w : V4)
    (hz : ∑ k, |z k| ≤ R) :
    Lam4 lam (twoF (a • z + b • w)) ≤
      Real.exp (Real.sqrt lam * (|a| * R)) * ∏ k, Real.exp (Real.sqrt lam * |b| * |w k|) := by
  have hy := cbpt_twoF_nonneg (a • z + b • w)
  refine (cbLam4_le_exp hlam hy).trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
  apply Real.exp_le_exp.2
  rw [Real.sqrt_mul hlam]
  have h1 := cbpt_sqrt_le (a • z + b • w)
  have h2 := cbpt_sum_le a b z w
  have hs := Real.sqrt_nonneg lam
  have hab : |a| * ∑ k, |z k| ≤ |a| * R := mul_le_mul_of_nonneg_left hz (abs_nonneg a)
  calc Real.sqrt lam * Real.sqrt (twoF (a • z + b • w))
      ≤ Real.sqrt lam * (|a| * R + |b| * ∑ k, |w k|) :=
        mul_le_mul_of_nonneg_left (by linarith) hs
    _ = _ := by ring

private lemma cbpt_prod_integrable (c : ℝ) :
    Integrable (fun w : V4 => ∏ k, Real.exp (c * |w k|)) eta4 := by
  have h1 : Integrable (fun t : ℝ => Real.exp (c * |t|)) (gaussianReal 0 1) := by
    have h2 : Integrable (fun t : ℝ => Real.exp (c * t) + Real.exp ((-c) * t)) (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))
    refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      have := Real.exp_pos ((-c) * t); linarith
    · rw [abs_of_nonpos ht]
      have := Real.exp_pos (c * t)
      have e : (-c) * t = c * (-t) := by ring
      rw [← e]; linarith
  unfold eta4
  exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => Real.exp (c * |t|))
    (fun _ => h1)

private lemma cbpt_cont_integrand {a b lam : ℝ} (z : V4) :
    Continuous fun w : V4 => Lam4 lam (twoF (a • z + b • w)) := by
  have h := cbLam4_continuous.comp
    ((continuous_const (y := lam)).prodMk (cbpt_twoF_cont.comp (show Continuous fun w : V4 => a • z + b • w by fun_prop)))
  exact h

theorem cbRadial_integrable {a b : ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (z : V4) :
    Integrable (fun w => Lam4 lam (twoF (a • z + b • w))) eta4 := by
  have hB := (cbpt_prod_integrable (Real.sqrt lam * |b|)).const_mul
    (Real.exp (Real.sqrt lam * (|a| * ∑ k, |z k|)))
  refine hB.mono' (cbpt_cont_integrand z).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cbLam4_nonneg hlam (cbpt_twoF_nonneg _))]
  exact cbpt_bound hlam z w le_rfl

private lemma cbpt_cont_int {a b lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous fun z : V4 => ∫ w, Lam4 lam (twoF (a • z + b • w)) ∂eta4 := by
  rw [continuous_iff_continuousAt]
  intro z0
  have hS : Continuous fun z : V4 => ∑ k, |z k| := by fun_prop
  have hev : ∀ᶠ z in nhds z0, ∑ k, |z k| ≤ (∑ k, |z0 k|) + 1 := by
    have : ∀ᶠ z in nhds z0, ∑ k, |z k| < (∑ k, |z0 k|) + 1 :=
      hS.continuousAt.eventually_lt continuousAt_const (by linarith)
    exact this.mono fun z hz => hz.le
  refine continuousAt_of_dominated
    (bound := fun w => Real.exp (Real.sqrt lam * (|a| * ((∑ k, |z0 k|) + 1))) *
      ∏ k, Real.exp (Real.sqrt lam * |b| * |w k|)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun z => (cbpt_cont_integrand z).aestronglyMeasurable
  · filter_upwards [hev] with z hz
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (cbLam4_nonneg hlam (cbpt_twoF_nonneg _))]
    exact cbpt_bound hlam z w hz
  · exact (cbpt_prod_integrable (Real.sqrt lam * |b|)).const_mul _
  · refine Filter.Eventually.of_forall fun w => ?_
    have h := cbLam4_continuous.comp
      ((continuous_const (y := lam)).prodMk (cbpt_twoF_cont.comp
        (show Continuous fun z : V4 => a • z + b • w by fun_prop)))
    exact h.continuousAt

theorem cbRadialPt {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) (z : V4) :
    ∫ w, Lam4 lam (twoF (a • z + b • w)) ∂eta4 = Lam4 (a ^ 2 * lam) (twoF z) := by
  have hc1 := cbpt_cont_int (a := a) (b := b) hlam
  have hc2 : Continuous fun z : V4 => Lam4 (a ^ 2 * lam) (twoF z) := by
    have h := cbLam4_continuous.comp ((continuous_const (y := a ^ 2 * lam)).prodMk cbpt_twoF_cont)
    exact h
  have hlam' : 0 ≤ a ^ 2 * lam := by positivity
  have hae : (fun z : V4 => ∫ w, Lam4 lam (twoF (a • z + b • w)) ∂eta4) =ᵐ[eta4]
      fun z => Lam4 (a ^ 2 * lam) (twoF z) := by
    filter_upwards [cbRadialAe hab hb hlam] with z hz
    have hnn : ∀ w : V4, 0 ≤ Lam4 lam (twoF (a • z + b • w)) := fun w =>
      cbLam4_nonneg hlam (cbpt_twoF_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (cbRadial_integrable hlam z)
      (Filter.Eventually.of_forall hnn)] at hz
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn)
      (cbLam4_nonneg hlam' (cbpt_twoF_nonneg z))).1 hz
  exact congrFun ((Continuous.ae_eq_iff_eq eta4 hc1 hc2).1 hae) z

end GwPaper.Cr
