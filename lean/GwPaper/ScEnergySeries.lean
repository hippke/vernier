-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScCauchy
import GwPaper.ScDensInt
import GwPaper.ScEnTail
import GwPaper.ScEllDeriv

/-!
# Sc package `ScEnergySeries`: `∫_{(0,t]} 4y ℓ'(y)² ρ₄(y) dy = scCapE0 λ t`

Pointwise (every real `y`): `4y · scEllD λ y ^ 2 · ρ₄(y) = Σ_k e^{-λ} scCE k (λ/2)^{k+2} densF (k+2) y`,
since `scEllD² = e^{-λ}(λ/4)² scSerFun 2 (λy/4)²` and (ScCauchy) `(λ/4)² (λy/4)^k · 4y · (y/4) e^{-y/2} /
(2(k+2)!) = μ^{k+2} (y/2)^{k+2} e^{-y/2}/(2(k+2)!) = μ^{k+2} densF (k+2) y`.
Then termwise integration with `∫_{(0,t]} densF (k+2) = 1 - chiSf (k+2) t`.

Source: `ScDefs.lean` header; the S2 certificate verifier step 4 (Laguerre/series form of `E|∇h|²`);
checked against quadrature.

## Proof plan
* `sc_hasSum_energy_density`: `(sc_hasSum_serFun2_sq (lam*y/4)).mul_left (e^{-λ} (λ/4)² · 4y · rho4 y)`,
  identify the sum (`unfold scEllD; rw [mul_pow, ← Real.exp_nat_mul...]`: `(e^{-λ/2})² = e^{-λ}` by
  `← Real.exp_add`/`sq`), identify the terms (`unfold GwQ1.densF rho4`, `mul_pow`, `div_pow`, `ring`).
* `sc_integrableOn_energy`: continuity (`sc_continuous_ellD`) on the compact `Icc 0 t`.
* `sc_integral_Ioc_energy`: as in `ScMassSeries`: `integral_tsum_of_summable_integral_norm` with
  `∫_{(0,t]} ‖F k‖ = e^{-λ} scCE k (λ/2)^{k+2} (1 - chiSf (k+2) t)` (nonneg: `sc_cE_pos`,
  `GwQ1.densF_nonneg`) and `sc_summable_capE0`; then `tsum_mul_left` and `unfold scCapE0`.
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

theorem sc_hasSum_energy_density (lam y : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-lam) * (scCE k * (lam / 2) ^ (k + 2) * densF (k + 2) y))
      (4 * y * scEllD lam y ^ 2 * rho4 y) := by
  have h := (sc_hasSum_serFun2_sq (lam * y / 4)).mul_left
    (Real.exp (-lam) * (lam / 4) ^ 2 * (4 * y) * rho4 y)
  convert h using 1
  · funext k
    unfold GwQ1.densF rho4
    have hf : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    field_simp
    simp only [div_pow, pow_add, h4]
    field_simp
    ring
  · unfold scEllD
    have he : Real.exp (-lam / 2) ^ 2 = Real.exp (-lam) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, he]
    ring

theorem sc_integrableOn_energy (lam t : ℝ) :
    IntegrableOn (fun y => 4 * y * scEllD lam y ^ 2 * rho4 y) (Ioc 0 t) := by
  have hc : Continuous (fun y => 4 * y * scEllD lam y ^ 2 * rho4 y) := by
    have := sc_continuous_ellD lam
    unfold rho4
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem sc_integral_Ioc_energy {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫ y in Ioc 0 t, 4 * y * scEllD lam y ^ 2 * rho4 y = scCapE0 lam t := by
  have hμ : 0 ≤ lam / 2 := by positivity
  set F : ℕ → ℝ → ℝ := fun k y =>
    Real.exp (-lam) * (scCE k * (lam / 2) ^ (k + 2) * densF (k + 2) y) with hF
  have hpt : ∀ y, 4 * y * scEllD lam y ^ 2 * rho4 y = ∑' k, F k y :=
    fun y => ((sc_hasSum_energy_density lam y).tsum_eq).symm
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioc 0 t)) :=
    fun k => ((sc_integrableOn_densF_Ioc (k + 2) t).const_mul _).const_mul _
  have hnk : ∀ k, ∫ y in Ioc 0 t, F k y =
      Real.exp (-lam) * (scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, integral_const_mul, sc_integral_Ioc_densF _ ht]
  have hnorm : ∀ k, ∫ y in Ioc 0 t, ‖F k y‖ =
      Real.exp (-lam) * (scCE k * (lam / 2) ^ (k + 2) * (1 - chiSf (k + 2) t)) := by
    intro k
    have : ∫ y in Ioc 0 t, ‖F k y‖ = ∫ y in Ioc 0 t, F k y := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
      have h0 : 0 ≤ F k y := by
        have := sc_cE_pos k
        have := densF_nonneg (k + 2) (le_of_lt hy.1)
        simp only [hF]
        positivity
      simpa using abs_of_nonneg h0
    rw [this, hnk]
  have hsum : Summable (fun k => ∫ y in Ioc 0 t, ‖F k y‖) := by
    simp_rw [hnorm]
    exact (sc_summable_capE0 hlam ht).mul_left _
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  simp_rw [← hpt] at h1
  rw [← h1]
  simp_rw [hnk]
  rw [tsum_mul_left]
  rfl

end GwPaper.Sg
