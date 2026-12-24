-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Erlang

/-!
# MxChi2Mgf — moment generating function of the even-degree chi-square laws

**Statement.** For `θ < 1/2`, `x ↦ exp(θ x)` is integrable for `GwQ1.chi2 k` (chi-square with `2k+2` degrees of
freedom, density `e^{-x/2} (x/2)^k / (2 k!)` on `x > 0`) and `∫ exp(θ x) d(chi2 k) = (1 - 2θ)^{-(k+1)}`.

**Proof plan.** Put `b = 1/2 - θ > 0`.
* `GwQ1.chi2 k = volume.withDensity (ofReal ∘ chiDens k)`; use `integral_withDensity_eq_integral_toReal_smul`
  (density measurable: `GwQ4`-style `measurable_chiDens`, or `Measurable.ite measurableSet_Ioi` of a continuous
  function; finite) and `ENNReal.toReal_ofReal (chiDens_nonneg)`; `chiDens k x = 0` for `x ≤ 0`, so the integral
  is `∫_{Ioi 0} densF k x * exp(θ x)` (`setIntegral_eq_integral_of_forall_compl_eq_zero` or
  `integral_indicator`).
* `densF k x * exp(θ x) = x^k * exp(-(b x)) / (2^(k+1) k!)` (`Real.exp_add`, `div_pow`, `ring`).
* `integral_rpow_mul_exp_neg_mul_Ioi (a := k+1) (r := b)` with `x^((k+1:ℝ)-1) = x^k` on `Ioi 0`
  (`Real.rpow_natCast`, `setIntegral_congr_fun`) and `Real.Gamma_nat_eq_factorial`:
  `∫_{Ioi 0} x^k e^{-bx} = k! / b^(k+1)`. Then `k!/b^(k+1) / (2^(k+1) k!) = (2b)^{-(k+1)} = (1-2θ)^{-(k+1)}`
  (`field_simp`, `ring`).
* Integrability: `integrable_withDensity_iff_integrable_smul'` (or `integrable_withDensity_iff`) reduces to the
  integrability of `x^k e^{-bx}` on `Ioi 0` (`GammaIntegral` convergence: `Real.GammaIntegral_convergent`
  after `x ↦ b x` scaling, or `integrableOn_rpow_mul_exp_neg_mul_rpow`/`integrableOn_rpow_mul_exp_neg_mul_sq`
  family; alternatively derive from the finiteness of the computed lintegral).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Real Set GwQ1

private lemma mxchi_meas (k : ℕ) : Measurable (fun x => ENNReal.ofReal (chiDens k x)) := by
  unfold chiDens densF
  refine ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  fun_prop

private lemma mxchi_gamma (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-b * x)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-b * x) = (k.factorial : ℝ) / b ^ (k + 1) := by
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := b)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hb
  have hv := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) (b := b)
    one_pos (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hb
  simp only [Real.rpow_one, Real.rpow_natCast, div_one] at hI hv
  refine ⟨hI, ?_⟩
  rw [hv]
  have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [neg_add' , show -(k:ℝ) - 1 = -((k:ℝ) + 1) by ring, this, Real.rpow_neg hb.le,
    Real.rpow_natCast]
  have h2 : Real.Gamma ((k : ℝ) + 1) = k.factorial := Real.Gamma_nat_eq_factorial k
  rw [this] at h2
  rw [h2]; ring

private lemma mxchi_eq (k : ℕ) {θ : ℝ} (hθ : θ < 1 / 2) (x : ℝ) :
    chiDens k x * Real.exp (θ * x) =
      (Ioi (0 : ℝ)).indicator (fun x => x ^ k * Real.exp (-(1 / 2 - θ) * x)
        / (2 ^ (k + 1) * (k.factorial : ℝ))) x := by
  by_cases hx : 0 < x
  · simp only [chiDens, hx, ite_true, indicator_of_mem (mem_Ioi.mpr hx), densF]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [show -(x / 2) = -(1/2) * x by ring, div_pow, pow_succ]
    have : Real.exp (-(1 / 2 - θ) * x) = Real.exp (-(1/2) * x) * Real.exp (θ * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    field_simp
  · simp [chiDens, hx, indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]

theorem mx_integrable_exp_chi2 (k : ℕ) {θ : ℝ} (hθ : θ < 1 / 2) :
    Integrable (fun x => Real.exp (θ * x)) (GwQ1.chi2 k) := by
  have hb : 0 < 1 / 2 - θ := by linarith
  rw [chi2, integrable_withDensity_iff_integrable_smul' (mxchi_meas k)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x => (ENNReal.ofReal (chiDens k x)).toReal • Real.exp (θ * x)) =
      (Ioi (0 : ℝ)).indicator (fun x => x ^ k * Real.exp (-(1 / 2 - θ) * x)
        / (2 ^ (k + 1) * (k.factorial : ℝ))) := by
    funext x
    rw [← mxchi_eq k hθ x, smul_eq_mul, ENNReal.toReal_ofReal]
    unfold chiDens
    split_ifs with h
    · exact densF_nonneg k h.le
    · exact le_rfl
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact ((mxchi_gamma k hb).1).div_const _

/-- **MGF of `chi2 k`.** -/
theorem mx_integral_exp_chi2 (k : ℕ) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫ x, Real.exp (θ * x) ∂(GwQ1.chi2 k) = ((1 - 2 * θ) ^ (k + 1))⁻¹ := by
  have hb : 0 < 1 / 2 - θ := by linarith
  rw [chi2, integral_withDensity_eq_integral_toReal_smul (mxchi_meas k)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x => (ENNReal.ofReal (chiDens k x)).toReal • Real.exp (θ * x)) =
      (Ioi (0 : ℝ)).indicator (fun x => x ^ k * Real.exp (-(1 / 2 - θ) * x)
        / (2 ^ (k + 1) * (k.factorial : ℝ))) := by
    funext x
    rw [← mxchi_eq k hθ x, smul_eq_mul, ENNReal.toReal_ofReal]
    unfold chiDens
    split_ifs with h
    · exact densF_nonneg k h.le
    · exact le_rfl
  rw [this, integral_indicator measurableSet_Ioi, integral_div, (mxchi_gamma k hb).2]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (1 - 2 * θ) = 2 * (1 / 2 - θ) := by ring
  rw [h1, mul_pow]
  field_simp

end GwPaper.Mx
