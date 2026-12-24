-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Erlang

/-!
# MxChi4Moments — mean, second moment, support and distribution function of χ²₄

**Statements** (for `GwQ1.chi2 1`, density `x e^{-x/2}/4` on `x > 0`): `x ≥ 0` a.e.; `x` and `x²` integrable;
`E x = 4`; `E x² = 24`; `P(x ≤ a) = 1 - e^{-a/2}(1 + a/2)` and `P(x > b) = e^{-b/2}(1 + b/2)` for `a, b ≥ 0`.

**Proof plan.**
* Tail: `GwQ1.chi2_Ioi 1 hb : chi2 1 (Ioi b) = ofReal (chiSf 1 b)`; `chiSf 1 b = exp(-(b/2)) * (1 + b/2)`
  (`GwQ1.chiSf`, `GwQ1.tailPoly`, `Finset.sum_range_succ`, `Nat.factorial`, `norm_num`; note `-(b/2) = -b/2`).
  `measureReal_def`, `ENNReal.toReal_ofReal`. Distribution function: `Iic a = (Ioi a)ᶜ`
  (`Set.compl_Ioi`), `prob_compl_eq_one_sub`/`measureReal_compl` (chi2 1 is a probability measure: it is
  `ncx2 0` by `GwQ4`, or prove `chi2 1 univ = 1` from the tail at `b = 0` plus `chi2 1 (Iic 0) = 0`).
* Support: `chi2 1 (Iio 0) = 0` (`withDensity_apply`, the density vanishes on `x ≤ 0`, `setLIntegral_congr_fun`,
  `lintegral_zero`), then `ae_iff`.
* Moments: as in `MxChi2Mgf`: `integral_withDensity_eq_integral_toReal_smul`, restriction to `Ioi 0`, and
  `integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 1/2)` (`Γ(3) = 2`) gives
  `∫ x · x e^{-x/2}/4 = (1/4) · 2 · 2^3 = 4`; `a := 4` (`Γ(4) = 6`) gives `(1/4) · 6 · 2^4 = 24`
  (`Real.Gamma_nat_eq_factorial`, `Real.rpow_natCast`). Integrability: `integrable_withDensity_iff` + the
  Gamma-integrand integrability (`Real.GammaIntegral_convergent` after scaling, or
  `integrableOn_rpow_mul_exp_neg_mul_rpow`).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Real Set GwQ1

private lemma mxc4_meas : Measurable (fun x => ENNReal.ofReal (chiDens 1 x)) := by
  unfold chiDens densF
  refine ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  fun_prop

private lemma mxc4_gamma (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-(1 / 2) * x)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-(1 / 2) * x) = (k.factorial : ℝ) / (1 / 2) ^ (k + 1) := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hI := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 1 / 2)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) one_pos hb
  have hv := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k : ℝ)) (b := 1 / 2)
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

private lemma mxc4_eq (m : ℕ) (x : ℝ) :
    (ENNReal.ofReal (chiDens 1 x)).toReal • x ^ m =
      (Ioi (0 : ℝ)).indicator (fun x => x ^ (m + 1) * Real.exp (-(1 / 2) * x) / 4) x := by
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx), ENNReal.toReal_ofReal (by
      simp only [chiDens, hx, ite_true]; exact densF_nonneg 1 hx.le)]
    simp only [chiDens, hx, ite_true, densF, smul_eq_mul]
    rw [show -(x / 2) = -(1/2) * x by ring]
    simp [Nat.factorial]
    ring
  · simp [chiDens, hx]

private lemma mxc4_int (m : ℕ) :
    Integrable (fun x : ℝ => x ^ m) (chi2 1) ∧
    ∫ x, x ^ m ∂(chi2 1) = (((m + 1).factorial : ℝ) / (1 / 2) ^ (m + 2)) / 4 := by
  have hfun : (fun x : ℝ => (ENNReal.ofReal (chiDens 1 x)).toReal • x ^ m) =
      (Ioi (0 : ℝ)).indicator (fun x => x ^ (m + 1) * Real.exp (-(1 / 2) * x) / 4) :=
    funext (mxc4_eq m)
  have hg := mxc4_gamma (m + 1)
  constructor
  · rw [chi2, integrable_withDensity_iff_integrable_smul' mxc4_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hfun,
      integrable_indicator_iff measurableSet_Ioi]
    exact hg.1.div_const _
  · rw [chi2, integral_withDensity_eq_integral_toReal_smul mxc4_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hfun,
      integral_indicator measurableSet_Ioi, integral_div, hg.2]

theorem mx_chi4_nonneg : ∀ᵐ x ∂(GwQ1.chi2 1), 0 ≤ x := by
  rw [ae_iff]
  have h : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [h, chi2, withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iio (fun x hx => by
    have : ¬ 0 < x := not_lt.mpr (le_of_lt hx)
    simp [chiDens, this])]
  simp

theorem mx_chi4_integrable : Integrable (fun x : ℝ => x) (GwQ1.chi2 1) := by
  simpa using (mxc4_int 1).1

theorem mx_chi4_integrable_sq : Integrable (fun x : ℝ => x ^ 2) (GwQ1.chi2 1) := by
  exact (mxc4_int 2).1

theorem mx_chi4_mean : ∫ x, x ∂(GwQ1.chi2 1) = 4 := by
  have h := (mxc4_int 1).2
  simp only [pow_one] at h
  rw [h]; norm_num [Nat.factorial]

theorem mx_chi4_second : ∫ x, x ^ 2 ∂(GwQ1.chi2 1) = 24 := by
  rw [(mxc4_int 2).2]; norm_num [Nat.factorial]

theorem mx_chi4_tail {b : ℝ} (hb : 0 ≤ b) :
    (GwQ1.chi2 1).real (Ioi b) = Real.exp (-b / 2) * (1 + b / 2) := by
  rw [measureReal_def, chi2_Ioi 1 hb, ENNReal.toReal_ofReal (chiSf_nonneg 1 hb)]
  simp only [chiSf, tailPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  rw [show -(b / 2) = -b / 2 by ring]
  norm_num

theorem mx_chi4_cdf {a : ℝ} (ha : 0 ≤ a) :
    (GwQ1.chi2 1).real (Iic a) = 1 - Real.exp (-a / 2) * (1 + a / 2) := by
  rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, mx_chi4_tail ha]

end GwPaper.Mx
