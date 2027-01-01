-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: amplitude under a zero-mean phase error (R5 Lemma S4, AZF Lemma Z2)

Sub-part Tg (group Ct), package `TgPhaseAmp`. Shared definitions: `TgDefs.lean`.
Source: the R9 FDMT / coherent-block notes, Lemma Z2 ("By R5 Lemma S4, |A_zoom| >= max(0, a_base - sqrt(1 - a_base^2) sigma_b - sigma_b^2/2)").

## Statement
For a probability law `ν`, real measurable `φ, ε` with `∫ e^{iφ} dν = a ≥ 0` (real), `∫ ε dν = 0`, `∫ ε² dν ≤ σ²`:
`a - √(1 - a²) σ - σ²/2 ≤ ‖∫ e^{i(φ + ε)} dν‖`.

## Proof plan
1. `e^{iε} = 1 + iε + ρ`, `‖ρ‖ ≤ ε²/2` (Mathlib `Complex.norm_exp_I_mul_ofReal_sub_one_sub_I_mul_le`-type
   bound; otherwise from `Complex.exp_bound` / `Real.cos_bound`-free route: `‖e^{it} - 1 - it‖ ≤ t²/2` by the
   integral form `e^{it} - 1 - it = -∫₀ᵗ (t-s) e^{is} ds`).
2. `∫ e^{iφ}(1 + iε) = a + i ∫ (e^{iφ} - a) ε` (use `∫ ε = 0`; `integral_sub`, `integral_mul_left`).
3. `‖∫ (e^{iφ} - a) ε‖ ≤ √(∫‖e^{iφ} - a‖²) √(∫ε²)` (Cauchy-Schwarz, `integral_mul_le_Lp_mul_Lq_of_nonneg`) and
   `∫‖e^{iφ} - a‖² = 1 - 2a Re∫e^{iφ} + a² = 1 - a²` (`Complex.sq_norm`, `Complex.normSq_apply`, linearity).
4. `‖a + c + ∫ e^{iφ}ρ‖ ≥ a - ‖c‖ - ∫ ε²/2` (`norm_add_le`, `norm_sub_norm_le`, `norm_integral_le_integral_norm`).
Integrability: `ε ∈ L²(ν)` on a probability space gives `ε ∈ L¹` (`Integrable.of_sq`-type: `MemLp.integrable` with
`memLp_two_iff_integrable_sq`); bounded measurable `e^{iφ}`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

private theorem tgpa_rho_nonneg (t : ℝ) (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  have key : ∀ ⦃x : ℝ⦄, x ∈ Icc 0 t →
      ‖(fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)) x‖
        ≤ (fun s : ℝ => s ^ 2 / 2) x :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
    (f' := fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)) - Complex.I)
    (B := fun s : ℝ => s ^ 2 / 2) (B' := fun s : ℝ => s) (a := 0) (b := t)
    ?_ ?_ ?_ ?_ ?_
  · exact key ⟨ht, le_rfl⟩
  · exact (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)).continuousOn
  · intro x _
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ)) - Complex.I) x := by
      have h0 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
      have h2 := h0.cexp
      have h3 := (h2.sub_const 1).sub h0
      convert h3 using 1
      ring
    exact h1.hasDerivWithinAt
  · simp
  · intro x
    have := (hasDerivAt_pow 2 x).div_const 2
    simpa using this
  · intro x hx
    have : ‖Complex.I * Complex.exp (Complex.I * (x : ℂ)) - Complex.I‖
        = ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := by
      rw [← mul_sub_one, norm_mul, Complex.norm_I, one_mul]
    rw [this]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_of_eq (abs_of_nonneg (by linarith [hx.1])))

private theorem tgpa_rho (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  rcases le_total 0 t with ht | ht
  · exact tgpa_rho_nonneg t ht
  · have h := tgpa_rho_nonneg (-t) (by linarith)
    have e : Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 - Complex.I * ((-t : ℝ) : ℂ)
        = (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)) := by
      simp [map_sub, ← Complex.exp_conj, Complex.conj_ofReal]
    rw [e, Complex.norm_conj] at h
    simpa using h

private theorem tgpa_cs (ν : Measure ℝ) [IsProbabilityMeasure ν] (X Y : ℝ → ℝ)
    (hX0 : ∀ u, 0 ≤ X u) (hY0 : ∀ u, 0 ≤ Y u) (hXm : Measurable X) (hYm : Measurable Y)
    (hX2 : Integrable (fun u => X u ^ 2) ν) (hY2 : Integrable (fun u => Y u ^ 2) ν) :
    ∫ u, X u * Y u ∂ν ≤ Real.sqrt (∫ u, X u ^ 2 ∂ν) * Real.sqrt (∫ u, Y u ^ 2 ∂ν) := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hXL : MemLp X (ENNReal.ofReal 2) ν := by
    have : ENNReal.ofReal 2 = 2 := by simp
    rw [this]; exact (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hX2
  have hYL : MemLp Y (ENNReal.ofReal 2) ν := by
    have : ENNReal.ofReal 2 = 2 := by simp
    rw [this]; exact (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 hY2
  have := integral_mul_le_Lp_mul_Lq_of_nonneg hp (Filter.Eventually.of_forall hX0)
    (Filter.Eventually.of_forall hY0) hXL hYL
  simp only [Real.rpow_two] at this
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  convert this using 3

theorem tg_phase_amp (ν : Measure ℝ) [IsProbabilityMeasure ν] (φ ε : ℝ → ℝ) (hφ : Measurable φ) (hε : Measurable ε)
    (hεi : Integrable (fun u => ε u ^ 2) ν) (a σ : ℝ) (ha0 : 0 ≤ a)
    (ha : ∫ u, Complex.exp (Complex.I * (φ u : ℂ)) ∂ν = (a : ℂ))
    (hmean : ∫ u, ε u ∂ν = 0) (hσ0 : 0 ≤ σ) (hσ : ∫ u, ε u ^ 2 ∂ν ≤ σ ^ 2) :
    a - Real.sqrt (1 - a ^ 2) * σ - σ ^ 2 / 2 ≤ ‖∫ u, Complex.exp (Complex.I * ((φ u + ε u : ℝ) : ℂ)) ∂ν‖ := by
  set f : ℝ → ℂ := fun u => Complex.exp (Complex.I * (φ u : ℂ)) with hf
  set ρ : ℝ → ℂ := fun u => Complex.exp (Complex.I * (ε u : ℂ)) - 1 - Complex.I * (ε u : ℂ) with hρ
  have hfm : Measurable f := by simp only [hf]; fun_prop
  have hρm : Measurable ρ := by simp only [hρ]; fun_prop
  have hεm' : Measurable fun u => (ε u : ℂ) := by fun_prop
  have hfn : ∀ u, ‖f u‖ = 1 := fun u => by simp only [hf]; exact Complex.norm_exp_I_mul_ofReal _
  have hfi : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => (hfn u).le)
  have hεabs : Integrable (fun u => ε u) ν := by
    refine (hεi.add (integrable_const (1 : ℝ))).mono' hε.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_abs (ε u), abs_nonneg (ε u), sq_nonneg (|ε u| - 1)]
  have hεc : Integrable (fun u => (ε u : ℂ)) ν := hεabs.ofReal
  have hfε : Integrable (fun u => (f u - a) * (ε u : ℂ)) ν := by
    refine (hεabs.norm.const_mul (1 + a)).mono'
      ((hfm.sub measurable_const).mul hεm').aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have h1 : ‖f u - (a : ℂ)‖ ≤ 1 + a :=
      (norm_sub_le _ _).trans (by rw [hfn, Complex.norm_real, Real.norm_of_nonneg ha0])
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul h1 le_rfl (norm_nonneg _) (by linarith)
  have hfρ : Integrable (fun u => f u * ρ u) ν := by
    refine (hεi.div_const 2).mono' (hfm.mul hρm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul, hfn, one_mul]
    exact tgpa_rho (ε u)
  have hpt : ∀ u, Complex.exp (Complex.I * ((φ u + ε u : ℝ) : ℂ))
      = f u + (Complex.I * ((f u - a) * (ε u : ℂ)) + (Complex.I * a * (ε u : ℂ) + f u * ρ u)) := by
    intro u
    simp only [hf, hρ]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  have hfun : (fun u => Complex.exp (Complex.I * ((φ u + ε u : ℝ) : ℂ)))
      = fun u => f u + (Complex.I * ((f u - a) * (ε u : ℂ)) + (Complex.I * a * (ε u : ℂ) + f u * ρ u)) :=
    funext hpt
  set C : ℂ := ∫ u, (f u - a) * (ε u : ℂ) ∂ν with hC
  set R : ℂ := ∫ u, f u * ρ u ∂ν with hR
  have hA : Integrable (fun u => Complex.I * ((f u - a) * (ε u : ℂ))) ν := hfε.const_mul Complex.I
  have hB : Integrable (fun u => Complex.I * a * (ε u : ℂ)) ν := hεc.const_mul (Complex.I * a)
  have hD : Integrable (fun u => Complex.I * a * (ε u : ℂ) + f u * ρ u) ν := hB.add hfρ
  have hE : Integrable (fun u => Complex.I * ((f u - a) * (ε u : ℂ)) +
      (Complex.I * a * (ε u : ℂ) + f u * ρ u)) ν := hA.add hD
  have hint : ∫ u, Complex.exp (Complex.I * ((φ u + ε u : ℝ) : ℂ)) ∂ν = a + Complex.I * C + R := by
    rw [hfun, integral_add hfi hE, integral_add hA hD, integral_add hB hfρ,
      integral_const_mul, integral_const_mul]
    have h0 : ∫ u, (ε u : ℂ) ∂ν = 0 := by
      rw [integral_complex_ofReal, hmean]; simp
    rw [ha, h0]
    simp [hC, hR]
    ring
  -- bounds
  have hR_le : ‖R‖ ≤ σ ^ 2 / 2 := by
    have h1 : ‖R‖ ≤ ∫ u, ‖f u * ρ u‖ ∂ν := norm_integral_le_integral_norm _
    have h2 : ∫ u, ‖f u * ρ u‖ ∂ν ≤ ∫ u, ε u ^ 2 / 2 ∂ν :=
      integral_mono hfρ.norm (hεi.div_const 2) fun u => by
        simp only [norm_mul, hfn, one_mul]; exact tgpa_rho (ε u)
    have h3 : ∫ u, ε u ^ 2 / 2 ∂ν = (∫ u, ε u ^ 2 ∂ν) / 2 := integral_div _ _
    linarith
  -- Cauchy-Schwarz
  have hsq : ∀ u, ‖f u - (a : ℂ)‖ ^ 2 = 1 - 2 * a * (f u).re + a ^ 2 := by
    intro u
    have h := hfn u
    rw [Complex.sq_norm, Complex.normSq_apply] at *
    have h' : (f u).re * (f u).re + (f u).im * (f u).im = 1 := by
      have := congrArg (· ^ 2) h
      simpa [Complex.sq_norm, Complex.normSq_apply] using this
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    nlinarith
  have hre : ∫ u, (f u).re ∂ν = a := by
    have := integral_re hfi
    rw [ha] at this
    simpa using this
  have hXi : Integrable (fun u => ‖f u - (a : ℂ)‖ ^ 2) ν := by
    have : (fun u => ‖f u - (a : ℂ)‖ ^ 2) = fun u => 1 - 2 * a * (f u).re + a ^ 2 := funext hsq
    rw [this]
    exact ((integrable_const _).sub (hfi.re.const_mul _)).add (integrable_const _)
  have hXint : ∫ u, ‖f u - (a : ℂ)‖ ^ 2 ∂ν = 1 - a ^ 2 := by
    have : (fun u => ‖f u - (a : ℂ)‖ ^ 2) = fun u => 1 - 2 * a * (f u).re + a ^ 2 := funext hsq
    have hg : Integrable (fun u => 2 * a * (f u).re) ν := hfi.re.const_mul _
    have hh : Integrable (fun u => 1 - 2 * a * (f u).re) ν := (integrable_const _).sub hg
    rw [this, integral_add hh (integrable_const _), integral_sub (integrable_const _) hg,
      integral_const_mul, hre]
    simp
    ring
  have hcs := tgpa_cs ν (fun u => ‖f u - (a : ℂ)‖) (fun u => |ε u|) (fun u => norm_nonneg _)
    (fun u => abs_nonneg _) ((hfm.sub measurable_const).norm) hε.abs hXi
    (by simpa [sq_abs] using hεi)
  simp only [sq_abs] at hcs
  rw [hXint] at hcs
  have hC_le : ‖C‖ ≤ Real.sqrt (1 - a ^ 2) * σ := by
    have h1 : ‖C‖ ≤ ∫ u, ‖(f u - a) * (ε u : ℂ)‖ ∂ν := norm_integral_le_integral_norm _
    have h2 : ∫ u, ‖(f u - a) * (ε u : ℂ)‖ ∂ν = ∫ u, ‖f u - (a : ℂ)‖ * |ε u| ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : Real.sqrt (∫ u, ε u ^ 2 ∂ν) ≤ σ := Real.sqrt_le_iff.2 ⟨hσ0, hσ⟩
    calc ‖C‖ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  rw [hint]
  have h4 : (a : ℝ) ≤ ‖(a : ℂ) + Complex.I * C + R‖ + ‖C‖ + ‖R‖ := by
    have e : ((a : ℂ)) = ((a : ℂ) + Complex.I * C + R - Complex.I * C) - R := by ring
    have h5 := norm_sub_le (((a : ℂ) + Complex.I * C + R) - Complex.I * C) R
    have h6 := norm_sub_le ((a : ℂ) + Complex.I * C + R) (Complex.I * C)
    rw [norm_mul, Complex.norm_I, one_mul] at h6
    have h7 : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
    have h8 : ‖(a : ℂ)‖ = ‖((a : ℂ) + Complex.I * C + R - Complex.I * C) - R‖ := congrArg norm e
    linarith
  linarith

end GwPaper.Ct
