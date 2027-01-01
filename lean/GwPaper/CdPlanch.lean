-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdNorm

/-!
# CdPlanch: Parseval upper bound `∫_ℝ ‖cdG(a,b,c)‖² da ≤ π` (package; the U6 overlap-integral notes, Lemma C2)

Mathematics: for fixed `(b,c)`, `a ↦ cdG(a,b,c)` is `½ ∫_{-1}^{1} e^{ias} h(s) ds` with `|h| = 1`
(`h(s) = e^{i(bs²+cs³)}`), and Plancherel gives exactly `2π ∫|½ h|² = π`. Only `≤` is needed; a Fejér proof avoids
Plancherel and limits of non-absolutely-convergent integrals:
1. For `A > 0` let `w_A(a) = (1 - |a|/A)_+`. By Fubini (everything bounded, compact support):
   `∫ w_A(a) |G(a)|² da = ¼ ∫∫_{[-1,1]²} h(s) conj(h(t)) F_A(s - t) ds dt` with the Fejér kernel
   `F_A(u) = ∫ w_A(a) e^{iau} da = 2(1 - cos(Au))/(A u²) ≥ 0` (`F_A(0) = A`).
2. `|…| ≤ ¼ ∫_s ∫_t F_A(s-t) dt ds ≤ ¼ · 2 · ∫_ℝ F_A = ¼ · 2 · 2π = π`, using `∫_ℝ 2(1-cos(Au))/(Au²) du = 2π`
   (substitute `x = Au`; `∫ (1 - cos x)/x² = π`; if Mathlib lacks it, derive it from the Dirichlet integral
   `∫_0^∞ sin x / x = π/2` (Mathlib: `integral_sin_div_...`; search `Real.integral_sinc` / `sinc`) by one integration by
   parts, or prove `∫ F_A = 2π` directly as the value at `a = 0` of the inverse transform of the triangle — any route).
3. Monotone convergence `A → ∞` (`lintegral_iSup` with `w_A ↑ 1` along `A = n`) gives `∫ |G|² ≤ π`.
Fallback if step 2's constant is too costly: any constant `C` with `∫_ℝ F_A ≤ 2C` gives `∫|G|² ≤ C`; the statement here
needs `C = π` only for `CdMu1` (the paper's `mu1B` has no slack), so the exact value is required.

Proof actually used (exact equality, no limits): Parseval on the circle of period 2 (`hasSum_sq_fourierCoeffOn` on
`(-1, 1]`) applied to `h_x(s) = e^{i(xs + bs² + cs³)}` gives `Σ_n |cdG(x - πn, b, c)|² = ½ ∫_{-1}^{1} |h_x|² = 1`
for every `x`; tiling `ℝ = ⋃_n [nπ, (n+1)π)` and `lintegral_tsum` give `∫_ℝ |cdG|² = ∫_0^π 1 = π`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The modulated phase function on `[-1, 1]`. -/
private def cdPlH (x b c : ℝ) (s : ℝ) : ℂ := Complex.exp (Complex.I * ((x * s + b * s ^ 2 + c * s ^ 3 : ℝ) : ℂ))

lemma cdPlH_cont (x b c : ℝ) : Continuous (cdPlH x b c) := by
  unfold cdPlH; fun_prop

lemma cdPlH_norm (x b c s : ℝ) : ‖cdPlH x b c s‖ = 1 := by
  unfold cdPlH; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma cdPl_coeff (x b c : ℝ) (n : ℤ) :
    fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num) (cdPlH x b c) n = cdG ![x - π * n, b, c] := by
  have hT : Fact (0 < (1 : ℝ) - -1) := ⟨by norm_num⟩
  rw [fourierCoeffOn_eq_integral]
  unfold cdG cdPhi
  rw [Complex.real_smul]
  congr 1
  · push_cast; norm_num
  · apply intervalIntegral.integral_congr
    intro s _
    simp only [fourier_coe_apply, smul_eq_mul, cdPlH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma cdPl_hasSum (x b c : ℝ) :
    HasSum (fun n : ℤ => ‖cdG ![x - π * n, b, c]‖ ^ 2) 1 := by
  have hL2 : MemLp (cdPlH x b c) 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    refine MemLp.of_bound (cdPlH_cont x b c).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun s => (cdPlH_norm x b c s).le
  have h := hasSum_sq_fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num) hL2
  simp only [cdPl_coeff, cdPlH_norm, one_pow, intervalIntegral.integral_const, smul_eq_mul] at h
  convert h using 1
  norm_num

lemma cdPl_tsum_enn (x b c : ℝ) :
    ∑' n : ℤ, (‖cdG ![x + n • π, b, c]‖₊ : ℝ≥0∞) ^ 2 = 1 := by
  have h := cdPl_hasSum x b c
  have h' : HasSum (fun n : ℤ => ‖cdG ![x + n • π, b, c]‖ ^ 2) 1 := by
    have := (Equiv.neg ℤ).hasSum_iff.mpr h
    convert this using 2 with n
    simp [zsmul_eq_mul, sub_eq_add_neg, mul_comm]
  have he := ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h'.summable
  rw [h'.tsum_eq, ENNReal.ofReal_one] at he
  rw [he]
  congr 1 with n
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

theorem cd_parseval_le (b c : ℝ) :
    ∫⁻ a : ℝ, (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal π := by
  set F : ℝ → ℝ≥0∞ := fun a => (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2 with hF
  have hFm : Measurable F := by
    have hc : Continuous fun a : ℝ => (![a, b, c] : Θ) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    have : Continuous fun a : ℝ => (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_nnNorm.comp (cd_continuous_G.comp hc))
    exact this.measurable.pow_const 2
  have hU := iUnion_Ico_zsmul (show (0 : ℝ) < π from pi_pos)
  have hD := pairwise_disjoint_Ico_add_zsmul (0 : ℝ) π
  simp only [zero_add] at hD
  have h1 : ∫⁻ a, F a = ∑' n : ℤ, ∫⁻ a in Ico (n • π) ((n + 1) • π), F a := by
    rw [← lintegral_iUnion (fun n => measurableSet_Ico) hD, hU, Measure.restrict_univ]
  have h2 : ∀ n : ℤ, ∫⁻ a in Ico (n • π) ((n + 1) • π), F a =
      ∫⁻ x in Ico (0 : ℝ) π, F (x + n • π) := by
    intro n
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (n • π)
    rw [← hmp.setLIntegral_comp_preimage measurableSet_Ico hFm, preimage_add_const_Ico]
    rw [sub_self]
    congr 1
    rw [add_smul, one_smul, add_sub_cancel_left]
  have h3 : ∫⁻ x in Ico (0 : ℝ) π, ∑' n : ℤ, F (x + n • π) =
      ∑' n : ℤ, ∫⁻ x in Ico (0 : ℝ) π, F (x + n • π) :=
    lintegral_tsum fun n => (hFm.comp (measurable_add_const _)).aemeasurable
  rw [h1]
  simp_rw [h2]
  rw [← h3]
  simp only [hF, cdPl_tsum_enn, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ico, sub_zero, one_mul, le_refl]

end GwPaper.Cr
