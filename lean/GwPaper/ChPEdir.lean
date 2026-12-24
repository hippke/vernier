-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChEMG
import GwPaper.ChIntHad
import GwPaper.ChGaussMom
import GwPaper.ChGaussUniq
import GwQ4.Gauss

/-!
# Ch: the tail probability `P(a_i + R_i/ȳ > ȳ)` by q-cells (U7 Lemma T3(iii))

## Proof plan
1. Law: with `t = chCaq i i = Cov(a_i, q_i)` (`Var q_i = 1`), `a' = a_i - t q_i` has variance `chCa i i - t² = chSp i ²`
   and is uncorrelated with `q_i`, hence independent (both are linear forms of `ξ'(0, ·)`:
   `HasGaussianLaw.indepFun_of_covariance_eq_zero`, or rotate the coordinates so that `q_i` is one of them).
   `X = (c_i² + d_i²)/ȳ` (components 2, 3: independent of `(a', q_i)`) is `Exp(ȳ/2)` (`c_i, d_i` iid `N(0,1)` by
   `ch_rot_orth`; `χ²₂/ȳ`, 2-D polar coordinates or the `χ²₂ = Exp(1/2)` law).
2. The event is `{c(q_i) < a' + X}` with `c(q) = ȳ - t q - q²/ȳ`. Conditioning on `q_i` (Fubini on the product law):
   `P = ∫ φ(q) · P(c(q) < a' + X) dq = ∫ φ(q) chEmg(c(q), chSp i, ȳ/2) dq` (`ch_emg_eq`).
3. Split `ℝ = (-∞, -8) ∪ ⋃_{k<160} [q_k, q_k + 1/10) ∪ [8, ∞)`: the outer parts contribute `≤ 2 Φ̄(8)` (`chEmg ≤ 1`);
   on a cell, `c` is concave so `c(q) ≥ min(c(q_k), c(q_{k+1}))`, and `chEmg` is antitone (`ch_emg_anti`) and `≤ 1`,
   giving the cell term `(Φ̄(q_k) - Φ̄(q_{k+1})) · min 1 (chEmg(cmin, …))` of `chPeCell`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-! ## EMG helpers (local copies of the ChEMG proof steps) -/

private theorem chpd_e_phi_shift (s μ c z : ℝ) :
    chPhi z * Real.exp (-(μ * (c - s * z))) =
      Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * chPhi (z - μ * s) := by
  simp only [chPhi, gaussianPDFReal, NNReal.coe_one, mul_one]
  have : Real.exp (-(μ * (c - s * z))) * Real.exp (-(z - 0) ^ 2 / 2) =
      Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * Real.exp (-(z - μ * s - 0) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = (√(2 * π))⁻¹ * (Real.exp (-(μ * (c - s * z))) * Real.exp (-(z - 0) ^ 2 / 2)) := by ring
    _ = _ := by rw [this]; ring

private theorem chpd_e_N_Iic (b : ℝ) :
    gaussianReal 0 1 (Iic b) = ENNReal.ofReal (1 - chPhibar b) := by
  haveI : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have : (gaussianReal 0 1).real (Iic b) = 1 - chPhibar b := by
    rw [chPhibar, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; ring
  rw [← this, ofReal_measureReal]

private theorem chpd_e_N_Ioi (b : ℝ) :
    gaussianReal 0 1 (Ioi b) = ENNReal.ofReal (chPhibar b) := by
  rw [chPhibar, ofReal_measureReal]

private theorem chpd_e_one_sub_nonneg (z : ℝ) : 0 ≤ 1 - chPhibar z := by
  have : chPhibar z ≤ 1 := measureReal_le_one
  linarith

private theorem chpd_e_core {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (c : ℝ) :
    ∫⁻ z, ENNReal.ofReal (min 1 (Real.exp (-(μ * (c - s * z))))) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (chEmg c s μ) := by
  set b := c / s with hb
  have hpt : ∀ z, min 1 (Real.exp (-(μ * (c - s * z)))) =
      (Ioi b).indicator (fun _ => (1:ℝ)) z + (Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z := by
    intro z
    by_cases hz : z ≤ b
    · have : s * z ≤ c := by rw [hb, le_div_iff₀ hs] at hz; linarith
      have he : Real.exp (-(μ * (c - s * z))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr this)]
      simp [hz, min_eq_right he]
    · push Not at hz
      have : c < s * z := by rw [hb, div_lt_iff₀ hs] at hz; linarith
      have he : 1 ≤ Real.exp (-(μ * (c - s * z))) := by
        rw [Real.one_le_exp_iff]; nlinarith [mul_pos hμ (sub_pos.mpr this)]
      simp [not_le.mpr hz, hz, min_eq_left he]
  have hnn1 : ∀ z, 0 ≤ (Ioi b).indicator (fun _ => (1:ℝ)) z := fun z => by
    by_cases h : z ∈ Ioi b <;> simp [h]
  have hnn2 : ∀ z, 0 ≤ (Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z := fun z =>
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  simp_rw [hpt, fun z => ENNReal.ofReal_add (hnn1 z) (hnn2 z)]
  have m1 : Measurable fun z => ENNReal.ofReal ((Ioi b).indicator (fun _ => (1:ℝ)) z) :=
    ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Ioi)
  rw [lintegral_add_left m1]
  have p1 : ∫⁻ z, ENNReal.ofReal ((Ioi b).indicator (fun _ => (1:ℝ)) z) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (chPhibar b) := by
    rw [← chpd_e_N_Ioi, ← lintegral_indicator_one measurableSet_Ioi]
    congr 1; ext z
    by_cases h : z ∈ Ioi b <;> simp [h]
  have p2 : ∫⁻ z, ENNReal.ofReal ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z)
      ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2)) *
        ENNReal.ofReal (1 - chPhibar (b - μ * s)) := by
    have hN : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    have hmeas : Measurable fun z => ENNReal.ofReal
        ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z) :=
      ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun z => Real.exp (-(μ * (c - s * z)))).indicator measurableSet_Iic)
    rw [hN, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas]
    have h3 : ∀ z, (gaussianPDF 0 1 * fun z => ENNReal.ofReal
        ((Iic b).indicator (fun z => Real.exp (-(μ * (c - s * z)))) z)) z =
        ENNReal.ofReal (Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2)) *
          (Iic (b - μ * s)).indicator (fun z => ENNReal.ofReal (chPhi z)) (z - μ * s) := by
      intro z
      have hiff : z ∈ Iic b ↔ z - μ * s ∈ Iic (b - μ * s) := by
        simp [Set.mem_Iic]
      by_cases h : z ∈ Iic b
      · rw [Pi.mul_apply, indicator_of_mem h, indicator_of_mem (hiff.mp h), gaussianPDF,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        exact chpd_e_phi_shift s μ c z
      · rw [Pi.mul_apply, indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.mpr h'))]
        simp
    simp_rw [h3]
    rw [lintegral_const_mul _ (by
        exact ENNReal.measurable_ofReal.comp (by unfold chPhi; fun_prop) |>.indicator measurableSet_Iic |>.comp (measurable_id.sub_const _))]
    rw [lintegral_sub_right_eq_self (fun z => (Iic (b - μ * s)).indicator (fun z => ENNReal.ofReal (chPhi z)) z) (μ * s)]
    congr 1
    rw [← chpd_e_N_Iic, hN, withDensity_apply _ measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    rfl
  rw [p1, p2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add]
  · simp [chEmg, hb]
  · exact measureReal_nonneg
  · exact mul_nonneg (Real.exp_pos _).le (by
      exact chpd_e_one_sub_nonneg _)



/-! ## The law of `χ²₂`: `P(w₀² + w₁² > r) = min 1 e^{-r/2}` -/

private lemma chpd_gFac_sq (t : ℝ) : GwQ1.gFac t ^ 2 = (1 - 2 * (t : ℂ) * Complex.I)⁻¹ := by
  have hs : (((√(2 * π) : ℝ) : ℂ)) ^ 2 = 2 * (π : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc : (((π : ℂ) / (1 / 2 - (t : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)) ^ 2 =
      (π : ℂ) / (1 / 2 - (t : ℂ) * Complex.I) := by
    have := Complex.cpow_ofNat_inv_pow ((π : ℂ) / (1 / 2 - (t : ℂ) * Complex.I)) 2
    rwa [← one_div] at this
  have h2 : GwQ1.gFac t ^ 2 = ((((√(2 * π) : ℝ) : ℂ)) ^ 2)⁻¹ *
      ((((π : ℂ) / (1 / 2 - (t : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)) ^ 2) := by
    unfold GwQ1.gFac; ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : 1 - 2 * (t : ℂ) * Complex.I ≠ 0 := GwQ1.w_ne_zero t
  have hv : 1 / 2 - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; apply hw; linear_combination 2 * h
  rw [h2, hs, hc]
  field_simp

private lemma chpd_law2 : (chStd (Fin 2)).map (fun x => ∑ k, x k ^ 2) = GwQ1.chi2 0 := by
  have : IsProbabilityMeasure (chStd (Fin 2)) := by unfold chStd; infer_instance
  have hmeas : Measurable fun x : Fin 2 → ℝ => ∑ k, x k ^ 2 := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [GwQ1.charFun_chi2, charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hprod : ∀ x : Fin 2 → ℝ, Complex.exp ((t : ℂ) * ((∑ k, x k ^ 2 : ℝ) : ℂ) * Complex.I) =
      ∏ k, Complex.exp ((t : ℂ) * (((x k + 0) ^ 2 : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    simp
  simp_rw [hprod]
  unfold chStd
  rw [integral_fintype_prod_eq_prod
    (fun k (y : ℝ) => Complex.exp ((t : ℂ) * (((y + 0) ^ 2 : ℝ) : ℂ) * Complex.I))]
  simp_rw [GwQ1.integral_gaussian_sq_shift]
  simp [chpd_gFac_sq]

private lemma chpd_chi2_tail (r : ℝ) :
    chStd (Fin 2) {w | r < w 0 ^ 2 + w 1 ^ 2} = ENNReal.ofReal (min 1 (Real.exp (-(r / 2)))) := by
  have hmeas : Measurable fun x : Fin 2 → ℝ => ∑ k, x k ^ 2 := by fun_prop
  have hset : {w : Fin 2 → ℝ | r < w 0 ^ 2 + w 1 ^ 2} =
      (fun x : Fin 2 → ℝ => ∑ k, x k ^ 2) ⁻¹' Ioi r := by
    ext w; simp [Fin.sum_univ_two]
  rw [hset, ← Measure.map_apply hmeas measurableSet_Ioi, chpd_law2]
  by_cases hr : 0 ≤ r
  · rw [GwQ1.chi2_Ioi 0 hr]
    have he : Real.exp (-(r / 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    rw [min_eq_right he]
    simp [GwQ1.chiSf, GwQ1.tailPoly]
  · have he : 1 ≤ Real.exp (-(r / 2)) := by rw [Real.one_le_exp_iff]; linarith
    rw [min_eq_left he, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = GwQ1.chi2 0 (Ioi 0) := by
          rw [GwQ1.chi2_Ioi 0 le_rfl, GwQ1.chiSf_zero_right]; simp
      _ ≤ _ := measure_mono (Ioi_subset_Ioi (by linarith))

/-! ## The joint law of `(q_i, a_i, c_i, d_i)` -/

/-- Linear form `Σ_a x_a ξ(p_a)` as a coefficient vector. -/
private def chpdU {κ : Type*} [Fintype κ] (p : κ → Noise') (x : κ → ℝ) : Noise' → ℝ :=
  fun m => ∑ a, if m = p a then x a else 0

private lemma chpdU_apply {κ : Type*} [Fintype κ] (p : κ → Noise') (x : κ → ℝ) (ξ : Noise' → ℝ) :
    ∑ m, chpdU p x m * ξ m = ∑ a, x a * ξ (p a) := by
  simp only [chpdU, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private lemma chpdU_dot {κ κ' : Type*} [Fintype κ] [Fintype κ'] (p : κ → Noise') (x : κ → ℝ)
    (p' : κ' → Noise') (y : κ' → ℝ) :
    ∑ m, chpdU p x m * chpdU p' y m = ∑ a, ∑ b, if p a = p' b then x a * y b else 0 := by
  have := chpdU_apply p x (chpdU p' y)
  rw [this]
  simp only [chpdU, Finset.mul_sum, mul_ite, mul_zero]

private def chpdu (i : Fin 3) : Fin 4 → Noise' → ℝ :=
  ![chpdU (fun a => ((0 : Fin 4), chI3 a)) (fun a => chRot a i),
    chpdU (fun j => ((0 : Fin 4), j)) (fun j => chAlpha i j),
    chpdU (fun a => ((3 : Fin 4), chI3 a)) (fun a => chRot a i),
    chpdU (fun a => ((2 : Fin 4), chI3 a)) (fun a => chRot a i)]

private def chpdY (i : Fin 3) (ξ : Noise' → ℝ) : Fin 4 → ℝ :=
  ![chQi i ξ, chAi i ξ, chCi i ξ, chDi i ξ]

private lemma chpdY_eq (i : Fin 3) (ξ : Noise' → ℝ) (k : Fin 4) :
    chpdY i ξ k = ∑ m, chpdu i k m * ξ m := by
  fin_cases k <;> simp [chpdY, chpdu, chpdU_apply, chQi, chAi, chCi, chDi, chQ, chXr, chCc, chDd]

private lemma chpd_rot_col (i : Fin 3) : ∑ a, chRot a i * chRot a i = 1 := by
  have h := congrFun (congrFun ch_rot_orth i) i
  simpa [Matrix.mul_apply] using h

private lemma chI3_inj : Function.Injective chI3 := by
  intro a b h; unfold chI3 at h; exact Fin.castLE_injective _ h

private lemma chpd_cov (i : Fin 3) (k l : Fin 4) :
    ∑ m, chpdu i k m * chpdu i l m =
      (![![1, chCaq i i, 0, 0], ![chCaq i i, chCa i i, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] :
        Fin 4 → Fin 4 → ℝ) k l := by
  fin_cases k <;> fin_cases l <;>
    simp [chpdu, chpdU_dot, chI3_inj.eq_iff, chpd_rot_col, chCaq, chCa]
  all_goals (first | exact Finset.sum_congr rfl fun _ _ => mul_comm _ _ | (rw [Finset.sum_comm]; simp [mul_comm]))

private lemma chpd_gl : HasGaussianLaw (fun η : Noise' → ℝ => η) (chStd Noise') := by
  have : IsProbabilityMeasure (chStd Noise') := by unfold chStd; infer_instance
  have hi : iIndepFun (fun (i : Noise') (η : Noise' → ℝ) => η i) (chStd Noise') :=
    iIndepFun_pi (μ := fun _ : Noise' => gaussianReal 0 1) (X := fun _ => (id : ℝ → ℝ))
      (fun _ => aemeasurable_id)
  refine iIndepFun.hasGaussianLaw (fun i => ?_) hi
  have : (chStd Noise').map (fun η : Noise' → ℝ => η i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Noise' => gaussianReal 0 1) i).map_eq
  exact ⟨(measurable_pi_apply i).aemeasurable, by rw [this]; infer_instance⟩

private lemma chpd_law_event (i : Fin 3) (hss : chSp i ^ 2 = chCa i i - chCaq i i ^ 2) :
    chStd Noise' {ξ' | chYb < chAi i ξ' + chRi i ξ' / chYb} =
      chStd (Fin 4) {ζ | chYb < chCaq i i * ζ 0 + chSp i * ζ 1 +
        (ζ 0 ^ 2 + ζ 2 ^ 2 + ζ 3 ^ 2) / chYb} := by
  set M : Matrix (Fin 4) Noise' ℝ := fun k m => chpdu i k m with hM
  set L : (Noise' → ℝ) →L[ℝ] (Fin 4 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
    with hL
  have hYL : chpdY i = fun ξ => L ξ := by
    funext ξ k
    rw [chpdY_eq]
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    rfl
  have hG : HasGaussianLaw (chpdY i) (chStd Noise') := by
    rw [hYL]; exact chpd_gl.map_fun L
  set A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; chCaq i i, chSp i, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hA
  have hmean : ∀ k, ∫ ξ, chpdY i ξ k ∂(chStd Noise') = 0 := fun k => by
    simp_rw [chpdY_eq]; exact ch_gm1 _
  have hcov : ∀ k l, ∫ ξ, chpdY i ξ k * chpdY i ξ l ∂(chStd Noise') = ∑ m, A k m * A l m := by
    intro k l
    simp_rw [chpdY_eq]
    rw [ch_gm2, chpd_cov]
    fin_cases k <;> fin_cases l <;> simp [A, Fin.sum_univ_four] <;> nlinarith [hss]
  have hlaw := ch_gauss_law_eq hG hmean A hcov
  have hYm : Measurable (chpdY i) := by rw [hYL]; exact L.continuous.measurable
  set S : Set (Fin 4 → ℝ) := {y | chYb < y 1 + (y 0 ^ 2 + y 2 ^ 2 + y 3 ^ 2) / chYb} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hE : {ξ' | chYb < chAi i ξ' + chRi i ξ' / chYb} = chpdY i ⁻¹' S := by
    ext ξ; simp [S, chpdY, chRi]
  have hAm : Measurable A.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  rw [hE, ← Measure.map_apply hYm hS, hlaw, Measure.map_apply hAm hS]
  congr 1
  ext ζ
  simp [S, A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ## Conditioning on `q`: the EMG integrand -/

/-- `c(q) = ȳ - t q - q²/ȳ`. -/
private def chpdC (t q : ℝ) : ℝ := chYb - t * q - q ^ 2 / chYb

private lemma chpd_iff (t s x z W : ℝ) :
    chYb < t * x + s * z + (x ^ 2 + W) / chYb ↔ chYb * (chpdC t x - s * z) < W := by
  have hy : (0:ℝ) < chYb := by norm_num [chYb]
  have e : t * x + s * z + (x ^ 2 + W) / chYb - chYb = (W - chYb * (chpdC t x - s * z)) / chYb := by
    unfold chpdC; field_simp; ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right hy, sub_pos]

private lemma chpd_slice (t s : ℝ) (hs : 0 < s) :
    chStd (Fin 4) {ζ | chYb < t * ζ 0 + s * ζ 1 + (ζ 0 ^ 2 + ζ 2 ^ 2 + ζ 3 ^ 2) / chYb} =
      ∫⁻ x, ENNReal.ofReal (chEmg (chpdC t x) s (chYb / 2)) ∂(gaussianReal 0 1) := by
  have hy : (0:ℝ) < chYb := by norm_num [chYb]
  have mp4 := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => gaussianReal 0 1) 0
  have mp3 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) 0
  set T4 : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | chYb < t * p.1 + s * p.2 0 + (p.1 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) / chYb} with hT4d
  have hT4 : MeasurableSet T4 := measurableSet_lt measurable_const (by fun_prop)
  have h1 : {ζ : Fin 4 → ℝ | chYb < t * ζ 0 + s * ζ 1 + (ζ 0 ^ 2 + ζ 2 ^ 2 + ζ 3 ^ 2) / chYb} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 ⁻¹' T4 := by
    ext ζ; simp only [T4, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  rw [h1, chStd, mp4.measure_preimage_equiv, Measure.prod_apply hT4]
  refine lintegral_congr fun x => ?_
  set T3 : Set (ℝ × (Fin 2 → ℝ)) :=
    {p | chYb < t * x + s * p.1 + (x ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2) / chYb} with hT3d
  have hT3 : MeasurableSet T3 := measurableSet_lt measurable_const (by fun_prop)
  have h2 : Prod.mk x ⁻¹' T4 = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ⁻¹' T3 := by
    ext y; simp only [T4, T3, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  rw [h2, mp3.measure_preimage_equiv, Measure.prod_apply hT3]
  have h3 : ∀ z : ℝ, (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (Prod.mk z ⁻¹' T3) =
      ENNReal.ofReal (min 1 (Real.exp (-(chYb / 2 * (chpdC t x - s * z))))) := by
    intro z
    have hset : Prod.mk z ⁻¹' T3 = {w : Fin 2 → ℝ | chYb * (chpdC t x - s * z) < w 0 ^ 2 + w 1 ^ 2} := by
      ext w
      simp only [T3, mem_ofPred_eq, mem_preimage]
      rw [← chpd_iff, add_assoc (x ^ 2)]
    rw [hset]
    have := chpd_chi2_tail (chYb * (chpdC t x - s * z))
    unfold chStd at this
    rw [this]
    congr 3
    ring
  simp_rw [h3]
  exact chpd_e_core hs (by positivity) (chpdC t x)

/-! ## q-cells -/

private lemma chpd_conc (t q0 q1 q : ℝ) (hlt : q0 < q1) (h0 : q0 ≤ q) (h1 : q ≤ q1) :
    min (chpdC t q0) (chpdC t q1) ≤ chpdC t q := by
  have hy : (0:ℝ) < chYb := by norm_num [chYb]
  have key : (q1 - q0) * chpdC t q = (q1 - q) * chpdC t q0 + (q - q0) * chpdC t q1 +
      (q1 - q0) * ((q - q0) * (q1 - q)) / chYb := by
    unfold chpdC; field_simp; ring
  set m := min (chpdC t q0) (chpdC t q1)
  have hm0 : m ≤ chpdC t q0 := min_le_left _ _
  have hm1 : m ≤ chpdC t q1 := min_le_right _ _
  have hq : 0 ≤ (q1 - q0) * ((q - q0) * (q1 - q)) / chYb :=
    div_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) hy.le
  have e0 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hm0)
  have e1 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 hm1)
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc (sub_pos.2 hlt)]

private lemma chpd_nullsing : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

private lemma chpd_Ici (a : ℝ) : gaussianReal 0 1 (Ici a) = ENNReal.ofReal (chPhibar a) := by
  have := chpd_nullsing
  rw [← chpd_e_N_Ioi]
  exact (measure_congr Ioi_ae_eq_Ici).symm

private lemma chpd_phibar_anti {a b : ℝ} (hab : a ≤ b) : chPhibar b ≤ chPhibar a :=
  measureReal_mono (Ioi_subset_Ioi hab)

private lemma chpd_Ico {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 1 (Ico a b) = ENNReal.ofReal (chPhibar a - chPhibar b) := by
  have hu : gaussianReal 0 1 (Ici a) = gaussianReal 0 1 (Ico a b) + gaussianReal 0 1 (Ici b) := by
    rw [← Ico_union_Ici_eq_Ici hab]
    exact measure_union (Set.disjoint_left.2 fun x hx hx' => (not_le.2 hx.2) (mem_Ici.1 hx')) measurableSet_Ici
  have hnn : 0 ≤ chPhibar b := measureReal_nonneg
  rw [ENNReal.ofReal_sub _ hnn, ← chpd_Ici, ← chpd_Ici, hu, ENNReal.add_sub_cancel_right]
  exact measure_ne_top _ _

private lemma chpd_Iio (a : ℝ) : gaussianReal 0 1 (Iio (-a)) = ENNReal.ofReal (chPhibar a) := by
  rw [← chpd_e_N_Ioi]
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  simp only [neg_zero] at h
  conv_lhs => rw [← h]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x
  simp [neg_lt]

/-- Cell factor `min 1 (chEmg(min c(q₀) c(q₁)))`. -/
private def chpdM (t s : ℝ) (k : ℕ) : ℝ :=
  min 1 (chEmg (min (chpdC t (-8 + (k : ℝ) / 10)) (chpdC t (-8 + (k : ℝ) / 10 + 1 / 10))) s (chYb / 2))

private lemma chpd_cell_eq (t s : ℝ) (k : ℕ) :
    chPeCell chYb t s k = (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) *
      chpdM t s k := rfl

private lemma chpdM_nonneg {t s : ℝ} (hs : 0 < s) (k : ℕ) : 0 ≤ chpdM t s k := by
  have hμ : (0:ℝ) < chYb / 2 := by norm_num [chYb]
  exact le_min zero_le_one (ch_emg_nonneg hs hμ _)

private lemma chpd_cell_nonneg {t s : ℝ} (hs : 0 < s) (k : ℕ) : 0 ≤ chPeCell chYb t s k := by
  rw [chpd_cell_eq]
  exact mul_nonneg (sub_nonneg.2 (chpd_phibar_anti (by linarith))) (chpdM_nonneg hs k)

private lemma chpd_cells (t s : ℝ) (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (chEmg (chpdC t x) s (chYb / 2)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (chPeChunk chYb t s 0 160 + 2 * chPhibar 8) := by
  have hμ : (0:ℝ) < chYb / 2 := by norm_num [chYb]
  set g : ℝ → ℝ≥0∞ := fun x => (Iio (-8 : ℝ)).indicator 1 x + (Ici (8 : ℝ)).indicator 1 x +
    ∑ k ∈ Finset.range 160, (Ico (-8 + (k : ℝ) / 10) (-8 + (k : ℝ) / 10 + 1 / 10)).indicator
      (fun _ => ENNReal.ofReal (chpdM t s k)) x with hg
  have hpt : ∀ x, ENNReal.ofReal (chEmg (chpdC t x) s (chYb / 2)) ≤ g x := by
    intro x
    have hle1 : ENNReal.ofReal (chEmg (chpdC t x) s (chYb / 2)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (ch_emg_le_one hs hμ _)
    by_cases hx1 : x < -8
    · calc _ ≤ 1 := hle1
        _ = (Iio (-8 : ℝ)).indicator 1 x := by simp [hx1]
        _ ≤ g x := le_add_right (le_add_right le_rfl)
    by_cases hx2 : 8 ≤ x
    · calc _ ≤ 1 := hle1
        _ = (Ici (8 : ℝ)).indicator 1 x := by simp [hx2]
        _ ≤ g x := le_add_right (le_add_left le_rfl)
    push Not at hx1 hx2
    set k := ⌊(x + 8) * 10⌋₊ with hkdef
    have hx0 : 0 ≤ (x + 8) * 10 := by linarith
    have hk1 : (k : ℝ) ≤ (x + 8) * 10 := Nat.floor_le hx0
    have hk2 : (x + 8) * 10 < k + 1 := Nat.lt_floor_add_one _
    have hk : k ∈ Finset.range 160 := by
      rw [Finset.mem_range]; exact (Nat.floor_lt hx0).mpr (by norm_num; linarith)
    have hq0 : -8 + (k : ℝ) / 10 ≤ x := by linarith
    have hq1 : x < -8 + (k : ℝ) / 10 + 1 / 10 := by linarith
    have hmem : x ∈ Ico (-8 + (k : ℝ) / 10) (-8 + (k : ℝ) / 10 + 1 / 10) := ⟨hq0, hq1⟩
    have hc : ENNReal.ofReal (chEmg (chpdC t x) s (chYb / 2)) ≤ ENNReal.ofReal (chpdM t s k) := by
      apply ENNReal.ofReal_le_ofReal
      unfold chpdM
      exact le_min (ch_emg_le_one hs hμ _)
        (ch_emg_anti hs hμ (chpd_conc t _ _ x (by linarith) hq0 hq1.le))
    calc _ ≤ ENNReal.ofReal (chpdM t s k) := hc
      _ = (Ico (-8 + (k : ℝ) / 10) (-8 + (k : ℝ) / 10 + 1 / 10)).indicator
            (fun _ => ENNReal.ofReal (chpdM t s k)) x := by rw [indicator_of_mem hmem]
      _ ≤ ∑ k ∈ Finset.range 160, (Ico (-8 + (k : ℝ) / 10) (-8 + (k : ℝ) / 10 + 1 / 10)).indicator
            (fun _ => ENNReal.ofReal (chpdM t s k)) x :=
          Finset.single_le_sum (f := fun k : ℕ => (Ico (-8 + (k : ℝ) / 10) (-8 + (k : ℝ) / 10 + 1 / 10)).indicator
            (fun _ => ENNReal.ofReal (chpdM t s k)) x) (fun _ _ => zero_le) hk
      _ ≤ g x := le_add_left le_rfl
  have m1 : Measurable fun x : ℝ => (Iio (-8 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x :=
    measurable_one.indicator measurableSet_Iio
  have m2 : Measurable fun x : ℝ => (Ici (8 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x :=
    measurable_one.indicator measurableSet_Ici
  have m12 : Measurable fun x : ℝ => (Iio (-8 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x +
      (Ici (8 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) x := m1.add m2
  have hint : ∫⁻ x, g x ∂(gaussianReal 0 1) =
      ENNReal.ofReal (chPhibar 8) + ENNReal.ofReal (chPhibar 8) +
        ∑ k ∈ Finset.range 160, ENNReal.ofReal (chpdM t s k) *
          ENNReal.ofReal (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) := by
    simp only [hg]
    rw [lintegral_add_left m12, lintegral_add_left m1,
      lintegral_finsetSum _ (fun k _ => measurable_const.indicator measurableSet_Ico)]
    rw [lintegral_indicator_one measurableSet_Iio, lintegral_indicator_one measurableSet_Ici,
      chpd_Iio, chpd_Ici]
    refine congrArg (HAdd.hAdd (ENNReal.ofReal (chPhibar 8) + ENNReal.ofReal (chPhibar 8))) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_indicator_const measurableSet_Ico, chpd_Ico (by linarith)]
  have hrhs : ENNReal.ofReal (chPeChunk chYb t s 0 160 + 2 * chPhibar 8) =
      ENNReal.ofReal (chPhibar 8) + ENNReal.ofReal (chPhibar 8) +
        ∑ k ∈ Finset.range 160, ENNReal.ofReal (chpdM t s k) *
          ENNReal.ofReal (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) := by
    have h8 : 0 ≤ chPhibar 8 := measureReal_nonneg
    have hsum : 0 ≤ chPeChunk chYb t s 0 160 :=
      Finset.sum_nonneg fun k _ => chpd_cell_nonneg hs k
    have hsumeq : ENNReal.ofReal (chPeChunk chYb t s 0 160) =
        ∑ k ∈ Finset.range 160, ENNReal.ofReal (chpdM t s k) *
          ENNReal.ofReal (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) := by
      rw [chPeChunk, ← Finset.range_eq_Ico,
        ENNReal.ofReal_sum_of_nonneg (fun k _ => chpd_cell_nonneg hs k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chpd_cell_eq, ENNReal.ofReal_mul (sub_nonneg.2 (chpd_phibar_anti (by linarith))), mul_comm]
    have h2 : 0 ≤ 2 * chPhibar 8 := by linarith
    rw [ENNReal.ofReal_add hsum h2, two_mul, ENNReal.ofReal_add h8 h8, hsumeq]
    ring
  calc _ ≤ ∫⁻ x, g x ∂(gaussianReal 0 1) := lintegral_mono hpt
    _ = _ := by rw [hint, hrhs]

theorem ch_pe_dir (i : Fin 3) (hs : chCaq i i ^ 2 < chCa i i) :
    (chStd Noise').real {ξ' | chYb < chAi i ξ' + chRi i ξ' / chYb} ≤ chPeDir i := by
  have hs0 : 0 < chSp i := Real.sqrt_pos.mpr (by linarith)
  have hss : chSp i ^ 2 = chCa i i - chCaq i i ^ 2 := Real.sq_sqrt (by linarith)
  have hnn : 0 ≤ chPeDir i := by
    unfold chPeDir
    have h8 : 0 ≤ chPhibar 8 := measureReal_nonneg
    have hsum : 0 ≤ chPeChunk chYb (chCaq i i) (chSp i) 0 160 :=
      Finset.sum_nonneg fun k _ => chpd_cell_nonneg hs0 k
    positivity
  rw [measureReal_def, chpd_law_event i hss, chpd_slice _ _ hs0]
  exact ENNReal.toReal_le_of_le_ofReal hnn (chpd_cells _ _ hs0)

end GwPaper.Cr
