-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ6.Cmgf

/-!
# Q6 (a): the one-cell garbling `ncx2 λ ↦ ncx2 (a² λ)`

For `a² + b² = 1`, `b ≠ 0`, the measurable map
`garb a b (y, z) = b² ((z₀ + (a/b)√y⁺)² + z₁² + z₂² + z₃²)` with independent standard Gaussian
noise `z ∈ ℝ⁴` sends `ncx2 λ` to `ncx2 (a² λ)` (`garb_ncx2`), hence `chi4 = ncx2 0` to itself
(`garb_chi4`) and Q2's planted law at depth `D` to the planted law at depth `D' ≥ D`
(`garb_pop`, with `a = D/D'`).

Proof by characteristic functions: for fixed `y`, `E exp(i t garb(y,Z)) = (w²)⁻¹ exp(ζ y⁺)` with
`w = 1 - 2 b² t i`, `ζ = (a/b)²/2 (w⁻¹ - 1)`, `Re ζ ≤ 0` (`integral_garb`, from Q4's
`charFun_sumsq`); the complex MGF of `ncx2 λ` on `Re ζ ≤ 0` is
`((1 - 2ζ)²)⁻¹ exp((λ/2)((1-2ζ)⁻¹ - 1))` (`integral_ncx2_cexp`, Q4's FTC argument with a complex
rate), and `(1 - 2ζ) w = 1 - 2 t i` turns the composition into `charFun (ncx2 (a² λ))`.
-/

open MeasureTheory Real Set Filter Topology Complex ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ6

/-! ## The garbling map -/

/-- Standard Gaussian noise in `ℝ⁴` (independent coordinates). -/
abbrev eta4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => gaussianReal 0 1

/-- The garbling map `G(y, z) = b² ((z₀ + (a/b)√y⁺)² + z₁² + z₂² + z₃²)`: in law,
`b² ‖Z + m‖²` with `‖m‖² = (a/b)² y⁺`, i.e. the squared norm of `a X + b Z` when `‖X‖² = y`. -/
def garb (a b : ℝ) (p : ℝ × (Fin 4 → ℝ)) : ℝ :=
  b ^ 2 * ((p.2 0 + a / b * √(max p.1 0)) ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 + p.2 3 ^ 2)

lemma measurable_garb (a b : ℝ) : Measurable (garb a b) := by
  unfold garb
  fun_prop

/-- Characteristic function of the kernel `y ↦ law of garb(y, Z)`. -/
lemma integral_garb (a b t y : ℝ) :
    ∫ z, cexp (t * garb a b (y, z) * I) ∂eta4 =
      ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I) ^ 2)⁻¹ *
        cexp ((((a / b) ^ 2 * max y 0 : ℝ) : ℂ) / 2 *
          ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I)⁻¹ - 1)) := by
  have h := GwQ1.charFun_sumsq (fun k => if k = 0 then a / b * √(max y 0) else 0) (b ^ 2 * t)
  have hS : Measurable fun z : Fin 4 → ℝ =>
      ∑ k, (z k + (fun k : Fin 4 => if k = 0 then a / b * √(max y 0) else 0) k) ^ 2 := by
    fun_prop
  rw [charFun_apply_real, integral_map hS.aemeasurable (by fun_prop)] at h
  have hm : ∑ k : Fin 4, (fun k : Fin 4 => if k = 0 then a / b * √(max y 0) else 0) k ^ 2 =
      (a / b) ^ 2 * max y 0 := by
    simp only [Fin.sum_univ_four]
    simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    rw [mul_pow, Real.sq_sqrt (le_max_right y 0)]
    ring
  rw [hm] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [garb, Fin.sum_univ_four, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  push_cast
  ring_nf

/-- `Re ((a/b)²/2 (w⁻¹ - 1)) ≤ 0` for `w = 1 - 2 s i`, `s` real. -/
lemma re_zeta_nonpos (c s : ℝ) (hc : 0 ≤ c) :
    ((c : ℂ) / 2 * ((1 - 2 * (s : ℂ) * I)⁻¹ - 1)).re ≤ 0 := by
  have hns : Complex.normSq (1 - 2 * (s : ℂ) * I) = 1 + (2 * s) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hre : ((1 - 2 * (s : ℂ) * I)⁻¹).re = 1 / (1 + (2 * s) ^ 2) := by
    rw [Complex.inv_re, hns]; simp
  have hle : 1 / (1 + (2 * s) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (2 * s)]
  have : ((c : ℂ) / 2 * ((1 - 2 * (s : ℂ) * I)⁻¹ - 1)).re =
      c / 2 * (((1 - 2 * (s : ℂ) * I)⁻¹).re - 1) := by
    simp [Complex.mul_re, Complex.div_re]
  rw [this, hre]
  have : 1 / (1 + (2 * s) ^ 2) - 1 ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

/-- Characteristic function of a garbled law: `E exp(i t G(Y, Z)) = E[(w²)⁻¹ exp(ζ Y⁺)]`. -/
theorem charFun_garb (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b t : ℝ) :
    charFun ((μ.prod eta4).map (garb a b)) t =
      ∫ y, ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I) ^ 2)⁻¹ *
        cexp (((a / b) ^ 2 : ℝ) / 2 * ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I)⁻¹ - 1) *
          ((max y 0 : ℝ) : ℂ)) ∂μ := by
  rw [charFun_apply_real, integral_map (measurable_garb a b).aemeasurable (by fun_prop)]
  have hint : Integrable (fun p : ℝ × (Fin 4 → ℝ) => cexp (t * garb a b p * I)) (μ.prod eta4) := by
    refine Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).measurable.comp
      (measurable_garb a b)).aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  congr 1
  funext y
  rw [integral_garb]
  congr 2
  push_cast
  ring

/-! ## Algebra of the composition -/

lemma alg_core (w W c L A : ℂ) (hw0 : w ≠ 0) (hW0 : W ≠ 0)
    (key : (1 - c * (w⁻¹ - 1)) * w = W) (hexp : L * (w / W - 1) = A * (W⁻¹ - 1)) :
    (w ^ 2)⁻¹ * (((1 - 2 * (c / 2 * (w⁻¹ - 1))) ^ 2)⁻¹ *
      cexp (L * ((1 - 2 * (c / 2 * (w⁻¹ - 1)))⁻¹ - 1))) = (W ^ 2)⁻¹ * cexp (A * (W⁻¹ - 1)) := by
  have h1 : 1 - 2 * (c / 2 * (w⁻¹ - 1)) = W / w := by
    rw [eq_div_iff hw0, ← key]; ring
  rw [h1, inv_div, hexp, ← mul_assoc]
  congr 1
  rw [div_pow, inv_div]
  field_simp

lemma key_alg (a b t : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) :
    (1 - (((a / b) ^ 2 : ℝ) : ℂ) * ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I)⁻¹ - 1)) *
      (1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I) = 1 - 2 * (t : ℂ) * I := by
  have hw0 := GwQ1.w_ne_zero (b ^ 2 * t)
  have e : ∀ c w : ℂ, w ≠ 0 → (1 - c * (w⁻¹ - 1)) * w = w - c + c * w := by
    intro c w hw; field_simp; ring
  rw [e _ _ hw0]
  have hc : (((a / b) ^ 2 : ℝ) : ℂ) * (b : ℂ) ^ 2 = (a : ℂ) ^ 2 := by
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have : ((b ^ 2 * t : ℝ) : ℂ) = (b : ℂ) ^ 2 * (t : ℂ) := by push_cast; ring
  rw [this]
  linear_combination (-2 * (t : ℂ) * I) * hc + (-2 * (t : ℂ) * I) * habC

lemma hexp_alg (a b t lam : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (lam : ℂ) / 2 * ((1 - 2 * ((b ^ 2 * t : ℝ) : ℂ) * I) / (1 - 2 * (t : ℂ) * I) - 1) =
      ((a ^ 2 * lam : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1) := by
  have hW0 := GwQ1.w_ne_zero t
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hb2 : (b : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by linear_combination habC
  push_cast
  rw [hb2]
  field_simp
  ring

/-- **One-cell garbling.** `a² + b² = 1`, `b ≠ 0`: `G` maps `ncx2 λ ⊗ N(0, I₄)` to `ncx2 (a² λ)`. -/
theorem garb_ncx2 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) (lam : ℝ≥0) :
    ((GwQ1.ncx2 lam).prod eta4).map (garb a b) = GwQ1.ncx2 ((a ^ 2).toNNReal * lam) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_garb, GwQ1.charFun_ncx2, integral_const_mul,
    integral_ncx2_cexp lam (re_zeta_nonpos ((a / b) ^ 2) (b ^ 2 * t) (sq_nonneg _))]
  have hcoe : (((a ^ 2).toNNReal * lam : ℝ≥0) : ℝ) = a ^ 2 * (lam : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a)]
  rw [hcoe]
  exact alg_core _ _ _ _ _ (GwQ1.w_ne_zero _) (GwQ1.w_ne_zero t) (key_alg a b t hab hb)
    (hexp_alg a b t lam hab)

/-- The null law is fixed: `G` maps `chi4 ⊗ N(0, I₄)` to `chi4`. -/
theorem garb_chi4 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) :
    (GwQ2.chi4.prod eta4).map (garb a b) = GwQ2.chi4 := by
  rw [GwQ1.chi4_eq_chi2, ← GwQ1.ncx2_zero, garb_ncx2 a b hab hb, mul_zero]

/-! ## The population mixture -/

/-- Q2's planted law at depth `D`. -/
abbrev Qpop (D : ℝ) : Measure ℝ :=
  GwQ2.chi4.withDensity fun y => ENNReal.ofReal (GwQ2.lamPop D y)

/-- `∫⁻ f dQpop D = ∫_0^1 ∫⁻ f dncx2(λ(D,c)) dc` for measurable `f ≥ 0`. -/
theorem popMix_lintegral (D : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c in Icc (0 : ℝ) 1, ∫⁻ y, f y ∂GwQ1.ncx2 (GwQ1.lamOf D c).toNNReal =
      ∫⁻ y, f y ∂Qpop D := by
  rw [Qpop, GwQ1.lamPop_withDensity, lintegral_sum_measure]
  simp only [GwQ1.ncx2, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_tsum (fun j => ((GwQ1.measurable_poisW_lamOf D j).mul_const _).aemeasurable)]
  congr 1
  funext j
  rw [lintegral_mul_const _ (GwQ1.measurable_poisW_lamOf D j)]
  simp only [Real.coe_toNNReal _ (GwQ1.lamOf_nonneg D _)]
  rw [GwQ1.lintegral_poisW_eq_wPois]

lemma lamOf_scale {D D' : ℝ} (hD : 0 < D) (hD' : 0 < D') (c : ℝ) :
    (D / D') ^ 2 * GwQ1.lamOf D c = GwQ1.lamOf D' c := by
  unfold GwQ1.lamOf GwQ1.Rdepth
  field_simp

/-- **Population garbling.** For `0 < D < D'`, with `a = D/D'`, `b = √(1 - a²)`, the map `G`
sends Q2's planted law at depth `D` (with independent `N(0, I₄)` noise) to the planted law at
depth `D'`. -/
theorem garb_pop {D D' : ℝ} (hD : 0 < D) (hDD : D < D') :
    ((Qpop D).prod eta4).map (garb (D / D') √(1 - (D / D') ^ 2)) = Qpop D' := by
  have hD' : 0 < D' := hD.trans hDD
  set a := D / D' with ha
  have ha0 : 0 < a := div_pos hD hD'
  have ha1 : a < 1 := (div_lt_one hD').2 hDD
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  set b := √(1 - a ^ 2) with hbdef
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a.le
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [hb2]; ring
  have hb : b ≠ 0 := (Real.sqrt_pos.2 h1a).ne'
  ext A hA
  have hG := measurable_garb a b hA
  rw [Measure.map_apply (measurable_garb a b) hA, Measure.prod_apply hG,
    ← popMix_lintegral D (measurable_measure_prodMk_left hG), ← GwQ1.popMix_eq D' A hA]
  refine lintegral_congr fun c => ?_
  rw [← Measure.prod_apply hG, ← Measure.map_apply (measurable_garb a b) hA, garb_ncx2 a b hab hb]
  congr 2
  rw [← Real.toNNReal_mul (sq_nonneg a), lamOf_scale hD hD' c]

end GwQ6
