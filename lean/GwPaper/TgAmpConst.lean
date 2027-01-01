-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgSegUnif
import GwPaper.TgAmpCubic
import GwPaper.TgAmpLip
import GwPaper.TgWindowCS

/-!
# Tg: the constants of the segment-amplitude tables (R8, N2, R3, interbinning)

Sub-part Tg (group Ct), package `TgAmpConst`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S4 and sect. 4 (interbin envelope `sqrt 2 cos(pi u)`), the N2-family notes SC-A item 3, R3 Lemma M.

## Statement
* R8: `‖A(x,y) - A(x',y')‖ ≤ (π/2)|x-x'| + (π/12)|y-y'|` for the rectangular window (`c = 0`).
* N2: for every unit-norm bounded window and `c = 1/12`: `≤ (π/√3)|x-x'| + (π/√180)|y-y'|`.
* cubic: `‖A(x,y,0)‖ - π|z|/96 ≤ ‖A(x,y,z)‖`, hence also with R3's `π|z|/(24√7)` (`24√7 ≤ 96`).
* the interbin window `√2 cos(πu)` has unit norm on `segUnif` and is bounded by `√2`.

## Proof plan
* R8: `tg_amp_lip` with `w = 1`, `B = 1`, `tg_segUnif_abs`, `tg_segUnif_sq` (`|u² - 0| = u²`, `abs_of_nonneg (sq_nonneg _)`),
  integrability of continuous functions on the finite measure `segUnif` (`Continuous.integrableOn_Icc` after
  `integral_restrict`, or `Integrable.mono'` with a constant bound on `Icc`, using `tg_segUnif_supp`). `ring_nf`.
* N2: `tg_amp_lip`, then `tg_window_cs` with `g = u` and `g = u² - 1/12`, `tg_segUnif_sq`, `tg_segUnif_c2`;
  `2π√(1/12) = π/√3` (`Real.sqrt_div`, `Real.sqrt_mul_self`, `field_simp`).
* cubic: `tg_amp_cubic` with `w = 1`, `‖1‖ = 1`, `tg_segUnif_cube`; `Real.sqrt 7 ≤ 4` from `Real.sqrt_le_sqrt`/`Real.sqrt_le'`
  (`7 ≤ 16`), `div_le_div_of_nonneg_left`.
* interbin: `∫ 2cos²(πu) du over [-1/2,1/2] = 1` (`Real.cos_sq`, `integral_cos`, `norm_num`, `Real.sin_pi_div_two`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- Continuous functions are integrable for the uniform segment law. -/
private lemma tgac_I (f : ℝ → ℝ) (hf : Continuous f) : Integrable f segUnif := by
  unfold segUnif
  exact hf.integrableOn_Icc

/-- A bounded measurable window times a nonnegative continuous weight is integrable for `segUnif`. -/
private lemma tgac_bdd (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ) (hwb : ∀ u, ‖w u‖ ≤ B)
    (f : ℝ → ℝ) (hf : Continuous f) (hfn : ∀ u, 0 ≤ f u) :
    Integrable (fun u => ‖w u‖ * f u) segUnif := by
  refine Integrable.mono' (tgac_I (fun u => |B| * f u) (continuous_const.mul hf))
    (hwm.norm.mul hf.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hfn u))]
  exact mul_le_mul_of_nonneg_right ((hwb u).trans (le_abs_self B)) (hfn u)

private theorem tgac_int_unif (f : ℝ → ℝ) :
    ∫ u, f u ∂segUnif = ∫ u in (-(1/2):ℝ)..(1/2), f u := by
  unfold segUnif
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

private theorem tgac_cubic_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ)
    (hwb : ∀ u, ‖w u‖ ≤ B) (hint : Integrable (fun u : ℝ => |u| ^ 3) ν) (c x y z : ℝ) :
    ‖ampW ν w c x y 0‖ - Real.pi * |z| / 3 * ∫ u, ‖w u‖ * |u| ^ 3 ∂ν ≤ ‖ampW ν w c x y z‖ := by
  have hmeas : ∀ z : ℝ, Measurable (fun u : ℝ => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) := by
    intro z
    have : Measurable (fun u : ℝ => segPhase c x y z u) := by unfold segPhase; fun_prop
    exact hwm.mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp this)))
  have hnorm : ∀ z u, ‖w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))‖ ≤ B := by
    intro z u
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hwb u
  have hi : ∀ z, Integrable (fun u : ℝ => w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ))) ν := by
    intro z
    exact Integrable.mono' (integrable_const B) (hmeas z).aestronglyMeasurable
      (Filter.Eventually.of_forall (hnorm z))
  have hwi : Integrable (fun u => ‖w u‖ * |u| ^ 3) ν := by
    refine Integrable.mono' (hint.const_mul |B|) ?_ (Filter.Eventually.of_forall ?_)
    · exact (hwm.norm.mul (by fun_prop)).aestronglyMeasurable
    · intro u
      have : 0 ≤ |u| ^ 3 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((hwb u).trans (le_abs_self B)) this
  have hdiff : ‖ampW ν w c x y 0 - ampW ν w c x y z‖ ≤ Real.pi * |z| / 3 * ∫ u, ‖w u‖ * |u| ^ 3 ∂ν := by
    unfold ampW
    rw [← integral_sub (hi 0) (hi z), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ (hwi.const_mul _) ?_)
    · exact Filter.Eventually.of_forall (fun u => norm_nonneg _)
    · refine Filter.Eventually.of_forall (fun u => ?_)
      have hph : (segPhase c x y z u : ℂ) = segPhase c x y 0 u + Real.pi * z * u ^ 3 / 3 := by
        unfold segPhase; push_cast; ring
      have e : w u * Complex.exp (Complex.I * (segPhase c x y 0 u : ℂ)) -
          w u * Complex.exp (Complex.I * (segPhase c x y z u : ℂ)) =
          -(w u * Complex.exp (Complex.I * (segPhase c x y 0 u : ℂ)) *
            (Complex.exp (Complex.I * ((Real.pi * z * u ^ 3 / 3 : ℝ) : ℂ)) - 1)) := by
        rw [hph]; push_cast
        rw [mul_add, Complex.exp_add]; ring
      simp only []
      rw [e, norm_neg, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Real.pi * z * u ^ 3 / 3)
      rw [Real.norm_eq_abs] at h1
      have h2 : |Real.pi * z * u ^ 3 / 3| = Real.pi * |z| / 3 * |u| ^ 3 := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos Real.pi_pos]; norm_num; ring
      rw [h2] at h1
      calc ‖w u‖ * ‖Complex.exp (Complex.I * ((Real.pi * z * u ^ 3 / 3 : ℝ) : ℂ)) - 1‖
          ≤ ‖w u‖ * (Real.pi * |z| / 3 * |u| ^ 3) := mul_le_mul_of_nonneg_left (by simpa using h1) (norm_nonneg _)
        _ = _ := by ring
  have := norm_sub_norm_le (ampW ν w c x y 0) (ampW ν w c x y z)
  linarith

private lemma tgac_abs_sq (u : ℝ) : |u ^ 2| = u ^ 2 := abs_of_nonneg (sq_nonneg u)

theorem tg_amp_lip_R8 (x y x' y' z : ℝ) :
    ‖ampW segUnif (fun _ => 1) 0 x y z - ampW segUnif (fun _ => 1) 0 x' y' z‖ ≤
      Real.pi / 2 * |x - x'| + Real.pi / 12 * |y - y'| := by
  have := tg_segUnif_prob
  have hint1 : Integrable (fun u : ℝ => ‖(fun _ : ℝ => (1:ℂ)) u‖ * |u|) segUnif := by
    simp only [norm_one, one_mul]
    exact tgac_I (fun u => |u|) (by fun_prop)
  have hint2 : Integrable (fun u : ℝ => ‖(fun _ : ℝ => (1:ℂ)) u‖ * |u ^ 2 - 0|) segUnif := by
    simp only [norm_one, one_mul, sub_zero]
    exact tgac_I (fun u => |u ^ 2|) (by fun_prop)
  have h := tg_amp_lip segUnif (fun _ => 1) measurable_const 1 (fun u => by simp) 0 z hint1 hint2 x y x' y'
  simp only [norm_one, one_mul, sub_zero, tgac_abs_sq, tg_segUnif_abs, tg_segUnif_sq] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem tg_amp_lip_N2 (w : ℝ → ℂ) (hwm : Measurable w) (B : ℝ) (hwb : ∀ u, ‖w u‖ ≤ B)
    (hw2 : ∫ u, ‖w u‖ ^ 2 ∂segUnif ≤ 1) (x y x' y' z : ℝ) :
    ‖ampW segUnif w (1 / 12) x y z - ampW segUnif w (1 / 12) x' y' z‖ ≤
      Real.pi / Real.sqrt 3 * |x - x'| + Real.pi / Real.sqrt 180 * |y - y'| := by
  have := tg_segUnif_prob
  have hint1 : Integrable (fun u : ℝ => ‖w u‖ * |u|) segUnif :=
    tgac_bdd w hwm B hwb (fun u => |u|) (by fun_prop) (fun u => abs_nonneg u)
  have hint2 : Integrable (fun u : ℝ => ‖w u‖ * |u ^ 2 - 1 / 12|) segUnif :=
    tgac_bdd w hwm B hwb (fun u => |u ^ 2 - 1 / 12|) (by fun_prop) (fun u => abs_nonneg _)
  have hw2i : Integrable (fun u : ℝ => ‖w u‖ ^ 2) segUnif := by
    refine Integrable.mono' (integrable_const (B ^ 2)) (hwm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (w u), hwb u]
  have h := tg_amp_lip segUnif w hwm B hwb (1 / 12) z hint1 hint2 x y x' y'
  have hg1 : Integrable (fun u : ℝ => u ^ 2) segUnif := tgac_I _ (by fun_prop)
  have hg2 : Integrable (fun u : ℝ => (u ^ 2 - 1 / 12) ^ 2) segUnif := tgac_I _ (by fun_prop)
  have hA1 := tg_window_cs segUnif w hwm hw2i hw2 (fun u => u) (by fun_prop) hg1
  have hA2 := tg_window_cs segUnif w hwm hw2i hw2 (fun u => u ^ 2 - 1 / 12) (by fun_prop) hg2
  rw [tg_segUnif_sq] at hA1
  rw [tg_segUnif_c2] at hA2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have e1 : Real.sqrt (1 / 12) = 1 / (2 * Real.sqrt 3) := by
    have hp : (0:ℝ) ≤ 1 / (2 * Real.sqrt 3) := by positivity
    rw [show (1:ℝ) / 12 = (1 / (2 * Real.sqrt 3)) ^ 2 by
      rw [div_pow, mul_pow, h3]; norm_num]
    exact Real.sqrt_sq hp
  have e2 : Real.sqrt (1 / 180) = 1 / Real.sqrt 180 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hd : 0 ≤ 2 * Real.pi * |x - x'| := by positivity
  have he : 0 ≤ Real.pi * |y - y'| := by positivity
  calc _ ≤ _ := h
    _ ≤ 2 * Real.pi * |x - x'| * Real.sqrt (1 / 12) + Real.pi * |y - y'| * Real.sqrt (1 / 180) :=
        add_le_add (mul_le_mul_of_nonneg_left hA1 hd) (mul_le_mul_of_nonneg_left hA2 he)
    _ = _ := by rw [e1, e2]; ring

theorem tg_amp_cubic_unif (c x y z : ℝ) :
    ‖ampW segUnif (fun _ => 1) c x y 0‖ - Real.pi * |z| / 96 ≤ ‖ampW segUnif (fun _ => 1) c x y z‖ := by
  have := tg_segUnif_prob
  have h := tgac_cubic_int segUnif (fun _ => 1) measurable_const 1 (fun u => by simp)
    (tgac_I (fun u => |u| ^ 3) (by fun_prop)) c x y z
  simp only [norm_one, one_mul, tg_segUnif_cube] at h
  have e : Real.pi * |z| / 3 * (1 / 32) = Real.pi * |z| / 96 := by ring
  linarith

theorem tg_amp_cubic_R3 (c x y z : ℝ) :
    ‖ampW segUnif (fun _ => 1) c x y 0‖ - Real.pi * |z| / (24 * Real.sqrt 7) ≤
      ‖ampW segUnif (fun _ => 1) c x y z‖ := by
  have h := tg_amp_cubic_unif c x y z
  have hs : Real.sqrt 7 ≤ 4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num), Real.sqrt_nonneg 7]
  have hs0 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < 24 * Real.sqrt 7 := by linarith
  have key : Real.pi * |z| / 96 ≤ Real.pi * |z| / (24 * Real.sqrt 7) :=
    div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
  linarith

theorem tg_ib_window : (∫ u, ‖((Real.sqrt 2 * Real.cos (Real.pi * u) : ℝ) : ℂ)‖ ^ 2 ∂segUnif) = 1 ∧
    ∀ u : ℝ, ‖((Real.sqrt 2 * Real.cos (Real.pi * u) : ℝ) : ℂ)‖ ≤ Real.sqrt 2 := by
  have e : ∀ u : ℝ, ‖((Real.sqrt 2 * Real.cos (Real.pi * u) : ℝ) : ℂ)‖ ^ 2 =
      1 + Real.cos (2 * Real.pi * u) := by
    intro u
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.cos_sq,
      show 2 * Real.pi * u = 2 * (Real.pi * u) by ring]
    ring
  constructor
  · have := tg_segUnif_prob
    simp only [e]
    rw [tgac_int_unif]
    have hcont : Continuous fun u : ℝ => Real.cos (2 * Real.pi * u) := by fun_prop
    have hc : ∫ u in (-(1/2):ℝ)..(1/2), Real.cos (2 * Real.pi * u) = 0 := by
      have hne : (2 * Real.pi) ≠ 0 := by positivity
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hne, integral_cos]
      rw [show 2 * Real.pi * (-(1/2):ℝ) = -Real.pi by ring, show 2 * Real.pi * (1/2 : ℝ) = Real.pi by ring,
        Real.sin_neg, Real.sin_pi]
      simp
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _), hc]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · intro u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

end GwPaper.Ct
