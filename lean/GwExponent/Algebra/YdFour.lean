-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdFourA
import GwExponent.Algebra.YdZsub
import GwExponent.Algebra.YdWmeas

/-!
# Part Yd, package YdFour: the balanced four-time density on `1 ≤ H ≤ 2` is at most `2 W(s)`

Statements:
* `yd_four_swap`: Tonelli, moving the `h`-integral inside:
  `∫_{[1,2]} ∫_h H⁻¹ ∫∫ φ K = ∫_{[1,2]} ∫∫ φ(H,Y,Z) (H⁻¹ ∫_h K dh) dY dZ`;
* `yd_four_density'` (= `yd_four_density` of `YdMain`):
  `∫_{1 ≤ yeH4 x ≤ 2} φ(yeF yeEps4 x) dx ≤ 2 ∫_{1 ≤ y₁ ≤ 2} φ(y) W(yeS y) dy`.
Source: EXTENSION.md sect. C, `ρ(H,Y,Z) ≤ C |H|⁻² W(s)`; the constant is `√2 H⁻² ≤ √2 ≤ 2` for `H ≥ 1`
(architect report sect. 4 item 4, re-derived here: `|a| = H|z(1-z)|/2`, Jacobians `H` (shear) and `H` (`h = Hz`)).

Proof plan.
* `yd_four_swap`: `setLIntegral_congr_fun measurableSet_Icc` and for fixed `H`: pull `ofReal (1/H)` out
  (`lintegral_const_mul`), then `lintegral_lintegral_swap` twice (`h ↔ Y`, then `h ↔ Z` under `Y`) and
  `lintegral_const_mul'`/`lintegral_mul_left` to factor `φ (H, Y, Z)` out of the `h`-integral
  (`lintegral_const_mul''`); measurability from `hφ` and `yd_K4_measurable` (compose with
  `fun (Y, Z, h) => (H, Y, Z, h)`), via `ENNReal.measurable_ofReal`.
* `yd_four_density'`.
  1. `yd_four_kernel`, then `yd_four_swap`.
  2. On `Icc 1 2`: `yd_zsub H Y Z (by linarith)` rewrites `ofReal (1/H) * ∫⁻ h, ofReal (ydK4 H Y Z h)` as
     `ofReal (√2 / H ^ 2) * yeW (yeS (H, Y, Z))`, and `ofReal (√2 / H ^ 2) ≤ ofReal 2`
     (`ENNReal.ofReal_le_ofReal`; `√2 ≤ 2` from `Real.sqrt_le_sqrt`/`Real.sqrt_le_left` or `nlinarith
     [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]`, and `H ^ 2 ≥ 1`, `div_le_self`).
  3. Pull `ofReal 2` out of the three integrals (`lintegral_const_mul'`, `ENNReal.ofReal_ne_top`).
  4. Identify `∫⁻ H in Icc 1 2, ∫⁻ Y, ∫⁻ Z, G (H, Y, Z)` with `∫⁻ y in {y | 1 ≤ y.1 ∧ y.1 ≤ 2}, G y`:
     `← lintegral_indicator`, `Measure.volume_eq_prod`, `lintegral_prod` twice (as `hfull` in
     `TripleDensity.lean` lines 686-689); the set is `Icc 1 2 ×ˢ univ` (`Set.indicator` of `y.1 ∈ Icc 1 2`).
     Measurability of `G y = φ y * yeW (yeS y)`: `hφ.mul (yd_W_measurable'.comp yd_yeS_measurable)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Tonelli: the `h`-integral moved inside the `(Y, Z)`-integrals. -/
theorem yd_four_swap (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ h, ENNReal.ofReal (1 / H) *
        ∫⁻ Y, ∫⁻ Z, φ (H, Y, Z) * ENNReal.ofReal (ydK4 H Y Z h) =
      ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ Y, ∫⁻ Z,
        φ (H, Y, Z) * (ENNReal.ofReal (1 / H) * ∫⁻ h, ENNReal.ofReal (ydK4 H Y Z h)) := by
  refine setLIntegral_congr_fun measurableSet_Icc fun H _ => ?_
  -- the integrand `g (h, Y, Z) = φ (H, Y, Z) * K` is jointly measurable
  have hK : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (ydK4 H p.2.1 p.2.2 p.1)) := by
    have := yd_K4_measurable.comp
      (show Measurable (fun p : ℝ × ℝ × ℝ => (H, p.2.1, p.2.2, p.1)) by fun_prop)
    exact ENNReal.measurable_ofReal.comp this
  have hg : Measurable (fun p : ℝ × ℝ × ℝ =>
      φ (H, p.2.1, p.2.2) * ENNReal.ofReal (ydK4 H p.2.1 p.2.2 p.1)) :=
    (hφ.comp (show Measurable (fun p : ℝ × ℝ × ℝ => (H, p.2.1, p.2.2)) by fun_prop)).mul hK
  -- reassociated versions for `lintegral_prod_right'`
  have hg1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      φ (H, q.1.2, q.2) * ENNReal.ofReal (ydK4 H q.1.2 q.2 q.1.1)) :=
    hg.comp (show Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)) by fun_prop)
  have hZ : Measurable (fun q : ℝ × ℝ => ∫⁻ Z, φ (H, q.2, Z) *
      ENNReal.ofReal (ydK4 H q.2 Z q.1)) := hg1.lintegral_prod_right'
  have hZ' : ∀ Y : ℝ, Measurable (fun q : ℝ × ℝ =>
      φ (H, Y, q.2) * ENNReal.ofReal (ydK4 H Y q.2 q.1)) := fun Y =>
    hg.comp (show Measurable (fun q : ℝ × ℝ => (q.1, Y, q.2)) by fun_prop)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_left_comm _ (ENNReal.ofReal (1 / H))]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [lintegral_lintegral_swap hZ.aemeasurable]
  refine lintegral_congr fun Y => ?_
  rw [lintegral_lintegral_swap (hZ' Y).aemeasurable]
  refine lintegral_congr fun Z => ?_
  have hm : Measurable (fun h : ℝ => ENNReal.ofReal (ydK4 H Y Z h)) := by
    have h1 : Measurable (fun h : ℝ => ydK4 H Y Z h) :=
      yd_K4_measurable.comp (f := fun h : ℝ => (H, Y, Z, h)) (by fun_prop)
    exact ENNReal.measurable_ofReal.comp h1
  exact lintegral_const_mul (φ (H, Y, Z)) hm

/-- The balanced four-time density on `1 ≤ H ≤ 2` is at most `2 W(s)`. -/
theorem yd_four_density' (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, φ (yeF yeEps4 x) ≤
      ENNReal.ofReal 2 * ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, φ y * yeW (yeS y) := by
  have hG : Measurable (fun y : ℝ × ℝ × ℝ => φ y * yeW (yeS y)) :=
    hφ.mul (yd_W_measurable'.comp yd_yeS_measurable)
  -- the set integral is the iterated integral over `Icc 1 2 × ℝ × ℝ`
  have hset : ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, φ y * yeW (yeS y) =
      ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ Y, ∫⁻ Z, φ (H, Y, Z) * yeW (yeS (H, Y, Z)) := by
    have hS : {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2} = Icc (1 : ℝ) 2 ×ˢ (univ : Set (ℝ × ℝ)) := by
      ext y; simp [Set.mem_prod, Set.mem_Icc]
    rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun H => ?_
    rw [Measure.volume_eq_prod, lintegral_prod]
    exact (hG.comp (by fun_prop : Measurable (fun q : ℝ × ℝ => (H, q.1, q.2)))).aemeasurable
  rw [hset]
  calc ∫⁻ x in {x : Fin 4 → ℝ | 1 ≤ yeH4 x ∧ yeH4 x ≤ 2}, φ (yeF yeEps4 x)
      ≤ _ := yd_four_kernel φ hφ
    _ = _ := yd_four_swap φ hφ
    _ ≤ ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ Y, ∫⁻ Z,
          ENNReal.ofReal 2 * (φ (H, Y, Z) * yeW (yeS (H, Y, Z))) := by
        refine setLIntegral_mono' measurableSet_Icc fun H hH => ?_
        refine lintegral_mono fun Y => lintegral_mono fun Z => ?_
        have hH0 : (0 : ℝ) < H := by linarith [hH.1]
        rw [yd_zsub H Y Z hH0, mul_left_comm]
        gcongr
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h1 : (1 : ℝ) ≤ H ^ 2 := by nlinarith [hH.1]
        calc Real.sqrt 2 / H ^ 2 ≤ Real.sqrt 2 := div_le_self (Real.sqrt_nonneg _) h1
          _ ≤ 2 := h2
    _ = ENNReal.ofReal 2 * ∫⁻ H in Icc (1 : ℝ) 2, ∫⁻ Y, ∫⁻ Z,
          φ (H, Y, Z) * yeW (yeS (H, Y, Z)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end GwExponent.Algebra
