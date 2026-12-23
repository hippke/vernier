-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: the coordinates `(s, H, v)` on `{1 ≤ H ≤ 2}`

Source: EXTENSION.md sect. C, third paragraph: "Use coordinates `(H, v, s)` with `Y = Hv`, `Z = Hv²/2 + sH³`, so the
Jacobian is `H⁴ ≍ 1`." Here with the order `(s, (H, v))`.

* `yh_map_fst`, `yh_map_yeS`: `(yhMap p).1 = H` and `yeS (yhMap p) = s` for `H ≠ 0`. Plan: `unfold yhMap yhSurf yeSurf yeS`,
  `field_simp`, `ring`.
* `yh_lint_affine`: `∫⁻ s, ψ(c + a s) ds = |a|⁻¹ ∫⁻ ψ` for `a ≠ 0`. Plan: `Real.map_volume_mul_left ha`
  (`Measure.map (a * ·) volume = ofReal |a⁻¹| • volume`), `lintegral_map` (measurability of `ψ (c + ·)`),
  `lintegral_smul_measure`, translation invariance `lintegral_add_left_eq_self`.
* `yh_coords` (exact change of variables). Plan: `volume` on `ℝ × ℝ × ℝ` is `volume.prod (volume.prod volume)`
  (`Measure.volume_eq_prod`), and `{1 ≤ y.1 ≤ 2} = Set.Icc 1 2 ×ˢ univ`, `yhD = univ ×ˢ (Set.Icc 1 2 ×ˢ univ)`
  (`Set.ext`), `Measure.prod_restrict`, `Measure.restrict_univ`; left side `= ∫_{H ∈ [1,2]} ∫_Y ∫_Z Φ(H,Y,Z)`
  (`lintegral_prod` twice, measurability from `hΦ`); right side `= ∫_s ∫_{H ∈ [1,2]} ∫_v H⁴ Φ(H, Hv, Hv²/2 + sH³)`; move `s`
  innermost with `lintegral_lintegral_swap` (twice); at fixed `H ∈ [1, 2]`, `v`: `yh_lint_affine` with `a = H³`,
  `c = Hv²/2` gives `H⁴ · H⁻³ ∫_Z Φ(H, Hv, Z)`; then `yh_lint_affine` in `v` with `a = H`, `c = 0` gives
  `H · H⁻¹ ∫_Y ∫_Z Φ(H, Y, Z)` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.mul_inv_cancel`). Use
  `setLIntegral_congr_fun` on `Set.Icc 1 2` for the `H`-dependent identities.
* `yh_coords_le`: `∫_{yhD} Φ ∘ yhMap ≤ ∫_{yhD} H⁴ Φ ∘ yhMap = ∫_{1 ≤ y.1 ≤ 2} Φ ≤ ∫ Φ` (`setLIntegral_mono`, `1 ≤ H⁴` on
  `yhD`, `setLIntegral_le_lintegral`).
* `yh_coords_ge`: `H⁴ ≤ 16` on `yhD`, `lintegral_const_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_map_fst (p : ℝ × (ℝ × ℝ)) : (yhMap p).1 = p.2.1 := by
  simp [yhMap, yhSurf, yeSurf]

theorem yh_map_yeS (p : ℝ × (ℝ × ℝ)) (hp : p.2.1 ≠ 0) : yeS (yhMap p) = p.1 := by
  obtain ⟨s, H, v⟩ := p
  simp only at hp
  simp only [yeS, yhMap, yhSurf, yeSurf]
  field_simp
  ring

theorem yh_lint_affine (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) (a c : ℝ) (ha : a ≠ 0) :
    ∫⁻ s, ψ (c + a * s) = ENNReal.ofReal (|a|⁻¹) * ∫⁻ z, ψ z := by
  have h1 : Measurable (fun z : ℝ => ψ (c + z)) := hψ.comp (measurable_const_add c)
  have h2 : ∫⁻ s, ψ (c + a * s) = ∫⁻ s, (fun z => ψ (c + z)) (a * s) := rfl
  rw [h2, ← lintegral_map h1 (measurable_const_mul a), Real.map_volume_mul_left ha,
    lintegral_smul_measure, lintegral_add_left_eq_self (fun z => ψ z) c]
  simp [smul_eq_mul]

/-- `yhMap` is continuous, hence measurable. -/
private lemma yhMap_measurable : Measurable yhMap := by
  unfold yhMap yhSurf yeSurf
  fun_prop

/-- `yhQ` as a product set. -/
private lemma yhQ_eq : yhQ = Set.Icc (1:ℝ) 2 ×ˢ (Set.univ : Set ℝ) := by
  ext q; simp [yhQ]

/-- `yhD` as a product set. -/
private lemma yhD_eq : yhD = Set.univ ×ˢ (Set.Icc (1:ℝ) 2 ×ˢ (Set.univ : Set ℝ)) := by
  simp [yhD, yhQ_eq]

/-- The strip `{1 ≤ y.1 ≤ 2}` as a product set. -/
private lemma S_eq : {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2} =
    Set.Icc (1:ℝ) 2 ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
  ext y; simp

/-- Left side as an iterated integral. -/
private lemma lhs_iter (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, Φ y =
      ∫⁻ H in Set.Icc (1:ℝ) 2, ∫⁻ Y, ∫⁻ Z, Φ (H, Y, Z) := by
  rw [S_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hΦ.aemeasurable]
  congr 1
  ext H
  rw [Measure.volume_eq_prod, lintegral_prod (fun y => Φ (H, y))
    (hΦ.comp measurable_prodMk_left).aemeasurable]

/-- Fixed `(H, v)` with `H > 0`: the `s`-integral is an affine substitution in `z = Hv²/2 + s H³`. -/
private lemma s_integral (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) (H v : ℝ) (hH : 0 < H) :
    ∫⁻ s, ENNReal.ofReal (H ^ 4) * Φ (yhMap (s, (H, v))) =
      ENNReal.ofReal H * ∫⁻ z, Φ (H, H * v, z) := by
  have hψ : Measurable fun z : ℝ => Φ (H, H * v, z) := hΦ.comp (by fun_prop)
  have h1 : ∀ s : ℝ, Φ (yhMap (s, (H, v))) = Φ (H, H * v, H * v ^ 2 / 2 + H ^ 3 * s) := by
    intro s
    simp only [yhMap, yhSurf, yeSurf]
    congr 3
    ring
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun s : ℝ => Φ (H, H * v, H * v ^ 2 / 2 + H ^ 3 * s)) ,
    yh_lint_affine (fun z => Φ (H, H * v, z)) hψ _ _ (by positivity)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by positivity)]
  congr 1
  field_simp

/-- Fixed `H > 0`: the `v`-integral. -/
private lemma v_integral (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) (H : ℝ) (hH : 0 < H) :
    ∫⁻ v, ENNReal.ofReal H * ∫⁻ z, Φ (H, H * v, z) = ∫⁻ Y, ∫⁻ z, Φ (H, Y, z) := by
  have hψ : Measurable fun Y : ℝ => ∫⁻ z, Φ (H, Y, z) :=
    (hΦ.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (H, p.1, p.2))).lintegral_prod_right'
  have := yh_lint_affine (fun Y => ∫⁻ z, Φ (H, Y, z)) hψ H 0 hH.ne'
  simp only [zero_add] at this
  have hm : Measurable fun v : ℝ => ∫⁻ z, Φ (H, H * v, z) := hψ.comp (measurable_const_mul H)
  rw [lintegral_const_mul _ hm, this, ← mul_assoc,
    ← ENNReal.ofReal_mul hH.le, abs_of_pos hH, mul_inv_cancel₀ hH.ne']
  simp

/-- The exact change of variables `y = yhMap (s, H, v)`, Jacobian `H⁴`. -/
theorem yh_coords (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, Φ y =
      ∫⁻ p in yhD, ENNReal.ofReal (p.2.1 ^ 4) * Φ (yhMap p) := by
  have hF : Measurable (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (p.2.1 ^ 4) * Φ (yhMap p)) := by
    refine Measurable.mul ?_ (hΦ.comp yhMap_measurable)
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hm : volume.restrict yhD = volume.prod ((volume.restrict (Set.Icc (1:ℝ) 2)).prod volume) := by
    rw [yhD_eq, Measure.volume_eq_prod, Measure.volume_eq_prod,
      ← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [lhs_iter Φ hΦ, hm, lintegral_prod _ hF.aemeasurable]
  have hF' : Measurable (Function.uncurry fun (s : ℝ) (q : ℝ × ℝ) =>
      ENNReal.ofReal (q.1 ^ 4) * Φ (yhMap (s, q))) := hF
  rw [lintegral_lintegral_swap hF'.aemeasurable]
  have hG : Measurable fun q : ℝ × ℝ => ∫⁻ s, ENNReal.ofReal (q.1 ^ 4) * Φ (yhMap (s, q)) :=
    hF'.lintegral_prod_left'
  rw [lintegral_prod _ hG.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Icc (fun H hH => ?_)
  have hH0 : 0 < H := by linarith [hH.1]
  simp_rw [s_integral Φ hΦ _ _ hH0]
  rw [v_integral Φ hΦ H hH0]

/-- On `yhD` we have `1 ≤ H` and `H ≤ 2`, so `1 ≤ H⁴ ≤ 16`. -/
private lemma H4_bounds {p : ℝ × (ℝ × ℝ)} (hp : p ∈ yhD) :
    1 ≤ ENNReal.ofReal (p.2.1 ^ 4) ∧ ENNReal.ofReal (p.2.1 ^ 4) ≤ 16 := by
  obtain ⟨-, h1, h2⟩ := hp
  have h0 : (0:ℝ) ≤ p.2.1 := by linarith
  constructor
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ h1)
  · have : p.2.1 ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0 h2 4
    calc ENNReal.ofReal (p.2.1 ^ 4) ≤ ENNReal.ofReal 16 :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = 16 := by norm_num

/-- `yhD` is measurable. -/
private lemma yhD_meas : MeasurableSet yhD := by
  rw [yhD_eq]
  exact MeasurableSet.univ.prod (measurableSet_Icc.prod MeasurableSet.univ)

theorem yh_coords_le (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ p in yhD, Φ (yhMap p) ≤ ∫⁻ y, Φ y := by
  calc ∫⁻ p in yhD, Φ (yhMap p)
      ≤ ∫⁻ p in yhD, ENNReal.ofReal (p.2.1 ^ 4) * Φ (yhMap p) := by
        refine setLIntegral_mono ?_ (fun p hp => ?_)
        · exact Measurable.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
            (hΦ.comp yhMap_measurable)
        · calc Φ (yhMap p) = 1 * Φ (yhMap p) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_left (H4_bounds hp).1 _
    _ = ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, Φ y := (yh_coords Φ hΦ).symm
    _ ≤ ∫⁻ y, Φ y := setLIntegral_le_lintegral _ _

theorem yh_coords_ge (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ y in {y : ℝ × ℝ × ℝ | 1 ≤ y.1 ∧ y.1 ≤ 2}, Φ y ≤ 16 * ∫⁻ p in yhD, Φ (yhMap p) := by
  have h16 : ∫⁻ p in yhD, 16 * Φ (yhMap p) = 16 * ∫⁻ p in yhD, Φ (yhMap p) :=
    lintegral_const_mul (f := fun p => Φ (yhMap p)) 16 (hΦ.comp yhMap_measurable)
  rw [yh_coords Φ hΦ, ← h16]
  refine setLIntegral_mono (Measurable.const_mul (hΦ.comp yhMap_measurable) _) (fun p hp => ?_)
  exact mul_le_mul_left (H4_bounds hp).2 _
end GwExponent.Algebra
