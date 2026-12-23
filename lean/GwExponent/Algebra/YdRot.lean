-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdShell

/-!
# Part Yd, package YdRot: the rotation bound (copy of `TripleDensity.lean`)

Statement: for `a ≠ 0` in `ℝ³` and any constant `c`,
`∫∫∫ F(⟨a, v⟩, |v|²/2 + c) dv ≤ (2π/|a|) ∫∫ F(y, z) dy dz`.
Source: `GwExponent/Footprint/TripleDensity.lean` lines 193-300 (private `rot_bound`, proved; it already allows an
arbitrary translation `c` of the last coordinate, which is all that `yd_surface_triple` needs).

Proof plan: copy the proof VERBATIM from lines 201-300 (keep `set_option maxHeartbeats 1000000 in`), renaming
`norm3_sq_coord`, `inner3_coord`, `coord3_measurePreserving`, `shell_integral` to their `yd_` versions (YdShell).
Key steps there: a reflection `R` with `R a = |a| e₀` (`Submodule.reflection_sub`), `R.measurePreserving`, the
shell integral in the plane `e₀^⊥`, translation invariance (`lintegral_add_right_eq_self`) and the scaling
`Real.map_volume_mul_left`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

set_option maxHeartbeats 1000000 in
/-- Rotation bound: the triple integral of `F(⟨a, v⟩, |v|²/2 + c)` is at most `2π/|a|` times `∫∫ F`. -/
theorem yd_rot_bound (a0 a1 a2 c : ℝ) (hpos : 0 < a0 ^ 2 + a1 ^ 2 + a2 ^ 2)
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, F (a0 * v0 + a1 * v1 + a2 * v2, (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) / 2 + c) ≤
      ENNReal.ofReal (2 * Real.pi / Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2)) *
        ∫⁻ y, ∫⁻ z, F (y, z) := by
  set r := Real.sqrt (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a0, a1, a2] with ha_def
  have ha0 : a.ofLp 0 = a0 := by simp [a]
  have ha1 : a.ofLp 1 = a1 := by simp [a]
  have ha2 : a.ofLp 2 = a2 := by simp [a]
  have hnormA : ‖a‖ = r := by
    have h2 : ‖a‖ ^ 2 = r ^ 2 := by
      rw [yd_norm3_sq_coord, ha0, ha1, ha2, hr_def, Real.sq_sqrt hpos.le]
    have hn : 0 ≤ ‖a‖ := norm_nonneg a
    nlinarith [sq_nonneg (‖a‖ - r), sq_nonneg (‖a‖ + r)]
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he_def
  have hnorm_e : ‖e‖ = 1 := by
    rw [he_def, EuclideanSpace.norm_eq]; simp
  have hnorm : ‖a‖ = ‖r • e‖ := by
    rw [norm_smul, hnorm_e, hnormA, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  obtain ⟨R, hRa⟩ : ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      R a = r • e :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  have hRa0 : (R a).ofLp 0 = r := by rw [hRa]; simp [he_def]
  have hRa1 : (R a).ofLp 1 = 0 := by rw [hRa]; simp [he_def]
  have hRa2 : (R a).ofLp 2 = 0 := by rw [hRa]; simp [he_def]
  have hkey1 : ∀ v : EuclideanSpace ℝ (Fin 3),
      a0 * v.ofLp 0 + a1 * v.ofLp 1 + a2 * v.ofLp 2 = r * (R v).ofLp 0 := by
    intro v
    have h := R.inner_map_map a v
    rw [yd_inner3_coord, yd_inner3_coord, hRa0, hRa1, hRa2, ha0, ha1, ha2] at h
    linarith
  have hkey2 : ∀ v : EuclideanSpace ℝ (Fin 3),
      v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 =
        (R v).ofLp 0 ^ 2 + (R v).ofLp 1 ^ 2 + (R v).ofLp 2 ^ 2 := by
    intro v
    rw [← yd_norm3_sq_coord, ← yd_norm3_sq_coord, R.norm_map]
  -- the function on ℝ × (ℝ × ℝ) and its pullback
  have hG' : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      F (r * p.1, p.1 ^ 2 / 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c)) := by
    apply hF.comp; fun_prop
  have hΦ' : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      F (a0 * p.1 + a1 * p.2.1 + a2 * p.2.2, (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c)) := by
    apply hF.comp; fun_prop
  have step0 : ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, F (a0 * v0 + a1 * v1 + a2 * v2, (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) / 2 + c)
      = ∫⁻ p : ℝ × (ℝ × ℝ), F (a0 * p.1 + a1 * p.2.1 + a2 * p.2.2, (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod _ hΦ'.aemeasurable]
    refine lintegral_congr fun v0 => ?_
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by fun_prop)]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin 3),
      F (a0 * (WithLp.ofLp u) 0 + a1 * (WithLp.ofLp u) 1 + a2 * (WithLp.ofLp u) 2,
        (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c) =
      F (r * (R u).ofLp 0, (R u).ofLp 0 ^ 2 / 2 + ((R u).ofLp 1 ^ 2 + (R u).ofLp 2 ^ 2) / 2 + c) := by
    intro u
    rw [hkey1 u]
    congr 1
    have h2 := hkey2 u
    ext
    · rfl
    · simp only
      linarith
  have hG'M : Measurable (fun u : EuclideanSpace ℝ (Fin 3) =>
      F (r * (u.ofLp 0), u.ofLp 0 ^ 2 / 2 + (u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c)) := by
    apply hF.comp; fun_prop
  have hshell : ∀ x : ℝ, ∫⁻ w : ℝ × ℝ, F (r * x, x ^ 2 / 2 + (w.1 ^ 2 + w.2 ^ 2) / 2 + c) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi 0, F (r * x, x ^ 2 / 2 + s + c) := by
    intro x
    exact yd_shell_integral (fun s => F (r * x, x ^ 2 / 2 + s + c))
      (hF.comp (by fun_prop))
  have htrans : ∀ x : ℝ, ∫⁻ s, F (r * x, x ^ 2 / 2 + s + c) = ∫⁻ z, F (r * x, z) := by
    intro x
    have h := lintegral_add_right_eq_self (μ := volume) (fun z => F (r * x, z)) (x ^ 2 / 2 + c)
    refine (lintegral_congr fun s => ?_).trans h
    rw [show x ^ 2 / 2 + s + c = s + (x ^ 2 / 2 + c) by ring]
  have hg : Measurable (fun y : ℝ => ∫⁻ z, F (y, z)) := hF.lintegral_prod_right'
  have hscale : ∫⁻ x, ∫⁻ z, F (r * x, z) = ENNReal.ofReal |r⁻¹| * ∫⁻ y, ∫⁻ z, F (y, z) := by
    have h := lintegral_map (μ := volume) (f := fun y : ℝ => ∫⁻ z, F (y, z))
      (g := fun x : ℝ => r * x) hg (measurable_const_mul r)
    rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure] at h
    rw [← h]
    simp [smul_eq_mul]
  calc ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, F (a0 * v0 + a1 * v1 + a2 * v2, (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) / 2 + c)
      = ∫⁻ p : ℝ × (ℝ × ℝ), F (a0 * p.1 + a1 * p.2.1 + a2 * p.2.2, (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c) := step0
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin 3), F (a0 * (WithLp.ofLp u) 0 + a1 * (WithLp.ofLp u) 1 + a2 * (WithLp.ofLp u) 2,
        (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c) := (yd_coord3_measurePreserving.lintegral_comp hΦ').symm
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin 3), F (r * (R u).ofLp 0, (R u).ofLp 0 ^ 2 / 2 + ((R u).ofLp 1 ^ 2 + (R u).ofLp 2 ^ 2) / 2 + c) :=
        lintegral_congr hpt
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin 3), F (r * u.ofLp 0, u.ofLp 0 ^ 2 / 2 + (u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c) :=
        R.measurePreserving.lintegral_comp hG'M
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), F (r * p.1, p.1 ^ 2 / 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c) :=
        yd_coord3_measurePreserving.lintegral_comp hG'
    _ = ∫⁻ x, ∫⁻ w : ℝ × ℝ, F (r * x, x ^ 2 / 2 + (w.1 ^ 2 + w.2 ^ 2) / 2 + c) :=
        lintegral_prod _ hG'.aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, F (r * x, z) := by
        refine lintegral_mono fun x => ?_
        rw [hshell x, ← htrans x]
        exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral (Ioi (0:ℝ)) _) (by positivity)
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ x, ∫⁻ z, F (r * x, z) :=
        lintegral_const_mul _ (hg.comp (measurable_const_mul r))
    _ = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal |r⁻¹| * ∫⁻ y, ∫⁻ z, F (y, z)) := by
        rw [hscale]
    _ = ENNReal.ofReal (2 * Real.pi / r) * ∫⁻ y, ∫⁻ z, F (y, z) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 hr)]
        congr 2

end GwExponent.Algebra
