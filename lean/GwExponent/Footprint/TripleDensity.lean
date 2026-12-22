-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs

/-!
# The triple convolution of the cubic time-difference measure has density at most 4π²

Let `μ` be the image of Lebesgue measure on
`{(h, m) : h > 0}` under `cubicP`. Then `μ * μ * μ ≤ 4π² · Lebesgue` on `ℝ³`, stated for nonnegative
test functions.

Proof. Fix `h₁, h₂, h₃ > 0`, `H = ∑ hᵢ`. Substitute `vᵢ = √hᵢ mᵢ` (`dm = dv / √(h₁h₂h₃)`). The second
coordinate of the sum is `∑ √hᵢ vᵢ = √H ⟨v, e⟩` with the unit vector `e = (√hᵢ)/√H`, the third is
`|v|²/2 + ∑ hᵢ³/24`. Split `v = y e + w`, `w ⊥ e` (a rotation of `ℝ³`): the image of `dy` under
`y ↦ √H y` has density `1/√H`; the image of Lebesgue measure on the plane `w ∈ e^⊥` under `|w|²/2`
has density `2π` on `(0, ∞)` (polar coordinates); the remaining dependence is a translation. So for
fixed `h` the inner integral over `m₁ m₂ m₃` is at most
`2π / (√H √(h₁h₂h₃)) ∫∫ f(H, Y, Z) dY dZ`. Finally, with `H` as a variable replacing `h₃`,
`∫∫_{h₁,h₂>0, h₁+h₂<H} dh₁ dh₂ / √(h₁ h₂ (H-h₁-h₂)) = 2π √H` (Dirichlet integral
`Γ(1/2)³/Γ(3/2)`, e.g. via the substitution `hᵢ = H sᵢ` and Beta integrals, Mathlib
`Complex.betaIntegral` / `integral_rpow_mul_rpow...`), giving the constant `4π²`.
-/

open MeasureTheory
open scoped ENNReal
open Set

namespace GwExponent

section Helpers

/-- A monotone-derivative fundamental theorem: the lintegral of a nonnegative derivative. -/
private lemma nonneg_ftc_lintegral {a b : ℝ} (hab : a ≤ b) {F f' : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f' x) = ENNReal.ofReal (F b - F a) := by
  have hint : IntegrableOn f' (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  have hII : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hII
  have hIoo : IntegrableOn f' (Ioo a b) := hint.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f' :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => hpos x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hIoo hnn, ← h1,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The arcsine integral: `∫_0^L dt / √(t (L - t)) = π`. -/
private lemma arcsine_lintegral {L : ℝ} (hL : 0 < L) :
    ∫⁻ t in Ioo 0 L, ENNReal.ofReal (1 / Real.sqrt (t * (L - t))) = ENNReal.ofReal Real.pi := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L))) (Icc 0 L) :=
    (Continuous.continuousOn (by fun_prop))
  have hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L)))
      (1 / Real.sqrt (x * (L - x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxL : x < L := hx.2
    have ha_pos : 0 < Real.sqrt (x / L) := Real.sqrt_pos.2 (div_pos hx0 hL)
    have ha2 : Real.sqrt (x / L) ^ 2 = x / L := Real.sq_sqrt (div_nonneg hx0.le hL.le)
    have ha_lt : Real.sqrt (x / L) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hL]; exact hxL
    have hs_pos : 0 < Real.sqrt (1 - Real.sqrt (x / L) ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith)
    have hs2 : Real.sqrt (1 - Real.sqrt (x / L) ^ 2) ^ 2 = 1 - Real.sqrt (x / L) ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    have hd1 : HasDerivAt (fun t : ℝ => t / L) (1 / L) x := by
      simpa using (hasDerivAt_id x).div_const L
    have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (t / L))
        ((1 / L) / (2 * Real.sqrt (x / L))) x := hd1.sqrt (div_pos hx0 hL).ne'
    have hd3 := (Real.hasDerivAt_arcsin (x := Real.sqrt (x / L)) (by linarith) (by linarith)).comp x hd2
    have hd4 : HasDerivAt (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L)))
        (2 * (1 / Real.sqrt (1 - Real.sqrt (x / L) ^ 2) * ((1 / L) / (2 * Real.sqrt (x / L))))) x :=
      hd3.const_mul 2
    convert hd4 using 1
    have hprod : Real.sqrt (x * (L - x)) = L * Real.sqrt (x / L) * Real.sqrt (1 - Real.sqrt (x / L) ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hL.le ha_pos.le) (Real.sqrt_nonneg _))]
      congr 1
      rw [mul_pow, mul_pow, hs2, ha2]
      field_simp
    rw [hprod]
    field_simp
  have hpos : ∀ x ∈ Ioo 0 L, 0 ≤ 1 / Real.sqrt (x * (L - x)) := fun x _ => by positivity
  have h := nonneg_ftc_lintegral hL.le hcont hderiv hpos
  rw [h]
  congr 1
  simp [div_self hL.ne', Real.arcsin_one]
  ring

/-- `∫_0^H dt / √t = 2 √H`. -/
private lemma inv_sqrt_lintegral {H : ℝ} (hH : 0 < H) :
    ∫⁻ t in Ioo 0 H, ENNReal.ofReal (1 / Real.sqrt t) = ENNReal.ofReal (2 * Real.sqrt H) := by
  have h := nonneg_ftc_lintegral hH.le (F := fun t => 2 * Real.sqrt t)
    (f' := fun t => 1 / Real.sqrt t) (Real.continuous_sqrt.const_mul 2).continuousOn
    (fun x hx => by
      have := (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).const_mul 2
      convert this using 1
      have : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
      field_simp)
    (fun x hx => by have : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1; positivity)
  rw [h]
  simp

/-- The image of `r ↦ r²/2` on `(0, ∞)` is `(0, ∞)`. -/
private lemma shell_image : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [mem_Ioi] at hr ⊢
    positivity
  · intro hy
    simp only [mem_Ioi] at hy
    refine ⟨Real.sqrt (2 * y), Real.sqrt_pos.2 (by linarith), ?_⟩
    simp only
    rw [Real.sq_sqrt (by linarith)]
    ring


/-- Coordinates of the inner product on `ℝ³` (Euclidean). -/
private lemma inner3_coord (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Squared norm on `ℝ³` in coordinates. -/
private lemma norm3_sq_coord (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The coordinate map `ℝ³ → ℝ × (ℝ × ℝ)` is measure preserving. -/
private lemma coord3_measurePreserving :
    MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) => (u.ofLp 0, (u.ofLp 1, u.ofLp 2)))
      volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) => u.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext u
  simp [Function.comp, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  exact ⟨rfl, rfl⟩


/-- The planar shell integral: `∫_{ℝ²} K(|w|²/2) dw = 2π ∫_{s>0} K(s) ds`. -/
private lemma shell_integral (K : ℝ → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ w : ℝ × ℝ, K ((w.1 ^ 2 + w.2 ^ 2) / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi 0, K s := by
  have key := lintegral_comp_polarCoord_symm (fun w : ℝ × ℝ => K ((w.1 ^ 2 + w.2 ^ 2) / 2))
  have hsymm : ∀ p : ℝ × ℝ, ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) / 2 = p.1 ^ 2 / 2 := by
    intro p
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]
  have step : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      K ((((polarCoord.symm p : ℝ × ℝ)).1 ^ 2 + ((polarCoord.symm p : ℝ × ℝ)).2 ^ 2) / 2) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * K (p.1 ^ 2 / 2) := by
    refine lintegral_congr fun p => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [hsymm p]
  rw [← key, step, polarCoord_target, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * K (p.1 ^ 2 / 2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    apply Measurable.aemeasurable
    fun_prop
  rw [lintegral_prod _ hmeas]
  have inner : ∀ x : ℝ, ∫⁻ y in Ioo (-Real.pi) Real.pi, ENNReal.ofReal x * K (x ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal x * K (x ^ 2 / 2)) := by
    intro x
    rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    ring
  simp only [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hf' : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 / 2) x (Ioi 0) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 2).hasDerivWithinAt (s := Ioi 0)
    convert h using 1
    norm_num
  have hinj : Set.InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only at hab
    have h2 : (a - b) * (a + b) = 0 := by linear_combination 2 * hab
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ))
    (f := fun r : ℝ => r ^ 2 / 2) (f' := fun r : ℝ => r) measurableSet_Ioi hf' hinj K
  rw [shell_image] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [mem_Ioi] at hx
  rw [abs_of_pos hx]

set_option maxHeartbeats 1000000 in
/-- Rotation bound: after the orthogonal change of variables `v ↦ R v` with `R a = |a| e₀`, the
triple integral of `F(⟨a, v⟩, |v|²/2 + c)` is at most `2π/|a|` times the integral of `F` over `ℝ²`. -/
private lemma rot_bound (a0 a1 a2 c : ℝ) (hpos : 0 < a0 ^ 2 + a1 ^ 2 + a2 ^ 2)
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
      rw [norm3_sq_coord, ha0, ha1, ha2, hr_def, Real.sq_sqrt hpos.le]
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
    rw [inner3_coord, inner3_coord, hRa0, hRa1, hRa2, ha0, ha1, ha2] at h
    linarith
  have hkey2 : ∀ v : EuclideanSpace ℝ (Fin 3),
      v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 =
        (R v).ofLp 0 ^ 2 + (R v).ofLp 1 ^ 2 + (R v).ofLp 2 ^ 2 := by
    intro v
    rw [← norm3_sq_coord, ← norm3_sq_coord, R.norm_map]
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
    exact shell_integral (fun s => F (r * x, x ^ 2 / 2 + s + c))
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
        (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c) := (coord3_measurePreserving.lintegral_comp hΦ').symm
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin 3), F (r * (R u).ofLp 0, (R u).ofLp 0 ^ 2 / 2 + ((R u).ofLp 1 ^ 2 + (R u).ofLp 2 ^ 2) / 2 + c) :=
        lintegral_congr hpt
    _ = ∫⁻ u : EuclideanSpace ℝ (Fin 3), F (r * u.ofLp 0, u.ofLp 0 ^ 2 / 2 + (u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2) / 2 + c) :=
        R.measurePreserving.lintegral_comp hG'M
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), F (r * p.1, p.1 ^ 2 / 2 + (p.2.1 ^ 2 + p.2.2 ^ 2) / 2 + c) :=
        coord3_measurePreserving.lintegral_comp hG'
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

/-- The kernel `t ↦ 1/√t` on `t > 0`, extended by zero. -/
private noncomputable def kap (t : ℝ) : ℝ≥0∞ :=
  (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.sqrt t)⁻¹) t

/-- The kernel `kap` is measurable. -/
private lemma kap_measurable : Measurable kap := by
  unfold kap
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

/-- The kernel `kap` is finite. -/
private lemma kap_ne_top (t : ℝ) : kap t ≠ ⊤ := by
  unfold kap
  by_cases h : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h]; exact ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top

/-- The kernel `kap` vanishes off `(0, ∞)`. -/
private lemma kap_eq_zero {t : ℝ} (h : t ≤ 0) : kap t = 0 := by
  unfold kap
  rw [indicator_of_notMem (by simpa using h)]

/-- The kernel `kap` on `(0, ∞)` is `1/√t`. -/
private lemma kap_of_pos {t : ℝ} (h : 0 < t) : kap t = ENNReal.ofReal (Real.sqrt t)⁻¹ := by
  unfold kap
  rw [indicator_of_mem (by simpa using h)]

/-- Scaling of Lebesgue measure on `ℝ`: `∫ G(c m) dm = c⁻¹ ∫ G`. -/
private lemma scale1 {c : ℝ} (hc : 0 < c) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ m, G (c * m) = ENNReal.ofReal c⁻¹ * ∫⁻ v, G v := by
  have h := lintegral_map (μ := volume) (f := G) (g := fun m : ℝ => c * m) hG
    (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc),
    smul_eq_mul] at h
  exact h.symm

/-- The convolution of the kernel with itself is the constant `π` on `L > 0`. -/
private lemma kap_convolution (L : ℝ) :
    ∫⁻ t, kap t * kap (L - t) = (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) L := by
  by_cases hL : 0 < L
  · rw [indicator_of_mem (by simpa using hL)]
    have hpt : ∀ t, kap t * kap (L - t) = (Ioo 0 L).indicator
        (fun t => ENNReal.ofReal (1 / Real.sqrt (t * (L - t)))) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 L
      · rw [indicator_of_mem ht, kap_of_pos ht.1, kap_of_pos (by linarith [ht.2])]
        rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul ht.1.le, one_div, mul_inv]
      · rw [indicator_of_notMem ht]
        rcases le_or_gt t 0 with h1 | h1
        · rw [kap_eq_zero h1, zero_mul]
        · have h2 : L - t ≤ 0 := by
            by_contra hc
            rw [not_le] at hc
            exact ht ⟨h1, by linarith⟩
          rw [kap_eq_zero h2, mul_zero]
    simp_rw [hpt]
    rw [lintegral_indicator measurableSet_Ioo, arcsine_lintegral hL]
  · rw [indicator_of_notMem (by simpa using hL)]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    have hL' : L ≤ 0 := not_lt.1 hL
    rcases le_or_gt t 0 with h1 | h1
    · rw [kap_eq_zero h1, zero_mul]
    · rw [kap_eq_zero (show L - t ≤ 0 by linarith), mul_zero]


/-- Inner Dirichlet integral: the kernel convolved with itself, integrated against `kap h0`. -/
private lemma J_eq (H : ℝ) :
    ∫⁻ h0, ∫⁻ h1, kap h0 * kap h1 * kap (H - h0 - h1) =
      ENNReal.ofReal (2 * Real.pi * Real.sqrt H) := by
  have inner : ∀ h0 : ℝ, ∫⁻ h1, kap h0 * kap h1 * kap (H - h0 - h1) =
      kap h0 * (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) (H - h0) := by
    intro h0
    rw [← kap_convolution (H - h0), ← lintegral_const_mul' _ _ (kap_ne_top h0)]
    refine lintegral_congr fun h1 => ?_
    ring
  simp_rw [inner]
  rcases le_or_gt H 0 with hH | hH
  · rw [Real.sqrt_eq_zero'.2 hH, mul_zero, ENNReal.ofReal_zero]
    refine (lintegral_congr fun h0 => ?_).trans lintegral_zero
    rcases le_or_gt h0 0 with h1 | h1
    · rw [kap_eq_zero h1, zero_mul]
    · rw [indicator_of_notMem (show H - h0 ∉ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith),
        mul_zero]
  · have hpt : ∀ t : ℝ, kap t * (Ioi (0 : ℝ)).indicator (fun _ => ENNReal.ofReal Real.pi) (H - t) =
        (Ioo 0 H).indicator (fun t => ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.sqrt t)⁻¹) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 H
      · rw [indicator_of_mem ht, kap_of_pos ht.1,
          indicator_of_mem (show H - t ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith [ht.2])]
        ring
      · rw [indicator_of_notMem ht]
        rcases le_or_gt t 0 with h1 | h1
        · rw [kap_eq_zero h1, zero_mul]
        · have h2 : ¬ (H - t ∈ Ioi (0 : ℝ)) := by
            intro hc
            simp only [mem_Ioi] at hc
            exact ht ⟨h1, by linarith⟩
          rw [indicator_of_notMem h2, mul_zero]
    have h2 := inv_sqrt_lintegral hH
    simp only [one_div] at h2
    rw [lintegral_congr hpt, lintegral_indicator measurableSet_Ioo,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← ENNReal.ofReal_mul Real.pi_pos.le]
    congr 1
    ring

/-- The Dirichlet identity: the triple integral of `1/√(h₀h₁h₂)` against `g(h₀+h₁+h₂)` is
`∫ 2π √H g(H) dH`. -/
private lemma dirichlet_identity (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ h0, ∫⁻ h1, ∫⁻ h2, kap h0 * kap h1 * kap h2 * g (h0 + h1 + h2) =
      ∫⁻ H, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) * g H := by
  have hk := kap_measurable
  have step1 : ∀ h0 h1 : ℝ, ∫⁻ h2, kap h0 * kap h1 * kap h2 * g (h0 + h1 + h2) =
      kap h0 * kap h1 * ∫⁻ H, kap (H - h0 - h1) * g H := by
    intro h0 h1
    have hT := lintegral_add_right_eq_self (μ := volume)
      (fun x => kap (x - h0 - h1) * g x) (h0 + h1)
    simp only [show ∀ x : ℝ, x + (h0 + h1) - h0 - h1 = x from fun x => by ring] at hT
    have e1 : ∫⁻ h2, kap h0 * kap h1 * kap h2 * g (h0 + h1 + h2) =
        kap h0 * kap h1 * ∫⁻ x, kap x * g (x + (h0 + h1)) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (kap_ne_top h0) (kap_ne_top h1))]
      refine lintegral_congr fun h2 => ?_
      rw [show h0 + h1 + h2 = h2 + (h0 + h1) by ring]
      ring
    rw [e1, hT]
  calc ∫⁻ h0, ∫⁻ h1, ∫⁻ h2, kap h0 * kap h1 * kap h2 * g (h0 + h1 + h2)
      = ∫⁻ h0, ∫⁻ h1, kap h0 * kap h1 * ∫⁻ H, kap (H - h0 - h1) * g H :=
        lintegral_congr fun h0 => lintegral_congr fun h1 => step1 h0 h1
    _ = ∫⁻ h0, ∫⁻ h1, ∫⁻ H, kap h0 * kap h1 * (kap (H - h0 - h1) * g H) := by
        refine lintegral_congr fun h0 => lintegral_congr fun h1 => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (kap_ne_top h0) (kap_ne_top h1))]
    _ = ∫⁻ h0, ∫⁻ H, ∫⁻ h1, kap h0 * kap h1 * (kap (H - h0 - h1) * g H) :=
        lintegral_congr fun h0 => lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ H, ∫⁻ h0, ∫⁻ h1, kap h0 * kap h1 * (kap (H - h0 - h1) * g H) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ H, (∫⁻ h0, ∫⁻ h1, kap h0 * kap h1 * kap (H - h0 - h1)) * g H := by
        refine lintegral_congr fun H => ?_
        rw [← lintegral_mul_const'' _ (by fun_prop)]
        refine lintegral_congr fun h0 => ?_
        rw [← lintegral_mul_const'' _ (by fun_prop)]
        refine lintegral_congr fun h1 => ?_
        ring
    _ = ∫⁻ H, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) * g H :=
        lintegral_congr fun H => by rw [J_eq H]


/-- Scaling of the three one-dimensional integrals `m_i ↦ a_i m_i`. -/
private lemma scale3 {a0 a1 a2 : ℝ} (p0 : 0 < a0) (p1 : 0 < a1) (p2 : 0 < a2)
    (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a0⁻¹ * (ENNReal.ofReal a1⁻¹ * ENNReal.ofReal a2⁻¹) *
        ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) := by
  have s2 : ∀ m0 m1 : ℝ, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) := fun m0 m1 =>
    scale1 p2 (fun v2 => Φ (a0 * m0, a1 * m1, v2)) (hΦ.comp (by fun_prop))
  have s1 : ∀ m0 : ℝ, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
    intro m0
    calc ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2)
        = ∫⁻ m1, ENNReal.ofReal a2⁻¹ * ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) :=
          lintegral_congr fun m1 => s2 m0 m1
      _ = ENNReal.ofReal a2⁻¹ * ∫⁻ m1, ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
          congr 1
          exact scale1 p1 (fun v1 => ∫⁻ v2, Φ (a0 * m0, v1, v2))
            (by have := hΦ.comp (show Measurable fun q : ℝ × ℝ => (a0 * m0, q.1, q.2) by fun_prop)
                exact this.lintegral_prod_right')
  have s0 : ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
    calc ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2)
        = ∫⁻ m0, ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) :=
          lintegral_congr fun m0 => s1 m0
      _ = ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [s0]
  have hMeas : Measurable (fun v0 : ℝ => ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2)) := by
    have h2 : Measurable (fun q : ℝ × ℝ => ∫⁻ v2, Φ (q.1, q.2, v2)) := by
      have := hΦ.comp (show Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, w.2) by fun_prop)
      exact this.lintegral_prod_right'
    exact h2.lintegral_prod_right'
  have hL : ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2) =
      ENNReal.ofReal a0⁻¹ * ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) :=
    scale1 p0 (fun v0 => ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2)) hMeas
  rw [hL]
  ring


/-- The cubic time-difference sums in the scaled coordinates `v_i = √h_i m_i`. -/
private lemma cubic_sum_eq (h0 h1 h2 m0 m1 m2 : ℝ) (p0 : 0 ≤ h0) (p1 : 0 ≤ h1) (p2 : 0 ≤ h2) :
    cubicP (h0, m0) + cubicP (h1, m1) + cubicP (h2, m2) =
      (h0 + h1 + h2, √h0 * (√h0 * m0) + √h1 * (√h1 * m1) + √h2 * (√h2 * m2),
        ((√h0 * m0) ^ 2 + (√h1 * m1) ^ 2 + (√h2 * m2) ^ 2) / 2 + (h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24) := by
  have e0 := Real.mul_self_sqrt p0
  have e1 := Real.mul_self_sqrt p1
  have e2 := Real.mul_self_sqrt p2
  simp only [cubicP, Prod.mk_add_mk, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (-m0) * e0 + (-m1) * e1 + (-m2) * e2
  · linear_combination (-(m0 ^ 2) / 2) * e0 + (-(m1 ^ 2) / 2) * e1 + (-(m2 ^ 2) / 2) * e2

/-- Step 1 of the triple-density bound: for fixed positive `h₀, h₁, h₂` the inner three `m`-integrals
are at most `(∏ 1/√hᵢ) · (2π/√H) · ∫∫ f(H, y, z)`. -/
private lemma step1_bound (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (h0 h1 h2 : ℝ)
    (p0 : 0 < h0) (p1 : 0 < h1) (p2 : 0 < h2) :
    ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, f (cubicP (h0, m0) + cubicP (h1, m1) + cubicP (h2, m2)) ≤
      kap h0 * kap h1 * kap h2 *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ≥0∞, ∀ v : ℝ × ℝ × ℝ, Φ v =
      f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24) :=
    ⟨fun v => f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24), fun v => rfl⟩
  have hΦ : Measurable Φ := by
    have : Φ = fun v : ℝ × ℝ × ℝ => f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24) :=
      funext hΦdef
    rw [this]
    exact hf.comp (by fun_prop)
  have hpt : ∀ m0 m1 m2 : ℝ, f (cubicP (h0, m0) + cubicP (h1, m1) + cubicP (h2, m2)) =
      Φ (√h0 * m0, √h1 * m1, √h2 * m2) := by
    intro m0 m1 m2
    rw [hΦdef]
    dsimp only
    rw [cubic_sum_eq h0 h1 h2 m0 m1 m2 p0.le p1.le p2.le]
  have hsq : (√h0) ^ 2 + (√h1) ^ 2 + (√h2) ^ 2 = h0 + h1 + h2 := by
    rw [Real.sq_sqrt p0.le, Real.sq_sqrt p1.le, Real.sq_sqrt p2.le]
  have hrot := rot_bound (√h0) (√h1) (√h2) ((h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24)
    (by rw [hsq]; linarith) (fun p : ℝ × ℝ => f (h0 + h1 + h2, p.1, p.2)) (hf.comp (by fun_prop))
  rw [hsq] at hrot
  have hsum : ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) ≤
      ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
        ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z) := by
    simp only [hΦdef]
    exact hrot
  calc ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, f (cubicP (h0, m0) + cubicP (h1, m1) + cubicP (h2, m2))
      = ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (√h0 * m0, √h1 * m1, √h2 * m2) :=
        lintegral_congr fun m0 => lintegral_congr fun m1 => lintegral_congr fun m2 => hpt m0 m1 m2
    _ = ENNReal.ofReal (√h0)⁻¹ * (ENNReal.ofReal (√h1)⁻¹ * ENNReal.ofReal (√h2)⁻¹) *
        ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) :=
        scale3 (Real.sqrt_pos.2 p0) (Real.sqrt_pos.2 p1) (Real.sqrt_pos.2 p2) Φ hΦ
    _ ≤ ENNReal.ofReal (√h0)⁻¹ * (ENNReal.ofReal (√h1)⁻¹ * ENNReal.ofReal (√h2)⁻¹) *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = kap h0 * kap h1 * kap h2 *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) := by
        rw [kap_of_pos p0, kap_of_pos p1, kap_of_pos p2]
        ring

/-- The indicator of `h > 0`. -/
private noncomputable def iota (h : ℝ) : ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun _ => 1) h

/-- The indicator `iota` is finite. -/
private lemma iota_ne_top (h : ℝ) : iota h ≠ ⊤ := by
  unfold iota
  by_cases hh : h ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hh]; exact ENNReal.one_ne_top
  · rw [indicator_of_notMem hh]; exact ENNReal.zero_ne_top

/-- Restriction to the half-plane `{h > 0}` as an iterated integral with the indicator `iota`. -/
private lemma restrictS (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ q in {q : ℝ × ℝ | 0 < q.1}, g q = ∫⁻ h, ∫⁻ m, iota h * g (h, m) := by
  have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [← lintegral_indicator hS g, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun h => lintegral_congr fun m => ?_
  by_cases hh : 0 < h
  · have hq : (h, m) ∈ {q : ℝ × ℝ | 0 < q.1} := hh
    rw [indicator_of_mem hq, iota, indicator_of_mem (show h ∈ Ioi (0 : ℝ) from hh), one_mul]
  · have hq : (h, m) ∉ {q : ℝ × ℝ | 0 < q.1} := fun h' => hh h'
    rw [indicator_of_notMem hq, iota, indicator_of_notMem (show h ∉ Ioi (0 : ℝ) from hh), zero_mul]

/-- Swapping two adjacent integrations in an iterated integral (Tonelli). -/
private lemma swap_pair {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ => G p.1 p.2)) :
    ∫⁻ x, ∫⁻ y, G x y = ∫⁻ y, ∫⁻ x, G x y :=
  lintegral_lintegral_swap hG.aemeasurable

/-- `iota` equals one on `(0, ∞)`. -/
private lemma iota_of_pos {h : ℝ} (hh : 0 < h) : iota h = 1 := by
  unfold iota; rw [indicator_of_mem (show h ∈ Ioi (0 : ℝ) from hh)]

/-- `iota` vanishes on `(-∞, 0]`. -/
private lemma iota_of_nonpos {h : ℝ} (hh : h ≤ 0) : iota h = 0 := by
  unfold iota; rw [indicator_of_notMem (show h ∉ Ioi (0 : ℝ) by simpa using hh)]

/-- The indicator `iota` is measurable. -/
private lemma iota_measurable : Measurable iota := by
  unfold iota
  exact Measurable.indicator measurable_const measurableSet_Ioi

/-- Pull a finite constant into an integral. -/
private lemma pull_mul_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (F : α → ℝ≥0∞) : c * ∫⁻ a, F a ∂μ = ∫⁻ a, c * F a ∂μ :=
  (lintegral_const_mul' c F hc).symm

end Helpers

theorem triple_density (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q₁ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₂ in {q : ℝ × ℝ | 0 < q.1},
      ∫⁻ q₃ in {q : ℝ × ℝ | 0 < q.1}, f (cubicP q₁ + cubicP q₂ + cubicP q₃) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, f y := by
  have hcub : Measurable cubicP := by unfold cubicP; fun_prop
  have hiota := iota_measurable
  -- Step 1: the restricted integrals become iterated integrals with the indicators `iota`
  have s3 : ∀ q1 q2 : ℝ × ℝ, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, f (cubicP q1 + cubicP q2 + cubicP q3) =
      ∫⁻ h3, ∫⁻ m3, iota h3 * f (cubicP q1 + cubicP q2 + cubicP (h3, m3)) := fun q1 q2 =>
    restrictS (fun q3 => f (cubicP q1 + cubicP q2 + cubicP q3)) (by fun_prop)
  have s2 : ∀ q1 : ℝ × ℝ, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1},
      f (cubicP q1 + cubicP q2 + cubicP q3) =
      ∫⁻ h2, ∫⁻ m2, iota h2 * ∫⁻ h3, ∫⁻ m3, iota h3 * f (cubicP q1 + cubicP (h2, m2) + cubicP (h3, m3)) :=
    fun q1 => by
      calc ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1},
            f (cubicP q1 + cubicP q2 + cubicP q3)
          = ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ h3, ∫⁻ m3,
              iota h3 * f (cubicP q1 + cubicP q2 + cubicP (h3, m3)) :=
            lintegral_congr fun q2 => s3 q1 q2
        _ = _ := restrictS (fun q2 => ∫⁻ h3, ∫⁻ m3,
              iota h3 * f (cubicP q1 + cubicP q2 + cubicP (h3, m3))) (by fun_prop)
  have conv : ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1},
      ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, f (cubicP q1 + cubicP q2 + cubicP q3) =
      ∫⁻ h1, ∫⁻ m1, ∫⁻ h2, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) := by
    calc ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q2 in {q : ℝ × ℝ | 0 < q.1},
          ∫⁻ q3 in {q : ℝ × ℝ | 0 < q.1}, f (cubicP q1 + cubicP q2 + cubicP q3)
        = ∫⁻ q1 in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ h2, ∫⁻ m2,
            iota h2 * ∫⁻ h3, ∫⁻ m3, iota h3 * f (cubicP q1 + cubicP (h2, m2) + cubicP (h3, m3)) :=
          lintegral_congr fun q1 => s2 q1
      _ = ∫⁻ h1, ∫⁻ m1, iota h1 * ∫⁻ h2, ∫⁻ m2,
            iota h2 * ∫⁻ h3, ∫⁻ m3, iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)) :=
          restrictS (fun q1 => ∫⁻ h2, ∫⁻ m2, iota h2 * ∫⁻ h3, ∫⁻ m3,
            iota h3 * f (cubicP q1 + cubicP (h2, m2) + cubicP (h3, m3))) (by fun_prop)
      _ = _ := by
          refine lintegral_congr fun h1 => lintegral_congr fun m1 => ?_
          simp only [pull_mul_lintegral (iota_ne_top _)]
  -- Step 2: Tonelli, moving the `m`-integrals to the inside
  have swap1 : ∫⁻ h1, ∫⁻ m1, ∫⁻ h2, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) := by
    refine lintegral_congr fun h1 => swap_pair (G := fun m1 h2 => ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
      iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3))))) ?_
    fun_prop
  have E2 : ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ m2, ∫⁻ h3, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ h3, ∫⁻ m2, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) :=
    lintegral_congr fun h1 => lintegral_congr fun h2 => lintegral_congr fun m1 =>
      swap_pair (G := fun m2 h3 => ∫⁻ m3, iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))))
        (by fun_prop)
  have E3 : ∫⁻ h1, ∫⁻ h2, ∫⁻ m1, ∫⁻ h3, ∫⁻ m2, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) =
      ∫⁻ h1, ∫⁻ h2, ∫⁻ h3, ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) :=
    lintegral_congr fun h1 => lintegral_congr fun h2 => swap_pair (G := fun m1 h3 => ∫⁻ m2, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))))
      (by fun_prop)
  -- the inner bound, for fixed `h`
  have inner : ∀ h1 h2 h3 : ℝ, ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
      iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) ≤
      kap h1 * kap h2 * kap h3 * (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h1 + h2 + h3)) *
        ∫⁻ y, ∫⁻ z, f (h1 + h2 + h3, y, z)) := by
    intro h1 h2 h3
    rcases le_or_gt h1 0 with q1 | q1
    · simp [iota_of_nonpos q1]
    rcases le_or_gt h2 0 with q2 | q2
    · simp [iota_of_nonpos q2]
    rcases le_or_gt h3 0 with q3 | q3
    · simp [iota_of_nonpos q3]
    have e : ∫⁻ m1, ∫⁻ m2, ∫⁻ m3,
        iota h1 * (iota h2 * (iota h3 * f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)))) =
        ∫⁻ m1, ∫⁻ m2, ∫⁻ m3, f (cubicP (h1, m1) + cubicP (h2, m2) + cubicP (h3, m3)) := by
      simp only [iota_of_pos q1, iota_of_pos q2, iota_of_pos q3, one_mul]
    rw [e]
    exact step1_bound f hf h1 h2 h3 q1 q2 q3
  -- the Dirichlet identity and the constant
  have hΦmeas : Measurable (fun H : ℝ => ∫⁻ y, ∫⁻ z, f (H, y, z)) := by
    have hg2 : Measurable (fun q : ℝ × ℝ => ∫⁻ z, f (q.1, q.2, z)) :=
      (hf.comp (by fun_prop : Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, w.2))).lintegral_prod_right'
    exact hg2.lintegral_prod_right'
  have hΨ : Measurable (fun H : ℝ => ENNReal.ofReal (2 * Real.pi / Real.sqrt H) *
      ∫⁻ y, ∫⁻ z, f (H, y, z)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hΦmeas
  have hfull : ∫⁻ y, f y = ∫⁻ H, ∫⁻ y, ∫⁻ z, f (H, y, z) := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), lintegral_prod _ hf.aemeasurable]
    refine lintegral_congr fun H => ?_
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by fun_prop)]
  have pointwise : ∀ H : ℝ, ENNReal.ofReal (2 * Real.pi * Real.sqrt H) *
      (ENNReal.ofReal (2 * Real.pi / Real.sqrt H) * ∫⁻ y, ∫⁻ z, f (H, y, z)) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, ∫⁻ z, f (H, y, z) := by
    intro H
    rcases le_or_gt H 0 with hH | hH
    · rw [Real.sqrt_eq_zero'.2 hH, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · have hs : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
      have key : 2 * Real.pi * Real.sqrt H * (2 * Real.pi / Real.sqrt H) = 4 * Real.pi ^ 2 := by
        field_simp
        ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), key]
  rw [conv, swap1, E2, E3]
  refine le_trans (lintegral_mono fun h1 => lintegral_mono fun h2 => lintegral_mono fun h3 =>
    inner h1 h2 h3) ?_
  refine le_trans (le_of_eq (dirichlet_identity (fun H : ℝ => ENNReal.ofReal (2 * Real.pi / Real.sqrt H) *
      ∫⁻ y, ∫⁻ z, f (H, y, z)) hΨ)) ?_
  refine le_trans (lintegral_mono fun H => pointwise H) ?_
  rw [lintegral_const_mul _ hΦmeas, hfull]

end GwExponent
