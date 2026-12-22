-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# The rotation-arc bound, for every measurable set

Let `(X, Z)` be iid standard Gaussian and `X_t = cos t • X + sin t • Z`. For every
measurable `B` and `0 < u < v ≤ π`:
`P(X ∉ B, X_t ∈ B ∀ t ∈ [u, v]) ≤ u/(v - u) · P(B)`.

Proof. The pair law is invariant under the rotations `(x, z) ↦ (cos θ x + sin θ z, -sin θ x + cos θ z)`
(`stdGaussian_map` on `Sp d × Sp d ≃ₗᵢ Sp (2d)` or product of `map`s), so both sides may be
averaged over `θ ∈ [0, 2π)` (Fubini). On a fixed circle `c(θ) = cos θ x + sin θ z` let
`B' = {θ : c(θ) ∈ B}` and `Sg = {θ : θ ∉ B', θ + [u, v] ⊆ B'}`. Any two points of `Sg` differ by
an amount outside `[u, v]` (mod `2π`), so for each `φ`, `{θ ∈ Sg : φ - θ ∈ [u, v]}` has diameter
`≤ u`. Hence `(v - u) |Sg| = ∫∫ 1_{Sg}(θ) 1_{[u,v]}(φ - θ) ≤ ∫ 1_{B'}(φ) · u dφ = u |B'|`.
-/

open MeasureTheory ProbabilityTheory Set

namespace GwExponent

private lemma vol_periodic_shift {A : Set ℝ} {T : ℝ} (hAp : ∀ x, x + T ∈ A ↔ x ∈ A) (x y : ℝ) :
    volume (A ∩ Ioc (x + T) (y + T)) = volume (A ∩ Ioc x y) := by
  have h : (fun θ : ℝ => θ + T) ⁻¹' (A ∩ Ioc (x + T) (y + T)) = A ∩ Ioc x y := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, hAp, add_lt_add_iff_right,
      add_le_add_iff_right]
  rw [← h, measure_preimage_add_right]

private lemma vol_split {A : Set ℝ} (hA : MeasurableSet A) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume (A ∩ Ioc a c) = volume (A ∩ Ioc a b) + volume (A ∩ Ioc b c) := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc, Set.inter_union_distrib_left]
  exact measure_union (Set.disjoint_left.2 fun x hx hy =>
    lt_irrefl b (lt_of_lt_of_le hy.2.1 hx.2.2)) (hA.inter measurableSet_Ioc)

/-- The measure of the one-period window `A ∩ (a, a + T]` does not depend on `a`
when `A` is `T`-periodic. -/
private lemma vol_window_eq {A : Set ℝ} (hA : MeasurableSet A) {T : ℝ} (hT : 0 < T)
    (hAp : ∀ x, x + T ∈ A ↔ x ∈ A) (a a' : ℝ) :
    volume (A ∩ Ioc a (a + T)) = volume (A ∩ Ioc a' (a' + T)) := by
  have hstep : ∀ a s : ℝ, 0 < s → s ≤ T →
      volume (A ∩ Ioc a (a + T)) = volume (A ∩ Ioc (a + s) (a + s + T)) := by
    intro a s hs0 hsT
    rw [vol_split hA (by linarith : a ≤ a + s) (by linarith : a + s ≤ a + T),
      vol_split hA (by linarith : a + s ≤ a + T) (by linarith : a + T ≤ a + s + T),
      vol_periodic_shift hAp a (a + s)]
    exact add_comm _ _
  have hper : Function.Periodic (fun a => volume (A ∩ Ioc a (a + T))) T := fun a =>
    vol_periodic_shift hAp a (a + T)
  obtain ⟨r, hr, k, rfl⟩ : ∃ r, r ∈ Ioc a (a + T) ∧ ∃ k : ℤ, r + k • T = a' :=
    ⟨toIocMod hT a a', toIocMod_mem_Ioc hT a a', toIocDiv hT a a',
      toIocMod_add_toIocDiv_zsmul hT a a'⟩
  have hP : volume (A ∩ Ioc (r + k • T) (r + k • T + T)) = volume (A ∩ Ioc r (r + T)) :=
    (hper.zsmul k) r
  have h1 := hstep a (r - a) (by linarith [hr.1]) (by linarith [hr.2])
  have e : a + (r - a) = r := by ring
  rw [e] at h1
  rw [hP]
  exact h1

/-- Circle bound on the line: if `x ∈ A` forces `x ∉ b` and `x + [u, v] ⊆ b`, then
`(v - u) · |A ∩ (0, T]| ≤ u · |b ∩ (0, T]|` for `T`-periodic `A`. -/
private lemma circle_bound {A b : Set ℝ} (hA : MeasurableSet A) (hb : MeasurableSet b) {T u v : ℝ}
    (hT : 0 < T) (hu : 0 < u) (hAp : ∀ x, x + T ∈ A ↔ x ∈ A)
    (H1 : ∀ x ∈ A, x ∉ b) (H2 : ∀ x ∈ A, ∀ t ∈ Icc u v, x + t ∈ b) :
    ENNReal.ofReal (v - u) * volume (A ∩ Ioc 0 T) ≤ ENNReal.ofReal u * volume (b ∩ Ioc 0 T) := by
  set M : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc 0 T ∧ q.2 ∈ Icc u v ∧ q.1 - q.2 ∈ A} with hM
  have hMm : MeasurableSet M :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (hA.preimage (measurable_fst.sub measurable_snd)))
  -- slices in the shift variable `t`: each has the volume of a window of `A`
  have hslice_t : ∀ t : ℝ, volume ((fun φ => (φ, t)) ⁻¹' M) =
      (Icc u v).indicator (fun _ => volume (A ∩ Ioc 0 T)) t := by
    intro t
    by_cases ht : t ∈ Icc u v
    · rw [indicator_of_mem ht]
      have hset : (fun φ => (φ, t)) ⁻¹' M = (fun φ => φ + -t) ⁻¹' (A ∩ Ioc (-t) (-t + T)) := by
        ext φ
        simp only [hM, mem_preimage, mem_setOf_eq, mem_inter_iff, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, -, h3⟩
          exact ⟨by simpa [sub_eq_add_neg] using h3, by constructor <;> linarith⟩
        · rintro ⟨h3, ⟨h1, h2⟩⟩
          refine ⟨⟨by linarith, by linarith⟩, ht, by simpa [sub_eq_add_neg] using h3⟩
      rw [hset, measure_preimage_add_right, vol_window_eq hA hT hAp (-t) 0, zero_add]
    · rw [indicator_of_notMem ht]
      have hset : (fun φ => (φ, t)) ⁻¹' M = ∅ := by
        ext φ
        simp only [hM, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, h, -⟩
        exact ht h
      rw [hset, measure_empty]
  -- the volume of `M`, sliced in `t`
  have hbound1 : volume M = ENNReal.ofReal (v - u) * volume (A ∩ Ioc 0 T) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hMm]
    simp only [hslice_t]
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
  -- slices in the phase `φ`: each has measure at most `u` and lives over `b`
  have hpt : ∀ φ : ℝ, volume (Prod.mk φ ⁻¹' M) ≤
      (Ioc 0 T ∩ b).indicator (fun _ => ENNReal.ofReal u) φ := by
    intro φ
    by_cases h : φ ∈ Ioc 0 T ∩ b
    · rw [indicator_of_mem h]
      have hdiam : ∀ s1 ∈ Prod.mk φ ⁻¹' M, ∀ s2 ∈ Prod.mk φ ⁻¹' M, s2 - s1 < u := by
        intro s1 hs1 s2 hs2
        simp only [hM, mem_preimage, mem_setOf_eq] at hs1 hs2
        by_contra hc
        push_neg at hc
        have hb' := H2 (φ - s2) hs2.2.2 (s2 - s1) ⟨hc, by linarith [hs2.2.1.2, hs1.2.1.1]⟩
        have e : φ - s2 + (s2 - s1) = φ - s1 := by ring
        rw [e] at hb'
        exact H1 (φ - s1) hs1.2.2 hb'
      refine le_trans (Real.volume_le_diam _) (Metric.ediam_le fun s1 hs1 s2 hs2 => ?_)
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_of_lt
        (abs_sub_lt_iff.2 ⟨hdiam s2 hs2 s1 hs1, hdiam s1 hs1 s2 hs2⟩))
    · rw [indicator_of_notMem h]
      have hempty : Prod.mk φ ⁻¹' M = ∅ := by
        ext t
        simp only [hM, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hφ, ht, hA'⟩
        apply h
        refine ⟨hφ, ?_⟩
        have := H2 (φ - t) hA' t ht
        simpa using this
      rw [hempty, measure_empty]
  have hbound2 : volume M ≤ ENNReal.ofReal u * volume (b ∩ Ioc 0 T) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hMm]
    calc ∫⁻ φ, volume (Prod.mk φ ⁻¹' M)
        ≤ ∫⁻ φ, (Ioc 0 T ∩ b).indicator (fun _ => ENNReal.ofReal u) φ := lintegral_mono hpt
      _ = ENNReal.ofReal u * volume (Ioc 0 T ∩ b) :=
          lintegral_indicator_const (measurableSet_Ioc.inter hb) _
      _ = ENNReal.ofReal u * volume (b ∩ Ioc 0 T) := by rw [Set.inter_comm]
  rw [hbound1] at hbound2
  exact hbound2


/-- The rotation `(x, z) ↦ (cos θ x + sin θ z, -sin θ x + cos θ z)` on pairs. -/
private noncomputable def rotP {d : ℕ} (θ : ℝ) (p : Sp d × Sp d) :
    Sp d × Sp d :=
  (Real.cos θ • p.1 + Real.sin θ • p.2, -(Real.sin θ • p.1) + Real.cos θ • p.2)

/-- Characteristic function of a product of two standard Gaussians. -/
private lemma gauss_prod_charFun {d : ℕ} (a b : Sp d) :
    ∫ p, Complex.exp (((inner ℝ p.1 a + inner ℝ p.2 b : ℝ) : ℂ) * Complex.I)
        ∂((γ d).prod (γ d)) =
      Complex.exp (((-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 : ℝ)) : ℂ) := by
  have hc : ∀ c : Sp d,
      ∫ x, Complex.exp (((inner ℝ x c : ℝ) : ℂ) * Complex.I) ∂(γ d) =
        Complex.exp (((-‖c‖ ^ 2 / 2 : ℝ)) : ℂ) := by
    intro c
    have h := charFun_stdGaussian (E := Sp d) c
    rw [charFun_apply] at h
    rw [h]
    push_cast
    rfl
  have hsplit : ∀ p : Sp d × Sp d,
      Complex.exp (((inner ℝ p.1 a + inner ℝ p.2 b : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((inner ℝ p.1 a : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((inner ℝ p.2 b : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hsplit]
  rw [integral_prod_mul (fun x => Complex.exp (((inner ℝ x a : ℝ) : ℂ) * Complex.I))
    (fun y => Complex.exp (((inner ℝ y b : ℝ) : ℂ) * Complex.I)), hc, hc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Inner products after the rotation. -/
private lemma rotP_inner {d : ℕ} (θ : ℝ) (p : Sp d × Sp d)
    (a b : Sp d) :
    inner ℝ (rotP θ p).1 a + inner ℝ (rotP θ p).2 b =
      inner ℝ p.1 (Real.cos θ • a - Real.sin θ • b) + inner ℝ p.2 (Real.sin θ • a + Real.cos θ • b) := by
  simp only [rotP, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left, inner_sub_right]
  ring

/-- The rotation preserves the squared norm of the pair of coefficients. -/
private lemma rot_norm_sq {d : ℕ} (θ : ℝ) (a b : Sp d) :
    ‖Real.cos θ • a - Real.sin θ • b‖ ^ 2 + ‖Real.sin θ • a + Real.cos θ • b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  have hcomm := real_inner_comm a b
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination (inner ℝ a a + inner ℝ b b) * hsc + (2 * Real.cos θ * Real.sin θ - 2 * Real.sin θ * Real.cos θ) * hcomm

/-- The product Gaussian law is invariant under the rotation. -/
private lemma rotP_map_eq {d : ℕ} (θ : ℝ) :
    ((stdGaussian (Sp d)).prod (stdGaussian (Sp d))).map
      (rotP (d := d) θ) =
      (stdGaussian (Sp d)).prod (stdGaussian (Sp d)) := by
  set μ := (stdGaussian (Sp d)).prod (stdGaussian (Sp d))
    with hμ
  have hL : Measurable (WithLp.toLp 2 : Sp d × Sp d →
      WithLp 2 (Sp d × Sp d)) := WithLp.measurable_toLp 2 _
  have hO : Measurable (WithLp.ofLp : WithLp 2 (Sp d × Sp d) →
      Sp d × Sp d) := WithLp.measurable_ofLp 2 _
  have hR : Measurable (rotP (d := d) θ) := by
    unfold rotP
    fun_prop
  have e1 : ∀ ν : Measure (Sp d × Sp d),
      (ν.map (WithLp.toLp 2)).map WithLp.ofLp = ν := fun ν => by
    rw [Measure.map_map hO hL]
    have hid : (WithLp.ofLp ∘ (WithLp.toLp 2 : Sp d × Sp d →
        WithLp 2 (Sp d × Sp d))) = id := rfl
    rw [hid, Measure.map_id]
  have key : (μ.map (rotP θ)).map (WithLp.toLp 2) = μ.map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_apply]
    rw [integral_map hL.aemeasurable, integral_map hR.aemeasurable, integral_map hL.aemeasurable]
    · have hpt : ∀ q : Sp d × Sp d,
          Complex.exp (((inner ℝ (WithLp.toLp 2 (rotP θ q)) t : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((inner ℝ q.1 (Real.cos θ • (WithLp.ofLp t).1 - Real.sin θ • (WithLp.ofLp t).2) +
              inner ℝ q.2 (Real.sin θ • (WithLp.ofLp t).1 + Real.cos θ • (WithLp.ofLp t).2) : ℝ) : ℂ) *
                Complex.I) := by
        intro q
        rw [← rotP_inner]
        rfl
      have hpt' : ∀ q : Sp d × Sp d,
          Complex.exp (((inner ℝ (WithLp.toLp 2 q) t : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((inner ℝ q.1 (WithLp.ofLp t).1 + inner ℝ q.2 (WithLp.ofLp t).2 : ℝ) : ℂ) *
              Complex.I) := fun q => rfl
      simp only [hpt, hpt']
      rw [hμ, gauss_prod_charFun, gauss_prod_charFun, rot_norm_sq]
    all_goals (apply Measurable.aestronglyMeasurable; fun_prop)
  have h2 := e1 (μ.map (rotP θ))
  rw [key, e1] at h2
  exact h2.symm


private lemma rotP_add_two_pi {d : ℕ} (θ : ℝ) (p : Sp d × Sp d) :
    rotP (d := d) (θ + 2 * Real.pi) p = rotP (d := d) θ p := by
  simp only [rotP, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The rotation composes with the cosine-sine combination of its first component. -/
private lemma rotP_compose {d : ℕ} (θ t : ℝ) (p : Sp d × Sp d) :
    Real.cos t • (rotP (d := d) θ p).1 + Real.sin t • (rotP (d := d) θ p).2 =
      (rotP (d := d) (θ + t) p).1 := by
  simp only [rotP, Real.cos_add, Real.sin_add]
  module

/-- The rotation-arc bound for every measurable set. -/
theorem arc_bound {d : ℕ} (B : Set (Sp d)) (hB : MeasurableSet B) {u v : ℝ} (hu : 0 < u)
    (huv : u < v) (hv : v ≤ Real.pi) (S : Set (Sp d × Sp d)) (hS : MeasurableSet S)
    (hsub : ∀ p ∈ S, p.1 ∉ B ∧ ∀ t ∈ Set.Icc u v, Real.cos t • p.1 + Real.sin t • p.2 ∈ B) :
    ((γ d).prod (γ d)) S ≤ ENNReal.ofReal (u / (v - u)) * γ d B := by
  have hR : ∀ θ : ℝ, Measurable (rotP (d := d) θ) := fun θ => by
    unfold rotP; fun_prop
  have hRp : ∀ p : Sp d × Sp d, Measurable (fun θ : ℝ => rotP (d := d) θ p) := fun p => by
    unfold rotP; fun_prop
  have hJ : Measurable (fun q : ℝ × (Sp d × Sp d) => rotP (d := d) q.1 q.2) := by
    unfold rotP; fun_prop
  have hfS : Measurable (fun q : ℝ × (Sp d × Sp d) =>
      S.indicator (1 : Sp d × Sp d → ENNReal) (rotP (d := d) q.1 q.2)) :=
    (measurable_one.indicator hS).comp hJ
  have hAm : ∀ p : Sp d × Sp d, MeasurableSet {θ : ℝ | rotP (d := d) θ p ∈ S} :=
    fun p => hS.preimage (hRp p)
  have hBm : ∀ p : Sp d × Sp d, MeasurableSet {θ : ℝ | (rotP (d := d) θ p).1 ∈ B} :=
    fun p => hB.preimage (measurable_fst.comp (hRp p))
  -- the circle bound, for each starting point `p`
  have hcirc : ∀ p : Sp d × Sp d,
      ENNReal.ofReal (v - u) * volume ({θ : ℝ | rotP (d := d) θ p ∈ S} ∩ Ioc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal u * volume ({θ : ℝ | (rotP (d := d) θ p).1 ∈ B} ∩ Ioc 0 (2 * Real.pi)) := by
    intro p
    refine circle_bound (hAm p) (hBm p) Real.two_pi_pos hu ?_ ?_ ?_
    · intro x
      show rotP (d := d) (x + 2 * Real.pi) p ∈ S ↔ rotP (d := d) x p ∈ S
      rw [rotP_add_two_pi]
    · intro θ hθ
      exact (hsub _ hθ).1
    · intro θ hθ t ht
      show (rotP (d := d) (θ + t) p).1 ∈ B
      rw [← rotP_compose θ t p]
      exact (hsub _ hθ).2 t ht
  -- slices of `S`, resp. `B`, over one period, as integrals over the rotation angle
  have hslS : ∀ p : Sp d × Sp d, volume ({θ : ℝ | rotP (d := d) θ p ∈ S} ∩ Ioc 0 (2 * Real.pi)) =
      ∫⁻ θ, S.indicator (1 : Sp d × Sp d → ENNReal) (rotP (d := d) θ p)
        ∂(volume.restrict (Ioc 0 (2 * Real.pi))) := fun p => by
    rw [← Measure.restrict_apply (hAm p), ← lintegral_indicator_one (hAm p)]
    refine lintegral_congr fun θ => ?_
    by_cases h : rotP (d := d) θ p ∈ S
    · rw [Set.indicator_of_mem (show θ ∈ {θ : ℝ | rotP (d := d) θ p ∈ S} from h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show θ ∉ {θ : ℝ | rotP (d := d) θ p ∈ S} from h),
        Set.indicator_of_notMem h]
  have hslB : ∀ p : Sp d × Sp d, volume ({θ : ℝ | (rotP (d := d) θ p).1 ∈ B} ∩ Ioc 0 (2 * Real.pi)) =
      ∫⁻ θ, B.indicator (1 : Sp d → ENNReal) (rotP (d := d) θ p).1
        ∂(volume.restrict (Ioc 0 (2 * Real.pi))) := fun p => by
    rw [← Measure.restrict_apply (hBm p), ← lintegral_indicator_one (hBm p)]
    refine lintegral_congr fun θ => ?_
    by_cases h : (rotP (d := d) θ p).1 ∈ B
    · rw [Set.indicator_of_mem (show θ ∈ {θ : ℝ | (rotP (d := d) θ p).1 ∈ B} from h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show θ ∉ {θ : ℝ | (rotP (d := d) θ p).1 ∈ B} from h),
        Set.indicator_of_notMem h]
  have hνu : (volume.restrict (Ioc 0 (2 * Real.pi))) univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  -- averages over the rotation angle of the two indicators
  have hμS : ∀ θ : ℝ, ∫⁻ p, S.indicator (1 : Sp d × Sp d → ENNReal) (rotP (d := d) θ p)
      ∂((γ d).prod (γ d)) = (γ d).prod (γ d) S := fun θ => by
    rw [← lintegral_map (f := S.indicator (1 : Sp d × Sp d → ENNReal))
      (g := rotP (d := d) θ) (measurable_one.indicator hS) (hR θ), rotP_map_eq θ,
      lintegral_indicator_one hS]
  have hμB : ∀ θ : ℝ, ∫⁻ p, B.indicator (1 : Sp d → ENNReal) (rotP (d := d) θ p).1
      ∂((γ d).prod (γ d)) = γ d B := fun θ => by
    have hg : Measurable (fun p : Sp d × Sp d => (rotP (d := d) θ p).1) :=
      measurable_fst.comp (hR θ)
    have hmap : ((γ d).prod (γ d)).map (fun p : Sp d × Sp d => (rotP (d := d) θ p).1) = γ d := by
      have e : (fun p : Sp d × Sp d => (rotP (d := d) θ p).1) = Prod.fst ∘ rotP (d := d) θ := rfl
      rw [e, ← Measure.map_map measurable_fst (hR θ), rotP_map_eq θ, Measure.map_fst_prod,
        measure_univ, one_smul]
    rw [← lintegral_map (f := B.indicator (1 : Sp d → ENNReal))
      (g := fun p : Sp d × Sp d => (rotP (d := d) θ p).1) (measurable_one.indicator hB) hg, hmap,
      lintegral_indicator_one hB]
  -- integrate the circle bound over the starting point
  have hIA : ∫⁻ p, volume ({θ : ℝ | rotP (d := d) θ p ∈ S} ∩ Ioc 0 (2 * Real.pi))
      ∂((γ d).prod (γ d)) = (γ d).prod (γ d) S * ENNReal.ofReal (2 * Real.pi) := by
    have hmeas : AEMeasurable (Function.uncurry (fun (p : Sp d × Sp d) (θ : ℝ) =>
        S.indicator (1 : Sp d × Sp d → ENNReal) (rotP (d := d) θ p)))
        (((γ d).prod (γ d)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
      (hfS.comp measurable_swap).aemeasurable
    rw [lintegral_congr hslS, lintegral_lintegral_swap hmeas]
    simp only [hμS]
    rw [lintegral_const, hνu, mul_comm]
  have hIB : ∫⁻ p, volume ({θ : ℝ | (rotP (d := d) θ p).1 ∈ B} ∩ Ioc 0 (2 * Real.pi))
      ∂((γ d).prod (γ d)) = γ d B * ENNReal.ofReal (2 * Real.pi) := by
    have hfB : Measurable (fun q : ℝ × (Sp d × Sp d) =>
        B.indicator (1 : Sp d → ENNReal) (rotP (d := d) q.1 q.2).1) :=
      (measurable_one.indicator hB).comp (measurable_fst.comp hJ)
    have hmeas : AEMeasurable (Function.uncurry (fun (p : Sp d × Sp d) (θ : ℝ) =>
        B.indicator (1 : Sp d → ENNReal) (rotP (d := d) θ p).1))
        (((γ d).prod (γ d)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) :=
      (hfB.comp measurable_swap).aemeasurable
    rw [lintegral_congr hslB, lintegral_lintegral_swap hmeas]
    simp only [hμB]
    rw [lintegral_const, hνu, mul_comm]
  have hmain : ∫⁻ p, ENNReal.ofReal (v - u) *
      volume ({θ : ℝ | rotP (d := d) θ p ∈ S} ∩ Ioc 0 (2 * Real.pi)) ∂((γ d).prod (γ d)) ≤
      ∫⁻ p, ENNReal.ofReal u *
        volume ({θ : ℝ | (rotP (d := d) θ p).1 ∈ B} ∩ Ioc 0 (2 * Real.pi)) ∂((γ d).prod (γ d)) :=
    lintegral_mono hcirc
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hIA, hIB] at hmain
  have hc0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hctop : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have e1 : ENNReal.ofReal (v - u) * ((γ d).prod (γ d) S * ENNReal.ofReal (2 * Real.pi)) =
      (ENNReal.ofReal (v - u) * (γ d).prod (γ d) S) * ENNReal.ofReal (2 * Real.pi) := by ring
  have e2 : ENNReal.ofReal u * (γ d B * ENNReal.ofReal (2 * Real.pi)) =
      (ENNReal.ofReal u * γ d B) * ENNReal.ofReal (2 * Real.pi) := by ring
  rw [e1, e2] at hmain
  have hcancel := (ENNReal.mul_le_mul_iff_left hc0 hctop).1 hmain
  have hpos : 0 < v - u := by linarith
  calc (γ d).prod (γ d) S
      = ENNReal.ofReal (v - u)⁻¹ * (ENNReal.ofReal (v - u) * (γ d).prod (γ d) S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (v - u)⁻¹ * (ENNReal.ofReal u * γ d B) :=
        by gcongr
    _ = ENNReal.ofReal (u / (v - u)) * γ d B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]
        congr 2
        ring

end GwExponent
