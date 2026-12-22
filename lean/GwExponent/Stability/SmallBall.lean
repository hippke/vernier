-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Gaussian small ball around a unit vector of a low-dimensional subspace

The projection of `γ d` onto `V` (`dim V = k ≤ r`) is the standard Gaussian of `V`
(`stdGaussian_map` with the projection composed with an isometry `V ≃ ℝᵏ`); its density is
`≥ (2π)^{-k/2} e^{-2}` on the ball of radius `ρ ≤ 1` around a unit vector, whose volume is
`≥ c ρᵏ ≥ c ρʳ`. (`k = 0` cannot occur since `w ≠ 0` lies in `V`.)
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent

namespace SmallBall

/-- Mass of an interval of length `2δ` centred in `[-1, 1]` under the standard one-dimensional
Gaussian is at least `e^{-2}/3 · 2δ` (the density is at least `e^{-2}/3` on `[-2, 2]`). -/
lemma gauss_Icc_lb (a δ : ℝ) (ha : |a| ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (Real.exp (-2) / 3 * (2 * δ)) ≤
      gaussianReal 0 1 (Set.Icc (a - δ) (a + δ)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hpdf : ∀ x ∈ Set.Icc (a - δ) (a + δ),
      ENNReal.ofReal (Real.exp (-2) / 3) ≤ gaussianPDF 0 1 x := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxa := abs_le.mp ha
    have hx2' : x ^ 2 ≤ 4 := by nlinarith [hxa.1, hxa.2]
    have hsqrt : (3 : ℝ)⁻¹ ≤ (√(2 * Real.pi))⁻¹ := by
      apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      rw [show (3 : ℝ) = √(3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
    have hexp : Real.exp (-2) ≤ Real.exp (-x ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpdfeq : ∀ y : ℝ, gaussianPDF 0 1 y =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) := by
      intro y
      simp [gaussianPDF, gaussianPDFReal]
    rw [hpdfeq]
    apply ENNReal.ofReal_le_ofReal
    calc Real.exp (-2) / 3 = 3⁻¹ * Real.exp (-2) := by ring
      _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
        apply mul_le_mul hsqrt hexp (Real.exp_pos _).le (by positivity)
  calc ENNReal.ofReal (Real.exp (-2) / 3 * (2 * δ))
      = ENNReal.ofReal (Real.exp (-2) / 3) * volume (Set.Icc (a - δ) (a + δ)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ∫⁻ _ in Set.Icc (a - δ) (a + δ), ENNReal.ofReal (Real.exp (-2) / 3) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Set.Icc (a - δ) (a + δ), gaussianPDF 0 1 x :=
        setLIntegral_mono' measurableSet_Icc hpdf

/-- The standard Gaussian of `ℝ^k` gives mass at least `(c ρ)^k` to a closed ball of radius
`ρ ≤ 1` centred at a point of norm at most one, with `c = 2e^{-2}/(3(r+1))` and `k ≤ r`. -/
lemma stdGauss_ball_lb (k r : ℕ) (hk : k ≤ r) (a : EuclideanSpace ℝ (Fin k)) (ha : ‖a‖ ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal ((2 * Real.exp (-2) / (3 * (r + 1)) * ρ) ^ k) ≤
      stdGaussian (EuclideanSpace ℝ (Fin k)) (Metric.closedBall a ρ) := by
  set δ : ℝ := ρ / (r + 1) with hδdef
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hδ : 0 < δ := div_pos hρ hr
  have hδ1 : δ ≤ 1 := (div_le_one hr).mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hk' : (k : ℝ) ≤ r := by exact_mod_cast hk
  have hkδ : (k : ℝ) * δ ^ 2 ≤ ρ ^ 2 := by
    rw [hδdef, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : (k : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)]
  rw [← map_pi_eq_stdGaussian,
    Measure.map_apply (PiLp.continuous_toLp 2 _).measurable measurableSet_closedBall]
  have hsub : Set.pi Set.univ (fun i : Fin k => Set.Icc (a i - δ) (a i + δ)) ⊆
      (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ⁻¹' Metric.closedBall a ρ := by
    intro x hx
    have hx' : ∀ i, x i ∈ Set.Icc (a i - δ) (a i + δ) := fun i => hx i (Set.mem_univ i)
    have hsum : ∑ i : Fin k, (x i - a i) ^ 2 ≤ ρ ^ 2 := by
      calc ∑ i : Fin k, (x i - a i) ^ 2 ≤ ∑ _i : Fin k, δ ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            obtain ⟨h1, h2⟩ := hx' i
            nlinarith
        _ = (k : ℝ) * δ ^ 2 := by simp
        _ ≤ ρ ^ 2 := hkδ
    simp only [Set.mem_preimage, Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.dist_eq,
      sq_abs]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hρ.le)
  calc ENNReal.ofReal ((2 * Real.exp (-2) / (3 * (r + 1)) * ρ) ^ k)
      = ∏ _i : Fin k, ENNReal.ofReal (2 * Real.exp (-2) / (3 * (r + 1)) * ρ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]
    _ ≤ ∏ i : Fin k, gaussianReal 0 1 (Set.Icc (a i - δ) (a i + δ)) := by
        gcongr with i _
        have hai : |a i| ≤ 1 := by
          have := PiLp.norm_apply_le a i
          rw [Real.norm_eq_abs] at this
          linarith
        have h := gauss_Icc_lb (a i) δ hai hδ hδ1
        convert h using 2
        rw [hδdef]
        field_simp
    _ = Measure.pi (fun _ : Fin k => gaussianReal 0 1)
          (Set.pi Set.univ fun i : Fin k => Set.Icc (a i - δ) (a i + δ)) :=
        (Measure.pi_pi _ _).symm
    _ ≤ Measure.pi (fun _ : Fin k => gaussianReal 0 1)
          ((WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ⁻¹' Metric.closedBall a ρ) :=
        measure_mono hsub

/-- The coordinate map of a subspace: the orthogonal projection onto `V`, expressed in an
orthonormal basis of `V` as a vector of `ℝ^(dim V)`. -/
noncomputable def coordProj {d : ℕ} (V : Submodule ℝ (Sp d)) :
    Sp d → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
  fun z => (stdOrthonormalBasis ℝ V).repr ⟨V.starProjection z, V.starProjection_apply_mem z⟩

lemma continuous_coordProj {d : ℕ} (V : Submodule ℝ (Sp d)) : Continuous (coordProj V) := by
  unfold coordProj
  exact (stdOrthonormalBasis ℝ V).repr.continuous.comp
    (Continuous.subtype_mk V.starProjection.continuous _)

/-- The projection of a standard Gaussian onto `V`, in coordinates, is the standard Gaussian
of `ℝ^(dim V)`. -/
lemma map_coordProj_stdGaussian {d : ℕ} (V : Submodule ℝ (Sp d)) :
    (γ d).map (coordProj V) = stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) := by
  apply Measure.ext_of_charFun
  funext u
  set e := (stdOrthonormalBasis ℝ V).repr with he
  set v : Sp d := ((e.symm u : V) : Sp d) with hv
  have hvV : v ∈ V := (e.symm u).2
  have hinner : ∀ z : Sp d, inner ℝ (coordProj V z) u = inner ℝ z v := by
    intro z
    unfold coordProj
    rw [← he, LinearIsometryEquiv.inner_map_eq_flip, Submodule.coe_inner]
    show inner ℝ (V.starProjection z) v = inner ℝ z v
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hvV]
  have hnorm : ‖v‖ = ‖u‖ := by
    rw [hv]
    exact e.symm.norm_map u
  rw [charFun_stdGaussian, charFun_apply, integral_map (continuous_coordProj V).aemeasurable]
  · simp_rw [hinner]
    rw [← charFun_apply, charFun_stdGaussian, hnorm]
  · apply Continuous.aestronglyMeasurable
    fun_prop

/-- Small ball around a unit vector of a subspace of dimension at most `r`: the Gaussian mass of
the `ρ`-ball around `w` for the projected data is at least `c ρ^r` with `c` depending only on `r`. -/
lemma small_ball_proj_aux (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Submodule ℝ (Sp d)),
    Module.finrank ℝ V ≤ r → ∀ w ∈ V, ‖w‖ = 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (c * ρ ^ r) ≤ γ d {z | ‖V.starProjection z - w‖ ≤ ρ} := by
  have ht : 0 < 2 * Real.exp (-2) / (3 * ((r : ℝ) + 1)) := by positivity
  refine ⟨min 1 (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1))) ^ r,
    pow_pos (lt_min one_pos ht) r, ?_⟩
  intro d V hV w hw hw1 ρ hρ hρ1
  set k := Module.finrank ℝ V with hk_def
  set e := (stdOrthonormalBasis ℝ V).repr with he
  have ha : ‖e ⟨w, hw⟩‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp [hw1]
  have hset : {z : Sp d | ‖V.starProjection z - w‖ ≤ ρ} =
      coordProj V ⁻¹' Metric.closedBall (e ⟨w, hw⟩) ρ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_closedBall, coordProj]
    rw [← he, LinearIsometryEquiv.dist_map, Subtype.dist_eq, dist_eq_norm]
  have hreal : min 1 (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1))) ^ r * ρ ^ r ≤
      (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1)) * ρ) ^ k := by
    set m := min 1 (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1))) with hm
    have hm0 : 0 < m := lt_min one_pos ht
    have hm1 : m ≤ 1 := min_le_left _ _
    have hmt : m ≤ 2 * Real.exp (-2) / (3 * ((r : ℝ) + 1)) := min_le_right _ _
    have hmρ0 : 0 ≤ m * ρ := by positivity
    have hmρ1 : m * ρ ≤ 1 := by nlinarith
    calc m ^ r * ρ ^ r = (m * ρ) ^ r := by rw [mul_pow]
      _ ≤ (m * ρ) ^ k := pow_le_pow_of_le_one hmρ0 hmρ1 hV
      _ ≤ (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1)) * ρ) ^ k :=
          pow_le_pow_left₀ hmρ0 (mul_le_mul_of_nonneg_right hmt hρ.le) k
  rw [hset, ← Measure.map_apply (continuous_coordProj V).measurable measurableSet_closedBall,
    map_coordProj_stdGaussian]
  calc ENNReal.ofReal (min 1 (2 * Real.exp (-2) / (3 * ((r : ℝ) + 1))) ^ r * ρ ^ r)
      ≤ ENNReal.ofReal ((2 * Real.exp (-2) / (3 * ((r : ℝ) + 1)) * ρ) ^ k) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ stdGaussian (EuclideanSpace ℝ (Fin k)) (Metric.closedBall (e ⟨w, hw⟩) ρ) :=
        stdGauss_ball_lb k r hV (e ⟨w, hw⟩) ha ρ hρ hρ1

end SmallBall

theorem small_ball_proj (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Submodule ℝ (Sp d)),
    Module.finrank ℝ V ≤ r → ∀ w ∈ V, ‖w‖ = 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (c * ρ ^ r) ≤ γ d {z | ‖V.starProjection z - w‖ ≤ ρ} := by
  exact SmallBall.small_ball_proj_aux r

end GwExponent
