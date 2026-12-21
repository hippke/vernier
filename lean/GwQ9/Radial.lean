-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: the isotropic amplitude mixture has a radial, non-decreasing likelihood ratio.

* `refl v`: the Householder reflection `y ↦ y - 2 ⟨v,y⟩/|v|² v` of `ℝ^D` (identity for `v = 0`).
 It is symmetric, isometric, and maps `a` to `b` when `|a| = |b|` (`refl_map`).
* `gaussC_map_refl`: `N(0, I_D)` is invariant under every Householder reflection (characteristic
 functions, Q7's `cf_const_qv`); hence `isoPrior_map_refl`: so is the isotropic prior.
* `Lmix π y = ∫ exp(⟨m,y⟩ - |m|²/2) dπ(m)` (in `ℝ≥0∞`): the likelihood ratio of the `π`-mixture of
 `N(m, I_D)` against `N(0, I_D)`. It is convex (`Lmix_convex`), invariant under reflections that
 preserve `π` (`Lmix_refl`), hence non-decreasing in `|y|` (`Lmix_mono`), and finite
 (`Lmix_le`: `Lmix π y ≤ exp(|y|²/2)`).
-/
import GwQ7.Oracle

noncomputable section

namespace GwQ9

open MeasureTheory ProbabilityTheory Finset TauCeti GwQ7 Complex
open scoped ENNReal

variable {D : ℕ}

/-- Euclidean inner product on `Fin D → ℝ`. -/
def dot (a b : Fin D → ℝ) : ℝ := ∑ i, a i * b i

/-- Squared Euclidean norm on `Fin D → ℝ`. -/
def nsq (a : Fin D → ℝ) : ℝ := ∑ i, a i ^ 2

lemma nsq_nonneg (a : Fin D → ℝ) : 0 ≤ nsq a :=
  Finset.sum_nonneg fun i _ => sq_nonneg (a i)

lemma nsq_eq_dot (a : Fin D → ℝ) : nsq a = dot a a := by
  unfold nsq dot; refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma dot_comm (a b : Fin D → ℝ) : dot a b = dot b a := by
  unfold dot; refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma eq_zero_of_nsq_eq_zero {a : Fin D → ℝ} (h : nsq a = 0) : a = 0 := by
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).1 h i
    (Finset.mem_univ i)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2

lemma nsq_smul (c : ℝ) (a : Fin D → ℝ) : nsq (c • a) = c ^ 2 * nsq a := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma nsq_neg (a : Fin D → ℝ) : nsq (-a) = nsq a := by
  unfold nsq; refine Finset.sum_congr rfl fun i _ => ?_; simp

lemma dot_smul_right (v a : Fin D → ℝ) (c : ℝ) : dot v (c • a) = c * dot v a := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dot_sub_left (a v b : Fin D → ℝ) (k : ℝ) :
    dot (fun i => a i - k * v i) b = dot a b - k * dot v b := by
  simp only [dot]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma dot_sub_right (a v b : Fin D → ℝ) (k : ℝ) :
    dot a (fun i => b i - k * v i) = dot a b - k * dot a v := by
  simp only [dot]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- Householder reflection along `v` (the identity if `v = 0`). -/
def refl (v y : Fin D → ℝ) : Fin D → ℝ := fun i => y i - 2 * dot v y / nsq v * v i

lemma dot_refl_left (v a b : Fin D → ℝ) :
    dot (refl v a) b = dot a b - 2 * dot v a / nsq v * dot v b := dot_sub_left a v b _

lemma dot_refl_right (v a b : Fin D → ℝ) :
    dot a (refl v b) = dot a b - 2 * dot v b / nsq v * dot a v := dot_sub_right a v b _

lemma dot_refl (v a b : Fin D → ℝ) : dot (refl v a) b = dot a (refl v b) := by
  rw [dot_refl_left, dot_refl_right, dot_comm a v]
  ring

lemma nsq_refl (v y : Fin D → ℝ) : nsq (refl v y) = nsq y := by
  rw [nsq_eq_dot, nsq_eq_dot y, dot_refl_left, dot_refl_right, dot_refl_right, dot_comm y v,
    ← nsq_eq_dot v]
  by_cases hv : nsq v = 0
  · simp [hv]
  · field_simp
    ring

lemma refl_smul (v g : Fin D → ℝ) (c : ℝ) : refl v (c • g) = c • refl v g := by
  funext i
  simp only [refl, Pi.smul_apply, smul_eq_mul, dot_smul_right]
  ring

/-- A reflection maps `a` to any `b` of the same norm. -/
lemma refl_map {a b : Fin D → ℝ} (h : nsq a = nsq b) : refl (a - b) a = b := by
  by_cases hv : nsq (a - b) = 0
  · have h0 := eq_zero_of_nsq_eq_zero hv
    have hab : a = b := sub_eq_zero.1 h0
    subst hab
    funext i
    simp [refl]
  · have hdot : dot (a - b) a = nsq a - dot b a := by
      unfold dot nsq; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.sub_apply]; ring
    have hn : nsq (a - b) = 2 * (nsq a - dot b a) := by
      have e : nsq (a - b) = nsq a - 2 * dot b a + nsq b := by
        unfold nsq dot
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.sub_apply]; ring
      rw [e, ← h]; ring
    have hk : 2 * dot (a - b) a / nsq (a - b) = 1 := by
      rw [hdot, hn]
      have : nsq a - dot b a ≠ 0 := by
        intro h0; apply hv; rw [hn, h0]; ring
      field_simp
    funext i
    simp only [refl, hk, one_mul, Pi.sub_apply]
    ring

theorem continuous_refl (v : Fin D → ℝ) : Continuous (refl v) := by
  unfold refl dot
  fun_prop

theorem measurable_refl (v : Fin D → ℝ) : Measurable (refl v) := (continuous_refl v).measurable

/-- `E exp(i ⟨u, y⟩) = exp(-|u|²/2)` under `N(0, I_D)`. -/
theorem integral_cexp_lin (u : Fin D → ℝ) :
    ∫ y, cexp (((∑ i, u i * y i : ℝ) : ℂ) * I) ∂gaussC D = cexp (-((nsq u / 2 : ℝ) : ℂ)) :=
  cf_const_qv D (fun k _ => u k) (fun _ _ _ _ => rfl) (fun _ => measurable_const) (nsq u)
    (fun _ => rfl)

/-- **Reflection invariance of `N(0, I_D)`.** -/
theorem gaussC_map_refl (v : Fin D → ℝ) : (gaussC D).map (refl v) = gaussC D := by
  haveI : IsProbabilityMeasure ((gaussC D).map (refl v)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_refl v).aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFunDual
  funext L
  have hcont : Continuous fun y : Fin D → ℝ => cexp ((L y : ℂ) * I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul
      continuous_const)
  rw [charFunDual_apply, charFunDual_apply,
    integral_map (measurable_refl v).aemeasurable hcont.aestronglyMeasurable]
  set u : Fin D → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hu
  have hL0 : ∀ y : Fin D → ℝ, L y = ∑ i, y i * u i := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    rw [map_sum]
    simp [hu]
  have hL : ∀ y : Fin D → ℝ, L y = ∑ i, u i * y i := fun y =>
    (hL0 y).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h2 : ∀ y, ∑ i, u i * refl v y i = ∑ i, refl v u i * y i := fun y => (dot_refl v u y).symm
  simp_rw [hL, h2]
  rw [integral_cexp_lin, integral_cexp_lin, nsq_refl]

lemma isoMap_refl (lam : ℝ) (v g : Fin D → ℝ) :
    (Real.sqrt lam / Real.sqrt (∑ i, refl v g i ^ 2)) • refl v g =
      refl v ((Real.sqrt lam / Real.sqrt (∑ i, g i ^ 2)) • g) := by
  have h := nsq_refl v g
  unfold nsq at h
  rw [h, refl_smul]

/-- **Reflection invariance of the isotropic prior.** -/
theorem isoPrior_map_refl (lam : ℝ) (v : Fin D → ℝ) :
    (isoPrior D lam).map (refl v) = isoPrior D lam := by
  unfold isoPrior
  rw [Measure.map_map (measurable_refl v) (measurable_isoMap D lam)]
  have hc : (refl v ∘ fun g : Fin D → ℝ => (Real.sqrt lam / Real.sqrt (∑ i, g i ^ 2)) • g) =
      (fun g : Fin D → ℝ => (Real.sqrt lam / Real.sqrt (∑ i, g i ^ 2)) • g) ∘ refl v := by
    funext g
    exact (isoMap_refl lam v g).symm
  rw [hc, ← Measure.map_map (measurable_isoMap D lam) (measurable_refl v), gaussC_map_refl]

/-! ## The mixture likelihood ratio -/

lemma oracleLik_eq (m y : Fin D → ℝ) : oracleLik m y = Real.exp (dot m y - nsq m / 2) := by
  unfold oracleLik dot nsq
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_div]

theorem continuous_oracleLik2 :
    Continuous fun p : (Fin D → ℝ) × (Fin D → ℝ) => oracleLik p.1 p.2 := by
  unfold oracleLik
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)).sub
      ((((continuous_apply i).comp continuous_fst).pow 2).div_const 2))

theorem measurable_oracleLik_left (y : Fin D → ℝ) : Measurable fun m : Fin D → ℝ => oracleLik m y :=
  (continuous_oracleLik2.comp (Continuous.prodMk continuous_id continuous_const)).measurable

/-- Likelihood ratio of the `π`-mixture of `N(m, I_D)` against `N(0, I_D)`. -/
def Lmix (π : Measure (Fin D → ℝ)) (y : Fin D → ℝ) : ℝ≥0∞ :=
  ∫⁻ m, ENNReal.ofReal (oracleLik m y) ∂π

lemma oracleLik_refl (v m y : Fin D → ℝ) : oracleLik m (refl v y) = oracleLik (refl v m) y := by
  rw [oracleLik_eq, oracleLik_eq, nsq_refl, dot_refl]

theorem Lmix_refl {π : Measure (Fin D → ℝ)} (v : Fin D → ℝ) (hπ : π.map (refl v) = π)
    (y : Fin D → ℝ) : Lmix π (refl v y) = Lmix π y := by
  unfold Lmix
  conv_rhs => rw [← hπ]
  rw [lintegral_map (measurable_oracleLik_left y).ennreal_ofReal (measurable_refl v)]
  refine lintegral_congr fun m => ?_
  rw [oracleLik_refl]

theorem Lmix_convex (π : Measure (Fin D → ℝ)) (a b : Fin D → ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    Lmix π (fun i => s * a i + (1 - s) * b i) ≤
      ENNReal.ofReal s * Lmix π a + ENNReal.ofReal (1 - s) * Lmix π b := by
  unfold Lmix
  rw [← lintegral_const_mul _ (measurable_oracleLik_left a).ennreal_ofReal,
    ← lintegral_const_mul _ (measurable_oracleLik_left b).ennreal_ofReal,
    ← lintegral_add_left ((measurable_oracleLik_left a).ennreal_ofReal.const_mul _)]
  refine lintegral_mono fun m => ?_
  have hdot : dot m (fun i => s * a i + (1 - s) * b i) - nsq m / 2 =
      s * (dot m a - nsq m / 2) + (1 - s) * (dot m b - nsq m / 2) := by
    simp only [dot]
    have e : ∑ x, m x * (s * a x + (1 - s) * b x) = s * ∑ i, m i * a i + (1 - s) * ∑ i, m i * b i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; ring
  rw [oracleLik_eq, oracleLik_eq, oracleLik_eq, hdot]
  have hc := convexOn_exp.2 (Set.mem_univ (dot m a - nsq m / 2))
    (Set.mem_univ (dot m b - nsq m / 2)) hs0 (by linarith : 0 ≤ 1 - s) (by ring)
  simp only [smul_eq_mul] at hc
  calc ENNReal.ofReal (Real.exp (s * (dot m a - nsq m / 2) + (1 - s) * (dot m b - nsq m / 2)))
      ≤ ENNReal.ofReal (s * Real.exp (dot m a - nsq m / 2) +
          (1 - s) * Real.exp (dot m b - nsq m / 2)) := ENNReal.ofReal_le_ofReal hc
    _ = ENNReal.ofReal s * ENNReal.ofReal (Real.exp (dot m a - nsq m / 2)) +
          ENNReal.ofReal (1 - s) * ENNReal.ofReal (Real.exp (dot m b - nsq m / 2)) := by
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (Real.exp_pos _).le),
          ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul (by linarith)]

/-- **Radial monotonicity.** If `π` is invariant under every reflection, its mixture likelihood
ratio is a non-decreasing function of `|y|`. -/
theorem Lmix_mono {π : Measure (Fin D → ℝ)} (hπ : ∀ v, π.map (refl v) = π)
    {y y' : Fin D → ℝ} (h : nsq y ≤ nsq y') : Lmix π y ≤ Lmix π y' := by
  have hL : ∀ b, nsq b = nsq y' → Lmix π b = Lmix π y' := by
    intro b hb
    rw [← refl_map hb.symm, Lmix_refl _ (hπ _)]
  by_cases h0 : nsq y' = 0
  · have hy' := eq_zero_of_nsq_eq_zero h0
    have hy : y = 0 := eq_zero_of_nsq_eq_zero (le_antisymm (h0 ▸ h) (nsq_nonneg y))
    rw [hy, hy']
  have hpos : 0 < nsq y' := lt_of_le_of_ne (nsq_nonneg y') (Ne.symm h0)
  set r := Real.sqrt (nsq y) with hr
  set r' := Real.sqrt (nsq y') with hr'
  have hr'pos : 0 < r' := Real.sqrt_pos.2 hpos
  have hrr : r ≤ r' := Real.sqrt_le_sqrt h
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- a vector `yh` of norm `|y'|` with `y = (r/r') yh`
  obtain ⟨yh, hyh, hyy⟩ : ∃ yh : Fin D → ℝ, nsq yh = nsq y' ∧ y = (r / r') • yh := by
    by_cases hy0 : nsq y = 0
    · refine ⟨y', rfl, ?_⟩
      have : r = 0 := by rw [hr, hy0, Real.sqrt_zero]
      rw [this, zero_div, zero_smul]
      exact eq_zero_of_nsq_eq_zero hy0
    · have hrpos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (nsq_nonneg y) (Ne.symm hy0))
      refine ⟨(r' / r) • y, ?_, ?_⟩
      · rw [nsq_smul, div_pow, hr, hr', Real.sq_sqrt (nsq_nonneg y), Real.sq_sqrt hpos.le]
        field_simp
      · rw [smul_smul, show r / r' * (r' / r) = 1 by field_simp [hrpos.ne', hr'pos.ne'], one_smul]
  set s : ℝ := (1 + r / r') / 2 with hs
  have hq : r / r' ≤ 1 := (div_le_one hr'pos).2 hrr
  have hq0 : 0 ≤ r / r' := div_nonneg hr0 hr'pos.le
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hcomb : y = fun i => s * yh i + (1 - s) * (-yh) i := by
    funext i
    rw [hyy]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hs]
    ring
  rw [hcomb]
  refine (Lmix_convex π yh (-yh) hs0 hs1).trans (le_of_eq ?_)
  rw [hL yh hyh, hL (-yh) (by rw [nsq_neg, hyh]), ← add_mul, ← ENNReal.ofReal_add hs0
    (by linarith), show s + (1 - s) = 1 by ring, ENNReal.ofReal_one, one_mul]

/-- The mixture likelihood ratio is finite: `Lmix π y ≤ exp(|y|²/2)`. -/
theorem Lmix_le (π : Measure (Fin D → ℝ)) [IsProbabilityMeasure π] (y : Fin D → ℝ) :
    Lmix π y ≤ ENNReal.ofReal (Real.exp (nsq y / 2)) := by
  unfold Lmix
  calc ∫⁻ m, ENNReal.ofReal (oracleLik m y) ∂π ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (nsq y / 2)) ∂π := by
        refine lintegral_mono fun m => ENNReal.ofReal_le_ofReal ?_
        rw [oracleLik_eq]
        refine Real.exp_le_exp.2 ?_
        have : 2 * dot m y ≤ nsq m + nsq y := by
          unfold dot nsq
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (m i - y i)]
        linarith
    _ = ENNReal.ofReal (Real.exp (nsq y / 2)) := by simp

theorem Lmix_ne_top (π : Measure (Fin D → ℝ)) [IsProbabilityMeasure π] (y : Fin D → ℝ) :
    Lmix π y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lmix_le π y)

end GwQ9
