-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmRefInv: the semicoherent determinant does not depend on the phase reference time

The paper's metric uses reference time 0; Vernier (`planner_shapes._stage_metric_3x3`) uses the span midpoint. Changing the
reference time `0 → t0` is the unimodular congruence `G ↦ P G Pᵀ`, `P = [[1,0,0],[-t0,1,0],[t0²/2,-t0,1]]`, segment by
segment, hence also for the mean; `det P = 1`.

Proof plan:
* Gradient identity (pointwise, `PmPhase.phaseGrad_eq`, `ring`):
  `g_{t0}(t) = P g_0(t) + κ` with constants `κ = 2π(-t0, t0²/2, -t0³/6)`, i.e.
  `phaseGrad 2 t0 0 t = phaseGrad 2 0 0 t - 2π t0`,
  `phaseGrad 2 t0 1 t = phaseGrad 2 0 1 t - t0 phaseGrad 2 0 0 t + 2π t0²/2`,
  `phaseGrad 2 t0 2 t = phaseGrad 2 0 2 t - t0 phaseGrad 2 0 1 t + t0²/2 phaseGrad 2 0 0 t - 2π t0³/6`.
* Covariance is bilinear and kills constants: private lemmas `covOn_add_left/right`, `covOn_smul_left/right`,
  `covOn_const_left` for continuous (hence interval integrable: `Continuous.intervalIntegrable`) functions, from
  `PmAvgPoly.avg_add`, `avg_const_mul`, `avg_const` (case `a = b`: every `avg` is `0` since `b - a = 0`, `div_zero`).
* `metricOn_two_ref`: `ext i j; fin_cases i <;> fin_cases j`, rewrite with the gradient identity, expand with bilinearity,
  `simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]`, `ring`.
* `Gsemi_two_ref`: `unfold Gsemi`, `Finset.mul_sum`/`Finset.sum_mul` (`Matrix.mul_sum`, `Matrix.sum_mul`), `Matrix.mul_smul`,
  `Matrix.smul_mul`, then `metricOn_two_ref` termwise.
* `det_Gsemi_two_ref`: `Matrix.det_mul`, `Matrix.det_transpose`, `det P = 1` (`Matrix.det_fin_three`, `simp`, `ring`).

Helper lemmas: `private` or prefix `pmRef_`.
-/

open Real MeasureTheory Matrix

noncomputable section

namespace GwPaper.Pm

private lemma pmRef_covOn_lin_left (a b : ℝ) (u v w h : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (hh : Continuous h) (c0 c1 c2 k : ℝ) :
    covOn a b (fun t => c0 * u t + c1 * v t + c2 * w t + k) h =
      c0 * covOn a b u h + c1 * covOn a b v h + c2 * covOn a b w h := by
  by_cases hab : b = a
  · subst hab
    simp [covOn, avg]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
  have iu := hu.intervalIntegrable (μ := volume) a b
  have iv := hv.intervalIntegrable (μ := volume) a b
  have iw := hw.intervalIntegrable (μ := volume) a b
  have ih := hh.intervalIntegrable (μ := volume) a b
  have iuh := (hu.mul hh).intervalIntegrable (μ := volume) a b
  have ivh := (hv.mul hh).intervalIntegrable (μ := volume) a b
  have iwh := (hw.mul hh).intervalIntegrable (μ := volume) a b
  have e1 : ∫ t in a..b, (c0 * u t + c1 * v t + c2 * w t + k) * h t =
      c0 * (∫ t in a..b, u t * h t) + c1 * (∫ t in a..b, v t * h t) + c2 * (∫ t in a..b, w t * h t)
        + k * (∫ t in a..b, h t) := by
    have : (fun t => (c0 * u t + c1 * v t + c2 * w t + k) * h t) =
        fun t => c0 * (u t * h t) + c1 * (v t * h t) + c2 * (w t * h t) + k * h t := by
      funext t; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    all_goals first
      | exact (iuh.const_mul _)
      | exact (ivh.const_mul _)
      | exact (iwh.const_mul _)
      | exact (ih.const_mul _)
      | exact ((iuh.const_mul _).add (ivh.const_mul _))
      | exact (((iuh.const_mul _).add (ivh.const_mul _)).add (iwh.const_mul _))
  have e2 : ∫ t in a..b, (c0 * u t + c1 * v t + c2 * w t + k) =
      c0 * (∫ t in a..b, u t) + c1 * (∫ t in a..b, v t) + c2 * (∫ t in a..b, w t) + k * (b - a) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals first
      | exact (iu.const_mul _)
      | exact (iv.const_mul _)
      | exact (iw.const_mul _)
      | exact intervalIntegrable_const
      | exact ((iu.const_mul _).add (iv.const_mul _))
      | exact (((iu.const_mul _).add (iv.const_mul _)).add (iw.const_mul _))
  unfold covOn avg
  simp only []
  rw [e1, e2]
  field_simp
  ring

private lemma pmRef_covOn_comm (a b : ℝ) (h₁ h₂ : ℝ → ℝ) : covOn a b h₁ h₂ = covOn a b h₂ h₁ := by
  unfold covOn
  simp only [mul_comm (h₁ _)]
  ring

private lemma pmRef_covOn_lin_lin (a b : ℝ) (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (c0 c1 c2 k d0 d1 d2 m : ℝ) :
    covOn a b (fun t => c0 * u t + c1 * v t + c2 * w t + k) (fun t => d0 * u t + d1 * v t + d2 * w t + m) =
      c0 * (d0 * covOn a b u u + d1 * covOn a b u v + d2 * covOn a b u w)
      + c1 * (d0 * covOn a b v u + d1 * covOn a b v v + d2 * covOn a b v w)
      + c2 * (d0 * covOn a b w u + d1 * covOn a b w v + d2 * covOn a b w w) := by
  have hc : Continuous (fun t => d0 * u t + d1 * v t + d2 * w t + m) := by fun_prop
  have r : ∀ x : ℝ → ℝ, Continuous x → covOn a b x (fun t => d0 * u t + d1 * v t + d2 * w t + m) =
      d0 * covOn a b x u + d1 * covOn a b x v + d2 * covOn a b x w := by
    intro x hx
    rw [pmRef_covOn_comm a b x _, pmRef_covOn_lin_left a b u v w x hu hv hw hx,
      pmRef_covOn_comm a b u x, pmRef_covOn_comm a b v x, pmRef_covOn_comm a b w x]
  rw [pmRef_covOn_lin_left a b u v w _ hu hv hw hc, r u hu, r v hv, r w hw]

private lemma pmRef_row0 (t0 : ℝ) : phaseGrad 2 t0 0 =
    fun t => 1 * phaseGrad 2 0 0 t + 0 * phaseGrad 2 0 1 t + 0 * phaseGrad 2 0 2 t + (-(2 * π * t0)) := by
  funext t; simp [phaseGrad_eq, Nat.factorial]; ring

private lemma pmRef_row1 (t0 : ℝ) : phaseGrad 2 t0 1 =
    fun t => (-t0) * phaseGrad 2 0 0 t + 1 * phaseGrad 2 0 1 t + 0 * phaseGrad 2 0 2 t + (2 * π * (t0 ^ 2 / 2)) := by
  funext t; simp [phaseGrad_eq, Nat.factorial]; ring

private lemma pmRef_row2 (t0 : ℝ) : phaseGrad 2 t0 2 =
    fun t => (t0 ^ 2 / 2) * phaseGrad 2 0 0 t + (-t0) * phaseGrad 2 0 1 t + 1 * phaseGrad 2 0 2 t
      + (-(2 * π * (t0 ^ 3 / 6))) := by
  funext t; simp [phaseGrad_eq, Nat.factorial]; ring

theorem metricOn_two_ref (t0 a b : ℝ) :
    metricOn 2 t0 a b =
      !![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1] * metricOn 2 0 a b *
        (!![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1])ᵀ := by
  have hu := continuous_phaseGrad 2 0 0
  have hv := continuous_phaseGrad 2 0 1
  have hw := continuous_phaseGrad 2 0 2
  have key := pmRef_covOn_lin_lin a b _ _ _ hu hv hw
  have e : ∀ i j, metricOn 2 t0 a b i j = covOn a b (phaseGrad 2 t0 i) (phaseGrad 2 t0 j) := fun i j => rfl
  have e0 : ∀ i j, metricOn 2 0 a b i j = covOn a b (phaseGrad 2 0 i) (phaseGrad 2 0 j) := fun i j => rfl
  have h00 := e 0 0
  have h01 := e 0 1
  have h02 := e 0 2
  have h11 := e 1 1
  have h12 := e 1 2
  have h22 := e 2 2
  rw [pmRef_row0 t0, key] at h00
  rw [pmRef_row0 t0, pmRef_row1 t0, key] at h01
  rw [pmRef_row0 t0, pmRef_row2 t0, key] at h02
  rw [pmRef_row1 t0, key] at h11
  rw [pmRef_row1 t0, pmRef_row2 t0, key] at h12
  rw [pmRef_row2 t0, key] at h22
  have h10 := e 1 0
  have h20 := e 2 0
  have h21 := e 2 1
  rw [pmRef_row1 t0, pmRef_row0 t0, key] at h10
  rw [pmRef_row2 t0, pmRef_row0 t0, key] at h20
  rw [pmRef_row2 t0, pmRef_row1 t0, key] at h21
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct] <;>
    simp only [e0] <;>
    first
    | (rw [h00]; ring) | (rw [h01]; ring) | (rw [h02]; ring) | (rw [h10]; ring) | (rw [h11]; ring)
    | (rw [h12]; ring) | (rw [h20]; ring) | (rw [h21]; ring) | (rw [h22]; ring)

theorem Gsemi_two_ref (t0 L : ℝ) (N : ℕ) :
    Gsemi 2 t0 L N =
      !![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1] * Gsemi 2 0 L N *
        (!![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1])ᵀ := by
  set P : Matrix (Fin 3) (Fin 3) ℝ := !![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1] with hP
  have hs : ∑ k ∈ Finset.range N, metricOn 2 t0 (k * L / N) ((k + 1) * L / N) =
      ∑ k ∈ Finset.range N, P * metricOn 2 0 (k * L / N) ((k + 1) * L / N) * Pᵀ :=
    Finset.sum_congr rfl (fun k _ => metricOn_two_ref t0 _ _)
  unfold Gsemi
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

theorem det_Gsemi_two_ref (t0 L : ℝ) (N : ℕ) : (Gsemi 2 t0 L N).det = (Gsemi 2 0 L N).det := by
  rw [Gsemi_two_ref t0 L N, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h : (!![(1 : ℝ), 0, 0; -t0, 1, 0; t0 ^ 2 / 2, -t0, 1]).det = 1 := by
    rw [Matrix.det_fin_three]; simp
  rw [h]; ring

end GwPaper.Pm
