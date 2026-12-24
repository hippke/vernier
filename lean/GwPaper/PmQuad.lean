-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmQuad: the metric quadratic form is the variance of the phase offset

`Δᵀ G Δ = Var_t(φ_Δ(t))` on `[a, b]` (no hypotheses: all functions are polynomials, hence interval integrable; for `a = b`
both sides are `0`).

Proof plan:
* private bilinearity lemmas for continuous `h`'s: `covOn (Σ_i x_i h_i) g = Σ_i x_i covOn h_i g` and symmetric
  (`Finset.induction_on` over `Finset.univ`, or directly: `avg` of a finite sum = sum of `avg`'s, by
  `intervalIntegral.integral_finset_sum` + `Finset.sum_div`; `avg_const_mul`).
  Interval integrability: `(continuous_phaseGrad ..).intervalIntegrable`, products of continuous functions.
* `quad_metricOn`: `phase s t0 x = fun t => Σ_i x i * phaseGrad s t0 i t` (`PmPhase.phase_eq_sum_grad`), expand both slots,
  `Matrix.dotProduct`, `Matrix.mulVec`, `Finset.mul_sum`, `ring`/`Finset.sum_comm`.
* `covOn_self_eq`: `covOn a b h h = avg a b (fun t => (h t - avg a b h)^2)` for continuous `h` and `a ≠ b`
  (expand the square, `avg_add`, `avg_const_mul`, `avg_const`, `ring`).

Helper lemmas: `private` or prefix `pmQuad_`.
-/

open Real MeasureTheory Matrix

noncomputable section

namespace GwPaper.Pm

private theorem pmQuad_avg_sum (a b : ℝ) {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ)
    (hc : ∀ i ∈ s, Continuous (h i)) :
    avg a b (fun t => ∑ i ∈ s, h i t) = ∑ i ∈ s, avg a b (h i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hc i hi).intervalIntegrable a b), Finset.sum_div]

private theorem pmQuad_covOn_sum (a b : ℝ) {ι : Type*} (s : Finset ι) (x : ι → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    covOn a b (fun t => ∑ i ∈ s, x i * g i t) (fun t => ∑ i ∈ s, x i * g i t)
      = ∑ i ∈ s, ∑ j ∈ s, x i * x j * covOn a b (g i) (g j) := by
  have hF : ∀ t, (∑ i ∈ s, x i * g i t) * (∑ i ∈ s, x i * g i t)
      = ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (g i t * g j t) := by
    intro t
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hA : avg a b (fun t => ∑ i ∈ s, x i * g i t) = ∑ i ∈ s, x i * avg a b (g i) := by
    rw [pmQuad_avg_sum a b s (fun i t => x i * g i t) (fun i _ => continuous_const.mul (hg i))]
    exact Finset.sum_congr rfl fun i _ => avg_const_mul a b (x i) (g i)
  have hB : avg a b (fun t => ∑ i ∈ s, ∑ j ∈ s, (x i * x j) * (g i t * g j t))
      = ∑ i ∈ s, ∑ j ∈ s, x i * x j * avg a b (fun t => g i t * g j t) := by
    rw [pmQuad_avg_sum a b s (fun i t => ∑ j ∈ s, (x i * x j) * (g i t * g j t)) (fun i _ => continuous_finsetSum s fun j _ =>
      continuous_const.mul ((hg i).mul (hg j)))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pmQuad_avg_sum a b s (fun j t => (x i * x j) * (g i t * g j t)) (fun j _ => continuous_const.mul ((hg i).mul (hg j)))]
      exact Finset.sum_congr rfl fun j _ => avg_const_mul a b _ _
  unfold covOn
  simp only [hF]
  rw [hB, hA, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_metricOn (s : ℕ) (t0 a b : ℝ) (x : Fin (s + 1) → ℝ) :
    x ⬝ᵥ (metricOn s t0 a b *ᵥ x) = covOn a b (phase s t0 x) (phase s t0 x) := by
  have hp : phase s t0 x = fun t => ∑ i, x i * phaseGrad s t0 i t := funext (phase_eq_sum_grad s t0 x)
  rw [hp, pmQuad_covOn_sum a b Finset.univ x (phaseGrad s t0) (continuous_phaseGrad s t0)]
  simp only [dotProduct, Matrix.mulVec, metricOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem covOn_self_eq (a b : ℝ) (hab : a ≠ b) (h : ℝ → ℝ) (hh : Continuous h) :
    covOn a b h h = avg a b (fun t => (h t - avg a b h) ^ 2) := by
  have e : ∀ c t : ℝ, (h t - c) ^ 2 = (h t * h t + (-2 * c) * h t) + c ^ 2 := fun c t => by ring
  have hc1 : Continuous (fun t => h t * h t) := hh.mul hh
  have hc2 : Continuous (fun t => (-2 * avg a b h) * h t) := continuous_const.mul hh
  have hc3 : Continuous (fun t => h t * h t + (-2 * avg a b h) * h t) := hc1.add hc2
  simp only [e]
  rw [avg_add a b (fun t => h t * h t + (-2 * avg a b h) * h t) (fun _ => avg a b h ^ 2)
      (hc3.intervalIntegrable a b) intervalIntegrable_const]
  rw [avg_add a b (fun t => h t * h t) (fun t => (-2 * avg a b h) * h t) (hc1.intervalIntegrable a b)
      (hc2.intervalIntegrable a b)]
  rw [avg_const_mul, avg_const a b _ hab]
  unfold covOn
  ring

end GwPaper.Pm
