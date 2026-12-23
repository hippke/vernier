-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtKernel

/-!
# Part Yt, package `YtPairEval`: the pair response of the synthesised kernel

Source: THEOREM.md sect. 2 ("The integral of the synthesizing function against the chirp ...").

Statement. `pairResponse_ytKernel`: `R_K(λ) = ∑ⱼₖ Kc j k · a_j(λ) · conj a_k(λ)`, `a_j = ytAmp B (t j) λ`.

Plan (Fubini on a finite sum of product kernels).
1. `ytPhase_pair`: the integrand of `pairResponse` is
   `K(q) e(λ·p(q.1)) conj e(λ·p(q.2)) = ∑ⱼₖ Kc j k * ((φⱼ(q.1) e(λ·p(q.1))) * (conj φₖ(q.2) conj e(λ·p(q.2))))`
   (`Finset.sum_mul`, ring under `Finset.sum_congr`).
2. `integral_finset_sum` twice (each term integrable: `Integrable.const_mul` of
   `Integrable.mul_prod` with the two parts of `ytPhase_mul_integrable`), `integral_const_mul`,
   and `MeasureTheory.integral_prod_mul` (`∫ z, f z.1 * g z.2 ∂μ.prod ν = (∫ f) * ∫ g`) with
   `Measure.volume_eq_prod`.
3. `∫ conj φₖ conj e = conj (∫ φₖ e)`: `integral_conj` (`← map_mul`), which is `conj (ytAmp B (t k) λ)`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

/-- The integrand of the pair response of the synthesised kernel is a finite sum of product terms. -/
private lemma integrand_eq {n : ℕ} (B : ℝ) (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℝ × ℝ × ℝ) (q : ℝ × ℝ) :
    ytKernel B t Kc q *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp q.1 - cubicp q.2) : ℂ)) =
      ∑ j, ∑ k, Kc j k * ((ytPhi B (t j) q.1 * ytPhase lam q.1) *
        ((starRingEnd ℂ) (ytPhi B (t k) q.2) * (starRingEnd ℂ) (ytPhase lam q.2))) := by
  rw [ytPhase_pair, ytKernel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pairResponse_ytKernel {n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (Kc : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ × ℝ × ℝ) :
    pairResponse (ytKernel B t Kc) lam =
      ∑ j, ∑ k, Kc j k * ytAmp B (t j) lam * (starRingEnd ℂ) (ytAmp B (t k) lam) := by
  have hterm : ∀ j k, Integrable (fun q : ℝ × ℝ =>
      Kc j k * ((ytPhi B (t j) q.1 * ytPhase lam q.1) *
        ((starRingEnd ℂ) (ytPhi B (t k) q.2) * (starRingEnd ℂ) (ytPhase lam q.2)))) := by
    intro j k
    have h := Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (ytPhase_mul_integrable hB (t j) lam).1 (ytPhase_mul_integrable hB (t k) lam).2
    rw [← Measure.volume_eq_prod] at h
    exact h.const_mul (Kc j k)
  unfold pairResponse
  simp_rw [integrand_eq]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hterm j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ => ytPhi B (t j) x * ytPhase lam x)
      (fun x : ℝ => (starRingEnd ℂ) (ytPhi B (t k) x) * (starRingEnd ℂ) (ytPhase lam x)),
    ← mul_assoc]
  have hc : ∫ y : ℝ, (starRingEnd ℂ) (ytPhi B (t k) y) * (starRingEnd ℂ) (ytPhase lam y) =
      (starRingEnd ℂ) (ytAmp B (t k) lam) := by
    rw [ytAmp, ← integral_conj]
    simp only [map_mul]
  rw [hc]; rfl

end GwExponent.Algebra
