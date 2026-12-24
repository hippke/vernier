-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBesselSeries

/-!
# Tm: I₀(lam) ≤ e^lam √(π/(8 lam)) and log I₀ ≤ lapl

Proof plan.
* `circAvg_le_laplace` (lam > 0, about 100 lines): by symmetry θ ↦ 2π − θ, circAvg lam = π⁻¹ ∫₀^π exp(lam cos θ).
  On [0, π]: cos θ = 1 − 2 sin²(θ/2) ≤ 1 − 2θ²/π², from Jordan's inequality `Real.mul_le_sin`
  (2/π · x ≤ sin x on [0, π/2]) at x = θ/2. Hence ∫₀^π exp(lam cos θ) ≤ e^lam ∫₀^∞ exp(−(2lam/π²) θ²) dθ
  = e^lam · ½ √(π · π²/(2 lam)) (`integral_gaussian` gives ∫_ℝ = √(π/b); half-line by evenness, or bound ∫₀^π by
  ½ ∫_ℝ via `integral_comp_neg`/`intervalIntegral.integral_of_le` and monotonicity). Multiply by π⁻¹:
  circAvg lam ≤ e^lam · ½ √(π/(2 lam)) = e^lam √(π/(8 lam)).
* `log_circAvg_le_lapl` (lam ≥ 0): `Real.log_le_iff_le_exp` (`circAvg_pos`); case `lam ≤ 1`: `circAvg_le_exp_sq`;
  case `lam > 1`: `min` of the two bounds; for the second, `Real.log_mul`, `Real.log_exp`, `Real.log_sqrt`:
  log(e^lam √(π/(8 lam))) = lam − log(8 lam/π)/2.
-/

open MeasureTheory
open scoped Real

noncomputable section

namespace GwPaper.Tm

private lemma cos_le_jordan (θ : ℝ) (h1 : -π ≤ θ) (h2 : θ ≤ π) :
    Real.cos θ ≤ 1 - 2 / π ^ 2 * θ ^ 2 := by
  have hpi := Real.pi_pos
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2' := Real.sin_sq_add_cos_sq (θ / 2)
    have h4 : Real.cos (2 * (θ / 2)) = 2 * Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * (θ / 2) = θ by ring] at h4
    nlinarith
  have habs : |θ| ≤ π := abs_le.mpr ⟨h1, h2⟩
  have hs : Real.sin (θ / 2) ^ 2 = Real.sin (|θ| / 2) ^ 2 := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg, neg_sq]
  have hj := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
  have hj2 : |θ| / π ≤ Real.sin (|θ| / 2) := by
    calc |θ| / π = 2 / π * (|θ| / 2) := by field_simp
      _ ≤ _ := hj
  have hj3 : (|θ| / π) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj2 2
  have : (|θ| / π) ^ 2 = θ ^ 2 / π ^ 2 := by rw [div_pow, sq_abs]
  rw [hc, hs]
  have h8 : 2 / π ^ 2 * θ ^ 2 = 2 * (θ ^ 2 / π ^ 2) := by ring
  rw [h8]
  linarith

theorem circAvg_le_laplace (lam : ℝ) (hlam : 0 < lam) :
    circAvg lam ≤ Real.exp lam * Real.sqrt (π / (8 * lam)) := by
  have hpi := Real.pi_pos
  set b : ℝ := 2 * lam / π ^ 2 with hb
  have hbpos : 0 < b := by positivity
  have hper : Function.Periodic (fun θ => Real.exp (lam * Real.cos θ)) (2 * π) := by
    intro x
    simp only [Real.cos_add_two_pi]
  have hshift : ∫ θ in (0 : ℝ)..2 * π, Real.exp (lam * Real.cos θ)
      = ∫ θ in (-π)..π, Real.exp (lam * Real.cos θ) := by
    have := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at this
    exact this.symm
  have hcont : Continuous fun θ : ℝ => Real.exp (lam * Real.cos θ) := by fun_prop
  have hgi : Integrable (fun x : ℝ => Real.exp (lam) * Real.exp (-b * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hbpos).const_mul _
  have hle : ∫ θ in (-π)..π, Real.exp (lam * Real.cos θ)
      ≤ ∫ θ in (-π)..π, Real.exp lam * Real.exp (-b * θ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hcont.intervalIntegrable _ _
    · exact (hgi.intervalIntegrable)
    · intro x hx
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := cos_le_jordan x hx.1 hx.2
      have h2 : lam * Real.cos x ≤ lam * (1 - 2 / π ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left this hlam.le
      have h3 : lam * (1 - 2 / π ^ 2 * x ^ 2) = lam + -b * x ^ 2 := by
        rw [hb]; field_simp
        ring
      linarith
  have hle2 : ∫ θ in (-π)..π, Real.exp lam * Real.exp (-b * θ ^ 2)
      ≤ Real.exp lam * Real.sqrt (π / b) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul, ← integral_gaussian]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hbpos)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
  have hsq : Real.sqrt (π / b) = 2 * π * Real.sqrt (π / (8 * lam)) := by
    have : π / b = (2 * π) ^ 2 * (π / (8 * lam)) := by
      rw [hb]; field_simp; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  unfold circAvg
  rw [hshift]
  calc (2 * π)⁻¹ * ∫ θ in (-π)..π, Real.exp (lam * Real.cos θ)
      ≤ (2 * π)⁻¹ * (Real.exp lam * Real.sqrt (π / b)) :=
        mul_le_mul_of_nonneg_left (hle.trans hle2) (by positivity)
    _ = _ := by
        rw [hsq]; field_simp

theorem log_circAvg_le_lapl (lam : ℝ) (hlam : 0 ≤ lam) : Real.log (circAvg lam) ≤ lapl lam := by
  have hpos := circAvg_pos lam
  have h1 : Real.log (circAvg lam) ≤ lam ^ 2 / 4 :=
    (Real.log_le_iff_le_exp hpos).mpr (circAvg_le_exp_sq lam)
  unfold lapl
  split_ifs with h
  · exact h1
  · refine le_min h1 ?_
    have hl : 0 < lam := by linarith [not_le.mp h]
    have hpi := Real.pi_pos
    calc Real.log (circAvg lam)
        ≤ Real.log (Real.exp lam * Real.sqrt (π / (8 * lam))) :=
          Real.log_le_log hpos (circAvg_le_laplace lam hl)
      _ = lam - Real.log (8 * lam / π) / 2 := by
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
            Real.log_sqrt (by positivity)]
          have : π / (8 * lam) = (8 * lam / π)⁻¹ := by rw [inv_div]
          rw [this, Real.log_inv]
          ring

end GwPaper.Tm
