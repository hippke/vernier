-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaKvol
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Ca: Gaussian shift on `ℝ⁴` — `N(A, I)` has density `exp(⟨A,u⟩ - |A|²/2)` against `N(0, I)`

**Plan.** `eta4 = Measure.pi N(0,1)`; `gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1)`
(`gaussianReal_of_var_ne_zero`), so `eta4` has density `Π_i φ(u_i)` w.r.t. Lebesgue (`Measure.pi_withDensity`-type,
or `MeasureTheory.Measure.pi` of `withDensity`: `pi_withDensity`/`withDensity_pi` if available; otherwise induct with
`MeasurePreserving` of `MeasurableEquiv.piFinSuccAbove`). Translation invariance of Lebesgue
(`lintegral_add_right_eq_self`) moves `+ A`; `φ(u - a) = φ(u) exp(a u - a²/2)` (`gaussianPDFReal`, `Real.exp_add`),
product over `i` gives `exp(Σ A_i u_i - twoF A / 2)` (`Real.exp_sum`). Alternatively 1-D lemma + Tonelli on `Fin 4`.
About 100 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cacm_gauss_shift (a : ℝ) :
    (gaussianReal 0 1).map (· + a) =
      (gaussianReal 0 1).withDensity (fun u => ENNReal.ofReal (Real.exp (a * u - a ^ 2 / 2))) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (by unfold gaussianPDF gaussianPDFReal; fun_prop) (by fun_prop)]
  congr 1
  ext u
  simp only [gaussianPDF, gaussianPDFReal, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  simp
  ring

theorem ca_eta4_shift (A : V4) (h : V4 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ u, h (u + A) ∂eta4 = ∫⁻ u, h u * ENNReal.ofReal (Real.exp (∑ i, A i * u i - twoF A / 2)) ∂eta4 := by
  have hmeas : Measurable (fun u : V4 => u + A) := by fun_prop
  have h1 : ∫⁻ u, h (u + A) ∂eta4 = ∫⁻ v, h v ∂(eta4.map (· + A)) := by
    rw [lintegral_map hh hmeas]
  have h2 : eta4.map (· + A) =
      eta4.withDensity (fun u => ∏ i, ENNReal.ofReal (Real.exp (A i * u i - A i ^ 2 / 2))) := by
    have e1 : eta4.map (· + A) = Measure.pi (fun i => (gaussianReal 0 1).map (· + A i)) := by
      unfold eta4
      have := Measure.pi_map_pi (μ := fun _ : Fin 4 => gaussianReal 0 1)
        (f := fun i (x : ℝ) => x + A i) (fun i => by fun_prop)
      exact this
    rw [e1]
    simp_rw [cacm_gauss_shift]
    exact TauCeti.pi_withDensity (fun _ : Fin 4 => gaussianReal 0 1) (fun i => by fun_prop)
  have h3 : ∀ u : V4, ∏ i, ENNReal.ofReal (Real.exp (A i * u i - A i ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp (∑ i, A i * u i - twoF A / 2)) := by
    intro u
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    simp only [twoF, Finset.sum_sub_distrib, Finset.sum_div]
  rw [h1, h2, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh]
  simp_rw [h3, Pi.mul_apply, mul_comm]

end GwPaper.Cr
