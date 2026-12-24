-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcEta4: the standard normal law `eta4` on `ℝ⁴` (package)

`eta4 = Measure.pi (fun _ => gaussianReal 0 1)` (CrDefs):
* probability measure, Gaussian (`IsGaussian eta4`);
* coordinates and their products are integrable; `E z_i = 0`, `E z_i z_j = δ_ij`.

## Proof plan
1. `cc_eta4_isProb`: `unfold eta4; infer_instance` (`Measure.pi.instIsProbabilityMeasure`).
2. `cc_eta4_isGaussian`: `iIndepFun_pi` (Mathlib `Probability/Independence/Basic.lean`, `X i = id`,
   `μ i = gaussianReal 0 1`) gives independence of the coordinates under `eta4`; each coordinate has law
   `gaussianReal 0 1` (`measurePreserving_eval` / `Measure.pi_map_eval`), hence `HasGaussianLaw` (`IsGaussian.hasGaussianLaw`
   with the instance for `gaussianReal`); `iIndepFun.hasGaussianLaw` (Mathlib
   `Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean`) gives `HasGaussianLaw (fun z i => z i) eta4`,
   i.e. `IsGaussian (eta4.map id) = IsGaussian eta4` (`Measure.map_id`).
3. Integrability: `integrable_comp_eval` (Mathlib `MeasureTheory/Integral/Pi.lean`) with `memLp_id_gaussianReal`;
   products `z i * z j`: `MemLp.integrable_mul` of two `MemLp _ 2` coordinates (`memLp_id_gaussianReal' 2`,
   `MemLp.comp_measurePreserving` with `measurePreserving_eval`).
4. `cc_eta4_mean`: `integral_comp_eval` + `integral_id_gaussianReal` (mean `0`).
5. `cc_eta4_cov`: `i = j`: `∫ z_i² = ∫ x² dN(0,1) = 1` (`variance_id_gaussianReal`, `variance_def'`/`integral_id_gaussianReal`);
   `i ≠ j`: independence of `z i`, `z j` (`iIndepFun_pi` → `iIndepFun.indepFun`), `IndepFun.integral_mul_eq_mul_integral`,
   both means `0`. Alternatively write `eta4` as a product over `{i, j}` and use `integral_fintype_prod_eq_prod` with the
   factors `x ↦ x` at `i, j` and `1` elsewhere.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cceta4_memLp (p : ℝ≥0) (i : Fin 4) :
    MemLp (fun z : V4 => z i) p eta4 := by
  have h : MemLp id p (gaussianReal 0 1) := memLp_id_gaussianReal p
  exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) i)

theorem cc_eta4_isProb : IsProbabilityMeasure eta4 := by
  unfold eta4; infer_instance

theorem cc_eta4_isGaussian : IsGaussian eta4 := by
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  have hind : iIndepFun (fun (i : Fin 4) (z : V4) => z i) eta4 :=
    iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have hg : ∀ i : Fin 4, HasGaussianLaw (fun z : V4 => z i) eta4 := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    have : eta4.map (fun z : V4 => z i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) i).map_eq
    rw [this]; infer_instance
  have := (hind.hasGaussianLaw hg).isGaussian_map
  have hm : (fun (ω : V4) (x : Fin 4) => ω x) = id := rfl
  rw [hm, Measure.map_id] at this
  exact this

theorem cc_eta4_integrable_coord (i : Fin 4) : Integrable (fun z : V4 => z i) eta4 := by
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  exact (cceta4_memLp 1 i).integrable (by simp)

theorem cc_eta4_integrable_mul (i j : Fin 4) : Integrable (fun z : V4 => z i * z j) eta4 := by
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  have hi : MemLp (fun z : V4 => z i) 2 eta4 := by simpa using cceta4_memLp 2 i
  have hj : MemLp (fun z : V4 => z j) 2 eta4 := by simpa using cceta4_memLp 2 j
  exact hi.integrable_mul hj

theorem cc_eta4_mean (i : Fin 4) : ∫ z, z i ∂eta4 = 0 := by
  unfold eta4
  rw [integral_eval]
  exact integral_id_gaussianReal

theorem cc_eta4_cov (i j : Fin 4) : ∫ z, z i * z j ∂eta4 = if i = j then 1 else 0 := by
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  split_ifs with h
  · subst h
    have h1 : ∫ z, z i * z i ∂eta4 = ∫ x, x * x ∂gaussianReal 0 1 := by
      have := integral_comp_eval (μ := fun _ : Fin 4 => gaussianReal 0 1) (i := i)
        (f := fun x : ℝ => x * x) (by fun_prop)
      exact this
    rw [h1]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simp only [id] at hv
    rw [integral_id_gaussianReal] at hv
    simpa [sq] using hv
  · have hind : iIndepFun (fun (i : Fin 4) (z : V4) => z i) eta4 :=
      iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 1) (X := fun _ => id)
        (fun _ => aemeasurable_id)
    have := (hind.indepFun h).integral_mul_eq_mul_integral
      (cceta4_memLp 1 i).aestronglyMeasurable (cceta4_memLp 1 j).aestronglyMeasurable
    rw [cc_eta4_mean, cc_eta4_mean, mul_zero] at this
    exact this

end GwPaper.Cr
