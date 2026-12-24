-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnEucl: `gaussPi k` as the standard Gaussian of `EuclideanSpace ℝ (Fin k)`; `sumSq` as a squared Euclidean norm

Statements.
* `pn_gaussPi_map_toLp`: `(gaussPi k).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin k))`.
* `pn_sumSq_eq_norm`: `sumSq a x = ‖toLp x + toLp a‖²`.
* `pn_sum_sq_eq_norm`: `Σ_j a_j² = ‖toLp a‖²`.

Proof plan.
* `pn_gaussPi_map_toLp`: `unfold gaussPi; exact ProbabilityTheory.map_pi_eq_stdGaussian` (Mathlib,
  `Probability/Distributions/Gaussian/Multivariate.lean`: `(Measure.pi (fun _ ↦ gaussianReal 0 1)).map (toLp 2) = stdGaussian _`).
* norms: `EuclideanSpace.real_norm_sq_eq` (`‖x‖ ^ 2 = ∑ i, (x i) ^ 2`), `PiLp.add_apply`, `PiLp.toLp_apply`; `unfold sumSq`; `simp`.

Helper lemmas: `private` or prefix `pnEucl_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_gaussPi_map_toLp (k : ℕ) :
    (gaussPi k).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  unfold gaussPi
  exact ProbabilityTheory.map_pi_eq_stdGaussian

theorem pn_sumSq_eq_norm {k : ℕ} (a x : Fin k → ℝ) :
    sumSq a x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k)) + WithLp.toLp 2 a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold sumSq
  simp [PiLp.add_apply]

theorem pn_sum_sq_eq_norm {k : ℕ} (a : Fin k → ℝ) :
    ∑ j, a j ^ 2 = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

end GwPaper.Pm
