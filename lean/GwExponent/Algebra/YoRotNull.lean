-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoRot
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The null law is invariant under the cubic-phase rotations (package `YoRotNull`, part Yo)

Statement. `N(0, I)` on `CIdx m → ℝ` is invariant under `rotC m s` for every shift `s`:
`(gNull (CIdx m)).map (rotC m s) = gNull (CIdx m)` (BOOLEAN.md: "done after Gaussian conversion, so null noise is
invariant under the shift"; CONVERSE.md: "Complex rotations preserve the white-noise law").

Proof plan (route via Mathlib's standard Gaussian on Euclidean space).
* Build `R : EuclideanSpace ℝ (CIdx m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (CIdx m)` with `R (toLp 2 y) = toLp 2 (rotC m s y)`:
  linear map from `yo_rotC_add`, `yo_rotC_smul` (`LinearMap.mk`, transported by `WithLp.linearEquiv`/`toLp`, `ofLp`),
  inverse `rotC m (-s)` (`yo_rotC_neg_left`, `yo_rotC_neg_right`) giving a `LinearEquiv`, norm preservation from
  `yo_rotC_sum_sq` and `EuclideanSpace.norm_eq` (`Real.sqrt` of the sum of squares, `Real.norm_eq_abs`, `sq_abs`);
  `LinearEquiv.isometryOfInner` or `{ toLinearEquiv := _, norm_map' := _ }`.
* `map_pi_eq_stdGaussian` (Mathlib, `Probability/Distributions/Gaussian/Multivariate.lean`):
  `(Measure.pi (fun _ => gaussianReal 0 1)).map (toLp 2) = stdGaussian (EuclideanSpace ℝ (CIdx m))`; so
  `gNull = (stdGaussian _).map ofLp` (`Measure.map_map` with `MeasurableEquiv.toLp 2 _` from
  `Analysis/Normed/Lp/MeasurableSpace.lean`, `ofLp ∘ toLp = id`, `Measure.map_id`).
* `stdGaussian_map R : (stdGaussian E).map R = stdGaussian E`.
* `gNull.map rotC = ((stdGaussian E).map ofLp).map rotC = (stdGaussian E).map (ofLp ∘ R)
  = ((stdGaussian E).map R).map ofLp = (stdGaussian E).map ofLp = gNull` (`Measure.map_map`; measurability:
  `R.continuous.measurable`, `measurable_ofLp`, `(yo_rotC_continuous m).comp (Continuous.Prod.mk s)` →
  `.measurable`; `rotC m s ∘ ofLp = ofLp ∘ R` by `funext` and the defining property of `R`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `rotC m s` as a linear isometry equivalence of `EuclideanSpace ℝ (CIdx m)` (inverse `rotC m (-s)`). -/
private noncomputable def rotIso (m : ℕ) (s : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (CIdx m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (CIdx m) where
  toFun y := WithLp.toLp 2 (rotC m s (WithLp.ofLp y))
  invFun y := WithLp.toLp 2 (rotC m (-s) (WithLp.ofLp y))
  map_add' y z := by simp [yo_rotC_add]
  map_smul' c y := by simp [yo_rotC_smul]
  left_inv y := by simp [yo_rotC_neg_left]
  right_inv y := by simp [yo_rotC_neg_right]
  norm_map' y := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, sq_abs]
    exact congrArg Real.sqrt (yo_rotC_sum_sq m s _)

theorem yo_rotC_null (m : ℕ) (s : ℝ × ℝ × ℝ) :
    (gNull (GwExponent.Streaming.CIdx m)).map (rotC m s) = gNull (GwExponent.Streaming.CIdx m) := by
  have hfac : rotC m s = WithLp.ofLp ∘ (rotIso m s) ∘ WithLp.toLp 2 := by
    funext y; rfl
  have hpi : gNull (CIdx m) = (stdGaussian (EuclideanSpace ℝ (CIdx m))).map WithLp.ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [gNull, Function.comp_def]
  rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gNull, map_pi_eq_stdGaussian, stdGaussian_map, ← gNull, hpi]

end GwExponent.Algebra
