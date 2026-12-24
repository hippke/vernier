-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnEucl

/-!
# PnRot: the law of the incoherent sum `sumSq a` depends on `Σ_j a_j²` only

Statements.
* `pn_stdGaussian_map_norm_shift`: for `‖u‖ = ‖v‖` in `EuclideanSpace ℝ (Fin k)`, the laws of `‖y + u‖²` and `‖y + v‖²` under
  the standard Gaussian agree.
* `pn_sumSq_map_eq`: if `Σ a_j² = Σ a'_j²` then `(gaussPi k).map (sumSq a) = (gaussPi k).map (sumSq a')`.
* `pn_sumSq_law_set`: the same for the probabilities of a measurable `B ⊆ ℝ`.

Proof plan.
* `pn_stdGaussian_map_norm_shift` (checked, this proof compiles):
  ```
  set R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hR : R u = v := Submodule.reflection_sub h
  conv_rhs => rw [← stdGaussian_map R]
  rw [Measure.map_map (by fun_prop) R.continuous.measurable]
  congr 1; funext y; simp only [Function.comp, ← hR, ← map_add, LinearIsometryEquiv.norm_map]
  ```
* `pn_sumSq_map_eq`: `funext`-rewrite `sumSq a = (fun y => ‖y + toLp a‖²) ∘ WithLp.toLp 2` (`PnEucl.pn_sumSq_eq_norm`);
  `← Measure.map_map (by fun_prop) (by fun_prop)` (measurability of `WithLp.toLp 2`: `(PiLp.continuous_toLp 2 _).measurable` or
  `fun_prop`), `PnEucl.pn_gaussPi_map_toLp`, then `pn_stdGaussian_map_norm_shift` with
  `‖toLp a‖ = ‖toLp a'‖` from `PnEucl.pn_sum_sq_eq_norm` and `pow_left_injective₀`/`sq_eq_sq₀` (`norm_nonneg`).
* `pn_sumSq_law_set`: `← Measure.map_apply (measurable of sumSq: unfold sumSq; fun_prop) hB` on both sides, `pn_sumSq_map_eq`.

Helper lemmas: `private` or prefix `pnRot_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_stdGaussian_map_norm_shift {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (h : ‖u‖ = ‖v‖) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun y => ‖y + u‖ ^ 2) =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun y => ‖y + v‖ ^ 2) := by
  set R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  have hR : R u = v := Submodule.reflection_sub h
  conv_rhs => rw [← stdGaussian_map R]
  rw [Measure.map_map (by fun_prop) R.continuous.measurable]
  congr 1; funext y; simp only [Function.comp, ← hR, ← map_add, LinearIsometryEquiv.norm_map]

theorem pn_sumSq_map_eq {k : ℕ} (a a' : Fin k → ℝ) (h : ∑ j, a j ^ 2 = ∑ j, a' j ^ 2) :
    (gaussPi k).map (sumSq a) = (gaussPi k).map (sumSq a') := by
  have hfun : sumSq a = (fun y : EuclideanSpace ℝ (Fin k) => ‖y + (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := by
    funext x; exact pn_sumSq_eq_norm a x
  have hfun' : sumSq a' = (fun y : EuclideanSpace ℝ (Fin k) => ‖y + (WithLp.toLp 2 a' : EuclideanSpace ℝ (Fin k))‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := by
    funext x; exact pn_sumSq_eq_norm a' x
  have hn : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))‖ = ‖(WithLp.toLp 2 a' : EuclideanSpace ℝ (Fin k))‖ := by
    have h2 : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))‖ ^ 2 = ‖(WithLp.toLp 2 a' : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by
      rw [← pn_sum_sq_eq_norm, ← pn_sum_sq_eq_norm]; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hf : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := (PiLp.continuous_toLp 2 _).measurable
  have hg : Measurable (fun y : EuclideanSpace ℝ (Fin k) => ‖y + (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by fun_prop
  have hg' : Measurable (fun y : EuclideanSpace ℝ (Fin k) => ‖y + (WithLp.toLp 2 a' : EuclideanSpace ℝ (Fin k))‖ ^ 2) := by fun_prop
  rw [hfun, hfun', ← Measure.map_map hg hf, ← Measure.map_map hg' hf, pn_gaussPi_map_toLp]
  exact pn_stdGaussian_map_norm_shift _ _ hn

theorem pn_sumSq_law_set {k : ℕ} (a a' : Fin k → ℝ) (h : ∑ j, a j ^ 2 = ∑ j, a' j ^ 2) (B : Set ℝ)
    (hB : MeasurableSet B) :
    gaussPi k {x | sumSq a x ∈ B} = gaussPi k {x | sumSq a' x ∈ B} := by
  have hm : Measurable (sumSq a) := by unfold sumSq; fun_prop
  have hm' : Measurable (sumSq a') := by unfold sumSq; fun_prop
  have e1 : gaussPi k {x | sumSq a x ∈ B} = (gaussPi k).map (sumSq a) B := (Measure.map_apply hm hB).symm
  have e2 : gaussPi k {x | sumSq a' x ∈ B} = (gaussPi k).map (sumSq a') B := (Measure.map_apply hm' hB).symm
  rw [e1, e2, pn_sumSq_map_eq a a' h]

end GwPaper.Pm
