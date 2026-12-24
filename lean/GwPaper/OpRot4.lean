-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpRot4: the circular change of coordinates preserves the standard Gaussian on ℝ⁴

`rot4 y = ((y0 − y3)/√2, (y1 + y2)/√2, (y0 + y3)/√2, (y1 − y2)/√2)` is orthogonal; `circR y = w0² + w1²`,
`circL y = w2² + w3²` for `w = rot4 y`.

## Proof plan
* `op_rot4_circ`: `unfold`, `Real.sq_sqrt`, `ring`.
* `op_rot4_gauss`: `Measure.ext_of_charFun` (as in `GwQ4.law_sumsq_eq_ncx2`): the characteristic function of
  `(μn 4).map rot4` at `t` is `charFun (μn 4) (rot4ᵀ t) = exp (−|rot4ᵀ t|²/2) = exp (−|t|²/2)` (orthogonality); for the product
  Gaussian use `charFun_pi`-type lemmas or GwQ4's `cf_std` pattern (`GWCeiling/Q12Monotone.lean` has `cf_std'` and
  `gauss_rot` for a two-parameter rotation — reuse the method). Alternatively transport to
  `stdGaussian (EuclideanSpace ℝ (Fin 4))` (`GwQ4.map_pi_eq_stdGaussian`) and use invariance of `stdGaussian` under a
  `LinearIsometryEquiv` (`ProbabilityTheory.stdGaussian_map`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

/-- The circular change of coordinates. -/
def rot4 (y : V4) : V4 :=
  ![(y 0 - y 3) / Real.sqrt 2, (y 1 + y 2) / Real.sqrt 2, (y 0 + y 3) / Real.sqrt 2, (y 1 - y 2) / Real.sqrt 2]

private lemma rot4_0 (y : V4) : rot4 y 0 = (y 0 - y 3) / Real.sqrt 2 := rfl
private lemma rot4_1 (y : V4) : rot4 y 1 = (y 1 + y 2) / Real.sqrt 2 := rfl
private lemma rot4_2 (y : V4) : rot4 y 2 = (y 0 + y 3) / Real.sqrt 2 := rfl
private lemma rot4_3 (y : V4) : rot4 y 3 = (y 1 - y 2) / Real.sqrt 2 := rfl

theorem op_rot4_circ (y : V4) :
    circR y = rot4 y 0 ^ 2 + rot4 y 1 ^ 2 ∧ circL y = rot4 y 2 ^ 2 + rot4 y 3 ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  unfold circR circL
  simp only [rot4_0, rot4_1, rot4_2, rot4_3, div_pow, h2]
  constructor <;> ring

theorem op_rot4_measurable : Measurable rot4 := by
  unfold rot4
  fun_prop

theorem op_rot4_gauss : (GWCeiling.Q10.μn 4).map rot4 = GWCeiling.Q10.μn 4 := by
  apply GWCeiling.Q10.ext_cf
  intro t
  rw [integral_map op_rot4_measurable.aemeasurable (GWCeiling.Q10.cont_cexp_lin t).aestronglyMeasurable]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨u, hu0, hu1, hu2, hu3⟩ : ∃ u : Fin 4 → ℝ, u 0 = (t 0 + t 2) / Real.sqrt 2 ∧
      u 1 = (t 1 + t 3) / Real.sqrt 2 ∧ u 2 = (t 1 - t 3) / Real.sqrt 2 ∧
      u 3 = (t 2 - t 0) / Real.sqrt 2 :=
    ⟨![(t 0 + t 2) / Real.sqrt 2, (t 1 + t 3) / Real.sqrt 2,
      (t 1 - t 3) / Real.sqrt 2, (t 2 - t 0) / Real.sqrt 2], rfl, rfl, rfl, rfl⟩
  have e : ∀ y : V4, (∑ i, rot4 y i * t i : ℝ) = ∑ i, y i * u i := by
    intro y
    simp only [Fin.sum_univ_four, rot4_0, rot4_1, rot4_2, rot4_3, hu0, hu1, hu2, hu3]
    ring
  have e2 : (∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * u j) = ∑ i, t i ^ 2 := by
    have : (∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * u j) = ∑ i, u i ^ 2 := by
      simp [mul_ite, ite_mul, sq]
    rw [this]
    simp only [Fin.sum_univ_four, hu0, hu1, hu2, hu3, div_pow, h2]
    ring
  have e3 : (∑ i, ∑ j, t i * (if i = j then (1 : ℝ) else 0) * t j) = ∑ i, t i ^ 2 := by
    simp [mul_ite, ite_mul, sq]
  simp_rw [e]
  rw [GWCeiling.Q10.cf_std, GWCeiling.Q10.cf_std, e2, e3]

end GwPaper.Op
