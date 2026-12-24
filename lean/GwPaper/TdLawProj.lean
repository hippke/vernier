-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdProjGauss
import GwPaper.TdLawNcx

/-!
# TdLawProj: the statistic `Σ_j ⟨e_j, Z + s⟩²` of an orthonormal family has law `ncxD d λ`

For `Z ~ stdGaussian ℝ^M`, an orthonormal family `e` of `2d` vectors (`d ≥ 1`) and a signal `s` with
`Σ_j ⟨e_j, s⟩² = λ`: the law of `Σ_j ⟨e_j, Z + s⟩²` is `ncxD d λ`. This is the stage-statistic model of the
certificate (a stage statistic is the squared norm of `2d` whitened, orthonormal linear functionals of the data; under
`H0`, `s = 0` and the law is `ncxD d 0 = chi2 (d - 1)`).

* `td_sum_inner_sq`: `Σ_j ⟨e_j, z + s⟩² = ‖tdProj e z + tdProj e s‖²`;
* `td_law_proj_eq`: the law statement (same statement as `td_law_proj` of `TdMain`).

Proof plan.
* `td_sum_inner_sq`: `rw [← td_tdProj_add, EuclideanSpace.real_norm_sq_eq]`; `simp [tdProj]` (the coordinates of
  `WithLp.toLp 2 f` are `f j`).
* `td_law_proj_eq`: `funext`-rewrite the map's function with `td_sum_inner_sq e · s`
  (`show (fun z => Σ_j ...) = (fun y => ‖y + tdProj e s‖^2) ∘ tdProj e`), then
  `← Measure.map_map (by fun_prop : Measurable fun y => ‖y + tdProj e s‖^2) (td_tdProj_continuous e).measurable`,
  `td_proj_stdGaussian e he`, and `td_law_norm_sq d hd (tdProj e s) lam` with
  `‖tdProj e s‖² = Σ_j ⟨e_j, s⟩² = λ` (`EuclideanSpace.real_norm_sq_eq`, `simp [tdProj]`, `hlam`).

`td_law_proj_eq`, checked (compiles given the package statements):
```
have hf : (fun z => ∑ j, (inner ℝ (e j) (z + s)) ^ 2) = (fun y => ‖y + tdProj e s‖ ^ 2) ∘ tdProj e := by
  funext z; simp only [Function.comp, td_sum_inner_sq]
rw [hf, ← Measure.map_map (by fun_prop) (td_tdProj_continuous e).measurable, td_proj_stdGaussian e he]
refine td_law_norm_sq d hd (tdProj e s) lam ?_
rw [EuclideanSpace.real_norm_sq_eq, ← hlam]
simp [tdProj]
```
-/

open MeasureTheory Real Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_sum_inner_sq {M k : ℕ} (e : Fin k → EuclideanSpace ℝ (Fin M)) (z s : EuclideanSpace ℝ (Fin M)) :
    ∑ j, (inner ℝ (e j) (z + s)) ^ 2 = ‖tdProj e z + tdProj e s‖ ^ 2 := by
  rw [← td_tdProj_add, EuclideanSpace.real_norm_sq_eq]
  simp [tdProj]

theorem td_law_proj_eq (M d : ℕ) (hd : 1 ≤ d) (e : Fin (2 * d) → EuclideanSpace ℝ (Fin M))
    (he : Orthonormal ℝ e) (s : EuclideanSpace ℝ (Fin M)) (lam : ℝ≥0)
    (hlam : ∑ j, (inner ℝ (e j) s) ^ 2 = lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin M))).map (fun z => ∑ j, (inner ℝ (e j) (z + s)) ^ 2) = ncxD d lam := by
  have hf : (fun z => ∑ j, (inner ℝ (e j) (z + s)) ^ 2) = (fun y => ‖y + tdProj e s‖ ^ 2) ∘ tdProj e := by
    funext z; simp only [Function.comp, td_sum_inner_sq]
  rw [hf, ← Measure.map_map (by fun_prop) (td_tdProj_continuous e).measurable, td_proj_stdGaussian e he]
  refine td_law_norm_sq d hd (tdProj e s) lam ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← hlam]
  simp [tdProj]

end GwPaper.Ct
